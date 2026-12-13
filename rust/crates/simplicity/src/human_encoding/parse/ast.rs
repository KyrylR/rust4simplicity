// SPDX-License-Identifier: MIT OR Apache-2.0

//! Tokenize human-readable programs and parse expressions and type annotations.

use std::sync::Arc;

use logos::Logos;

use crate::dag::{Dag, DagLike, NoSharing, drain_arc};
use crate::human_encoding::{Error, ErrorSet, Position, WitnessOrHole};
use crate::jet::Jet;
use crate::value::Word;
use crate::{BitIter, Cmr, FailEntropy, node, types};

// Bound recursive parsing to leave stack space in debug builds.
// Named definitions are resolved iteratively and do not count toward this limit.
const MAX_DEPTH: usize = 256;

// Iterative parsing lets long injection chains round-trip through their type annotations.
const MAX_TYPE_CHAIN: usize = 8_192;

/// A named definition, a type declaration or both.
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub struct Line {
    pub position: Position,
    pub name: Arc<str>,
    pub expression: Option<Expression>,
    /// Omitted types and `_` are inferred.
    pub arrow: (Option<Type>, Option<Type>),
}

#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub struct Expression {
    pub inner: ExprInner,
    pub position: Position,
}

impl Drop for Expression {
    fn drop(&mut self) {
        drain_arc(self, |expr| {
            match std::mem::replace(&mut expr.inner, ExprInner::Inline(node::Inner::Unit)) {
                ExprInner::Reference(_) => Dag::Nullary,
                ExprInner::AssertL(l, AstCmr::Expr(r)) | ExprInner::AssertR(AstCmr::Expr(l), r) => {
                    Dag::Binary(l, r)
                }
                ExprInner::AssertL(c, _) | ExprInner::AssertR(_, c) => Dag::Unary(c),
                ExprInner::Inline(inner) => inner.into_dag(),
            }
        });
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub enum ExprInner {
    Reference(Arc<str>),
    AssertL(Arc<Expression>, AstCmr),
    AssertR(AstCmr, Arc<Expression>),
    Inline(node::Inner<Arc<Expression>, Arc<Expression>, WitnessOrHole>),
}

/// An assertion can supply the hidden branch or just its commitment.
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub enum AstCmr {
    Expr(Arc<Expression>),
    Literal(Cmr),
}

/// A type annotation before inference.
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub enum Type {
    Name(String),
    One,
    Two,
    Product(Box<Type>, Box<Type>),
    Sum(Box<Type>, Box<Type>),
    /// The word type `2^(2^n)`.
    TwoTwoN(u32),
}

impl_dag_like!(impl [] &'_ Type => Type {
    self => self;
    match *self {
        Type::Product(left, right) | Type::Sum(left, right) => Dag::Binary(left, right),
        _ => Dag::Nullary,
    }
});

impl Drop for Type {
    fn drop(&mut self) {
        fn detach(t: &mut Type, stack: &mut Vec<Type>) {
            if let Type::Product(l, r) | Type::Sum(l, r) = t {
                stack.push(std::mem::replace(l, Type::One));
                stack.push(std::mem::replace(r, Type::One));
            }
        }

        let mut stack = Vec::new();
        detach(self, &mut stack);

        while let Some(mut ty) = stack.pop() {
            detach(&mut ty, &mut stack);
        }
    }
}

impl Type {
    pub fn reify<'brand>(&self, ctx: &types::Context<'brand>) -> types::Type<'brand> {
        use types::Type as Inferred;

        let mut stack = Vec::new();

        for item in self.post_order_iter::<NoSharing>() {
            let ty = match item.node {
                Self::Name(name) => Inferred::free(ctx, name.clone()),
                Self::One => Inferred::unit(ctx),
                Self::Two => {
                    let unit = Inferred::unit(ctx);
                    Inferred::sum(ctx, unit.shallow_clone(), unit)
                }
                Self::TwoTwoN(n) => Inferred::two_two_n(ctx, *n as usize),
                Self::Product(..) | Self::Sum(..) => {
                    let right = stack.pop().unwrap();
                    let left = stack.pop().unwrap();
                    if matches!(item.node, Self::Product(..)) {
                        Inferred::product(ctx, left, right)
                    } else {
                        Inferred::sum(ctx, left, right)
                    }
                }
            };
            stack.push(ty);
        }

        stack.pop().unwrap()
    }
}

/// Parse all definitions and declarations in source order.
pub fn parse_line_vector<J: Jet>(input: &str) -> Result<Vec<Line>, ErrorSet> {
    let tokens = lex_all(input)?;
    let mut parser = Parser(&tokens);
    let mut lines = Vec::new();

    while !parser.0.is_empty() {
        lines.push(parse_line::<J>(&mut parser)?);
    }

    Ok(lines)
}

pub(crate) fn is_keyword(s: &str) -> bool {
    matches!(
        s,
        "const"
            | "assertl"
            | "assertr"
            | "fail"
            | "disconnect"
            | "case"
            | "comp"
            | "pair"
            | "injl"
            | "injr"
            | "take"
            | "drop"
            | "unit"
            | "iden"
            | "witness"
    ) || jet_name(s).is_some()
}

#[derive(Logos, Debug, Copy, Clone, PartialEq)]
#[logos(skip r"[ \t\r\n]+")]
#[logos(skip r"--[^\n]*")]
enum Token {
    #[regex(r":=|->|#\{|[()+*:}?12]")]
    Punct,
    #[regex(r"2\^[1-9][0-9]*")]
    TwoExp,
    #[regex(r"0b[01]+")]
    Bin,
    #[regex(r"0x[0-9a-f]+")]
    Hex,
    #[regex(r"#[a-fA-F0-9]{64}")]
    Cmr,
    #[regex(r"[a-zA-Z_\-.'][0-9a-zA-Z_\-.']*")]
    Word,
}

#[derive(Debug, Copy, Clone)]
struct Spanned<'a> {
    token: Token,
    slice: &'a str,
    position: Position,
}

struct Parser<'a>(&'a [Spanned<'a>]);

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<Spanned<'a>> {
        self.0.first().copied()
    }

    fn next_tok(&mut self) -> Result<Spanned<'a>, ErrorSet> {
        self.0.split_off_first().copied().ok_or_else(|| self.fail())
    }

    fn eat(&mut self, lit: &str) -> bool {
        match self.0 {
            [token, rest @ ..] if token.slice == lit => {
                self.0 = rest;
                true
            }
            _ => false,
        }
    }

    fn fail(&self) -> ErrorSet {
        self.peek().map_or_else(
            || ErrorSet::single(Position::default(), Error::ParseFailed(None)),
            fail_tok,
        )
    }

    fn expect(&mut self, lit: &str) -> Result<(), ErrorSet> {
        self.eat(lit).then_some(()).ok_or_else(|| self.fail())
    }

    fn symbol(&mut self) -> Result<(Arc<str>, Position), ErrorSet> {
        let tok = self.next_tok()?;
        if tok.token == Token::Word && !is_keyword(tok.slice) {
            Ok((Arc::from(tok.slice), tok.position))
        } else {
            Err(fail_tok(tok))
        }
    }
}

fn lex_all(input: &str) -> Result<Vec<Spanned<'_>>, ErrorSet> {
    let mut tokens = Vec::new();
    let mut position = Position::new(1, 1);
    let mut previous = 0;

    for (result, span) in Token::lexer(input).spanned() {
        for ch in input[previous..span.start].chars() {
            match ch {
                '\n' => position = Position::new(position.line + 1, 1),
                _ => position.column += 1,
            }
        }
        previous = span.start;

        let slice = &input[span];
        let token = result.map_err(|()| {
            ErrorSet::single(
                position,
                Error::LexFailed(format!("unexpected character `{slice}`")),
            )
        })?;

        tokens.push(Spanned {
            token,
            slice,
            position,
        });
    }

    Ok(tokens)
}

fn parse_line<J: Jet>(p: &mut Parser<'_>) -> Result<Line, ErrorSet> {
    let (name, position) = p.symbol()?;
    let expression = p.eat(":=").then(|| parse_expr::<J>(p, 0)).transpose()?;

    let arrow = match (p.eat(":"), expression.is_some()) {
        (true, _) => {
            let source = parse_type(p, 0)?;
            p.expect("->")?;
            (source, parse_type(p, 0)?)
        }
        (false, true) => (None, None),
        (false, false) => return Err(p.fail()),
    };

    Ok(Line {
        position,
        name,
        expression,
        arrow,
    })
}

fn parse_expr<J: Jet>(p: &mut Parser<'_>, depth: usize) -> Result<Expression, ErrorSet> {
    use node::Inner;

    let tok = p.next_tok()?;
    check_limit(depth, MAX_DEPTH, tok.position)?;

    let mut position = tok.position;
    let child = |p: &mut Parser<'_>| parse_expr::<J>(p, depth + 1).map(Arc::new);

    let inner = match tok.slice {
        "(" => {
            let inner = parse_expr::<J>(p, depth + 1)?;
            p.expect(")")?;
            return Ok(inner);
        }
        "?" => {
            let (name, sym_pos) = p.symbol()?;
            position = sym_pos;
            ExprInner::Inline(Inner::Witness(WitnessOrHole::TypedHole(name)))
        }
        "const" => {
            let (word, lit_pos) = parse_word(p)?;
            position = lit_pos;
            ExprInner::Inline(Inner::Word(word))
        }
        "assertl" => ExprInner::AssertL(child(p)?, parse_cmr::<J>(p, depth)?),
        "assertr" => ExprInner::AssertR(parse_cmr::<J>(p, depth)?, child(p)?),
        "fail" => ExprInner::Inline(Inner::Fail(parse_fail(p)?)),
        "unit" => ExprInner::Inline(Inner::Unit),
        "iden" => ExprInner::Inline(Inner::Iden),
        "witness" => ExprInner::Inline(Inner::Witness(WitnessOrHole::Witness)),
        "injl" => ExprInner::Inline(Inner::InjL(child(p)?)),
        "injr" => ExprInner::Inline(Inner::InjR(child(p)?)),
        "take" => ExprInner::Inline(Inner::Take(child(p)?)),
        "drop" => ExprInner::Inline(Inner::Drop(child(p)?)),
        "case" => ExprInner::Inline(Inner::Case(child(p)?, child(p)?)),
        "comp" => ExprInner::Inline(Inner::Comp(child(p)?, child(p)?)),
        "pair" => ExprInner::Inline(Inner::Pair(child(p)?, child(p)?)),
        "disconnect" => ExprInner::Inline(Inner::Disconnect(child(p)?, child(p)?)),
        s if tok.token == Token::Word => match jet_name(s) {
            Some(name) => {
                let jet = J::parse(name)
                    .map_err(|_| ErrorSet::single(position, Error::UnknownJet(s.to_owned())))?;
                ExprInner::Inline(Inner::Jet(Box::new(jet)))
            }
            None => ExprInner::Reference(Arc::from(s)),
        },
        _ => return Err(fail_tok(tok)),
    };

    Ok(Expression { inner, position })
}

fn parse_word(p: &mut Parser<'_>) -> Result<(Word, Position), ErrorSet> {
    let (data, bit_length, pos) = parse_literal(p)?;
    if !bit_length.is_power_of_two() || bit_length > 1 << 31 {
        return Err(ErrorSet::single(pos, Error::BadWordLength { bit_length }));
    }

    let word = Word::from_bits(&mut BitIter::from(data), bit_length.trailing_zeros()).unwrap();
    Ok((word, pos))
}

fn parse_fail(p: &mut Parser<'_>) -> Result<FailEntropy, ErrorSet> {
    let (value, bit_length, pos) = parse_literal(p)?;
    match bit_length {
        ..128 => {
            return Err(ErrorSet::single(
                pos,
                Error::EntropyInsufficient { bit_length },
            ));
        }
        128..=512 => {}
        _ => return Err(ErrorSet::single(pos, Error::EntropyTooMuch { bit_length })),
    }

    let mut entropy = [0; 64];
    entropy[..value.len()].copy_from_slice(&value);
    Ok(FailEntropy::from_byte_array(entropy))
}

fn parse_cmr<J: Jet>(p: &mut Parser<'_>, depth: usize) -> Result<AstCmr, ErrorSet> {
    let tok = p.next_tok()?;
    match (tok.token, tok.slice) {
        (_, "#{") => {
            let expr = parse_expr::<J>(p, depth + 1)?;
            p.expect("}")?;
            Ok(AstCmr::Expr(Arc::new(expr)))
        }
        (Token::Cmr, hash) => hash[1..]
            .parse()
            .map(AstCmr::Literal)
            .map_err(|_| fail_tok(tok)),
        _ => Err(fail_tok(tok)),
    }
}

fn parse_literal(p: &mut Parser<'_>) -> Result<(Vec<u8>, usize, Position), ErrorSet> {
    let tok = p.next_tok()?;
    let bits = match tok.token {
        Token::Word if tok.slice == "_" => return Ok((vec![], 0, tok.position)),
        Token::Bin => 1,
        Token::Hex => 4,
        _ => return Err(fail_tok(tok)),
    };

    let digits = &tok.slice.as_bytes()[2..];
    let data = digits
        .chunks(8 / bits)
        .map(|chunk| {
            let byte = chunk.iter().fold(0u8, |acc, &digit| {
                let value = match digit {
                    b'0'..=b'9' => digit - b'0',
                    _ => digit - b'a' + 10,
                };
                (acc << bits) | value
            });
            // Align a partial final byte to its most significant bit.
            byte << (8 - bits * chunk.len())
        })
        .collect();

    Ok((data, digits.len() * bits, tok.position))
}

fn parse_type(p: &mut Parser<'_>, depth: usize) -> Result<Option<Type>, ErrorSet> {
    let mut lhs = parse_type_atom(p, depth)?;
    let mut chain = 0;

    while let Some(op) = p.peek() {
        let ctor = match op.slice {
            "+" => Type::Sum as fn(_, _) -> _,
            "*" => Type::Product,
            _ => break,
        };
        chain += 1;
        check_limit(chain, MAX_TYPE_CHAIN, p.next_tok()?.position)?;
        let rhs = parse_type_atom(p, depth)?;
        lhs = lhs.zip(rhs).map(|(l, r)| ctor(Box::new(l), Box::new(r)));
    }

    Ok(lhs)
}

fn parse_type_atom(p: &mut Parser<'_>, depth: usize) -> Result<Option<Type>, ErrorSet> {
    let tok = p.next_tok()?;
    check_limit(depth, MAX_DEPTH, tok.position)?;

    let mut atom = match (tok.token, tok.slice) {
        (_, "1") => Some(Type::One),
        (_, "2") => Some(Type::Two),
        (Token::TwoExp, s) => Some(match s[2..].parse::<u32>() {
            Ok(1) => Type::Two,
            Ok(y) if y.is_power_of_two() && y <= 512 => Type::TwoTwoN(y.trailing_zeros()),
            Ok(y) => return Err(ErrorSet::single(tok.position, Error::Bad2ExpNumber(y))),
            Err(_) => {
                return Err(ErrorSet::single(
                    tok.position,
                    Error::NumberOutOfRange(s.to_owned()),
                ));
            }
        }),
        (_, "(") => {
            let ty = parse_type(p, depth + 1)?;
            p.expect(")")?;
            ty
        }
        (Token::Word, s) if !is_keyword(s) => (s != "_").then(|| Type::Name(s.to_owned())),
        _ => return Err(fail_tok(tok)),
    };

    let mut opts = 0usize;
    while atom.is_some() && p.eat("?") {
        opts += 1;
        check_limit(opts, MAX_TYPE_CHAIN, tok.position)?;
        atom = atom.map(|ty| Type::Sum(Box::new(Type::One), Box::new(ty)));
    }

    Ok(atom)
}

fn jet_name(s: &str) -> Option<&str> {
    s.strip_prefix("jet_").filter(|name| {
        !name.is_empty()
            && name
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
    })
}

fn check_limit(n: usize, limit: usize, pos: Position) -> Result<(), ErrorSet> {
    if n >= limit {
        return Err(ErrorSet::single(
            pos,
            Error::ParseFailed(Some("nesting limit exceeded".to_owned())),
        ));
    }
    Ok(())
}

fn fail_tok(tok: Spanned<'_>) -> ErrorSet {
    ErrorSet::single(tok.position, Error::ParseFailed(Some(tok.slice.to_owned())))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jet::Core;

    #[test]
    fn ast_drop_vectors_and_optional_types() {
        let mut ty = Type::One;
        let mut expr = Expression {
            inner: ExprInner::Inline(node::Inner::Unit),
            position: Position::default(),
        };
        for _ in 0..20_000 {
            ty = Type::Product(Box::new(ty), Box::new(Type::One));
            expr = Expression {
                inner: ExprInner::Inline(node::Inner::InjL(Arc::new(expr))),
                position: Position::default(),
            };
        }
        drop((ty, expr));

        parse_line_vector::<Core>("?P<").unwrap_err();

        for s in [
            "a := b",
            "U := witness",
            "U : T -> 1",
            "U : 2 -> 1",
            "U : 2^2 -> 1",
            "U : 2^512 -> 1",
            "U : (2^512) -> 1",
            "U : (2^512 * 2^512) -> 1",
            "U : 1 -> (2^512 * 2^512)",
            "U := witness : 1 -> 1",
            "U := witness : _ -> 1",
            "U := witness : 1 -> _",
            "U := witness : _ -> _",
            "ABC := case unit injl DEF",
            "U := const 0xabcd",
            "U := const 0b0101001011111000",
            "U := assertl unit #abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234",
            "U := assertl unit #{comp iden iden}",
            "U := assertr #abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234 unit",
            "U := assertr #{comp iden iden} unit",
            "v2 := unit : B -> 1 -- 62274a89\nv1 := pair v2 v2 : B -> (1 * 1) -- 822d5a17",
            "U := witness : v + 2? -> v",
        ] {
            parse_line_vector::<Core>(s).unwrap();
        }

        let opt = |t| Type::Sum(Box::new(Type::One), Box::new(t));
        for (src, exp) in [
            ("U : 2? -> 1", opt(Type::Two)),
            (
                "U : 2? * 2^2 -> 1",
                Type::Product(Box::new(opt(Type::Two)), Box::new(Type::TwoTwoN(1))),
            ),
            ("U : 2?? -> 1", opt(opt(Type::Two))),
        ] {
            let lines = parse_line_vector::<Core>(src).unwrap();
            assert_eq!(
                (lines.len(), &lines[0].arrow),
                (1, &(Some(exp), Some(Type::One)))
            );
        }
    }
}
