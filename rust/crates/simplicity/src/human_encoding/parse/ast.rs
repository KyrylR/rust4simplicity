// SPDX-License-Identifier: MIT OR Apache-2.0

//! Parsing

use std::sync::Arc;

use logos::Logos;

use crate::human_encoding::{Error, ErrorSet, Position, WitnessOrHole};
use crate::jet::Jet;
use crate::value::Word;
use crate::{BitIter, Cmr, FailEntropy, node, types};

// Leave stack space for the caller and for debug builds. Named definitions
// are resolved iteratively and do not count toward the inline nesting limit.
const MAX_DEPTH: usize = 256;
// Iterative type chains (+, *, ?) use heap allocation only and allow deeper
// serialized type annotations such as long injl/injr chains.
const MAX_TYPE_CHAIN: usize = 8_192;

fn check_depth(depth: usize, pos: Position) -> Result<(), ErrorSet> {
    if depth >= MAX_DEPTH {
        return Err(ErrorSet::single(
            pos,
            Error::ParseFailed(Some("nesting limit exceeded".to_owned())),
        ));
    }
    Ok(())
}

fn check_chain(len: usize, pos: Position) -> Result<(), ErrorSet> {
    if len >= MAX_TYPE_CHAIN {
        return Err(ErrorSet::single(
            pos,
            Error::ParseFailed(Some("nesting limit exceeded".to_owned())),
        ));
    }
    Ok(())
}

/// A single non-empty line of a program, of the form x = y :: t
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub struct Line {
    /// Position of the first character of the line.
    pub position: Position,
    /// The name of the expression being named on the line.
    pub name: Arc<str>,
    /// The actual expression, if present (missing for type declarations).
    pub expression: Option<Expression>,
    /// The type of the expression, if given (inferred if missing).
    pub arrow: (Option<Type>, Option<Type>),
}

/// An expression, as represented in the AST
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub struct Expression {
    pub inner: ExprInner,
    pub position: Position,
}

/// An expression, as represented in the AST
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub enum ExprInner {
    /// A reference to another expression
    Reference(Arc<str>),
    /// A left assertion (referring to the CMR of an expression on the right)
    AssertL(Arc<Expression>, AstCmr),
    /// A right assertion (referring to the CMR of an expression on the left)
    AssertR(AstCmr, Arc<Expression>),
    /// An inline expression
    Inline(node::Inner<Arc<Expression>, Arc<Expression>, WitnessOrHole>),
}

/// A CMR, as represented in the AST
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub enum AstCmr {
    Expr(Arc<Expression>),
    Literal(Cmr),
}

impl AstCmr {
    pub(super) fn as_expr(&self) -> Option<&Expression> {
        match self {
            AstCmr::Expr(e) => Some(e),
            AstCmr::Literal(_) => None,
        }
    }
}

impl Expression {
    pub(super) fn take_inner(&mut self) -> ExprInner {
        std::mem::replace(&mut self.inner, ExprInner::Inline(node::Inner::Unit))
    }
}

impl Drop for Expression {
    fn drop(&mut self) {
        use crate::dag::Dag;
        super::drain(self, |expr| match expr.take_inner() {
            ExprInner::Reference(_) => Dag::Nullary,
            ExprInner::AssertL(l, AstCmr::Expr(r)) | ExprInner::AssertR(AstCmr::Expr(l), r) => {
                Dag::Binary(l, r)
            }
            ExprInner::AssertL(c, _) | ExprInner::AssertR(_, c) => Dag::Unary(c),
            ExprInner::Inline(inner) => inner.into_dag(),
        });
    }
}

/// A type, as represented in the AST
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub enum Type {
    /// A named type variable
    Name(String),
    /// The unit type 1
    One,
    /// The bit type 1+1
    Two,
    /// A product type (A * B)
    Product(Box<Type>, Box<Type>),
    /// A sum type (A + B)
    Sum(Box<Type>, Box<Type>),
    /// An exponential type 2^(2^n).
    TwoTwoN(u32),
}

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
    pub fn reify<'brand>(
        &self,
        ctx: &types::Context<'brand>,
        _pos: Position,
        _depth: usize,
    ) -> Result<types::Type<'brand>, ErrorSet> {
        let mut stack = vec![(self, false)];
        let mut out = Vec::new();
        while let Some((ty, ready)) = stack.pop() {
            if ready {
                let r = out.pop().expect("reify right");
                let l = out.pop().expect("reify left");
                let combined = match ty {
                    Type::Product(..) => types::Type::product(ctx, l, r),
                    Type::Sum(..) => types::Type::sum(ctx, l, r),
                    _ => unreachable!(),
                };
                out.push(combined);
                continue;
            }
            match ty {
                Type::Name(s) => out.push(types::Type::free(ctx, s.clone())),
                Type::One => out.push(types::Type::unit(ctx)),
                Type::Two => {
                    let u = types::Type::unit(ctx);
                    out.push(types::Type::sum(ctx, u.shallow_clone(), u));
                }
                Type::Product(l, r) | Type::Sum(l, r) => {
                    stack.push((ty, true));
                    stack.push((r, false));
                    stack.push((l, false));
                }
                Type::TwoTwoN(n) => out.push(types::Type::two_two_n(ctx, *n as usize)),
            }
        }
        Ok(out.pop().expect("reify root"))
    }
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

fn is_jet(s: &str) -> bool {
    s.strip_prefix("jet_").is_some_and(|r| {
        !r.is_empty()
            && r.bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
    })
}

pub(crate) fn is_keyword(s: &str) -> bool {
    "const assertl assertr fail disconnect case comp pair injl injr take drop unit iden witness"
        .split(' ')
        .any(|k| k == s)
        || is_jet(s)
}

#[derive(Debug, Copy, Clone)]
struct Spanned<'a> {
    token: Token,
    slice: &'a str,
    position: Position,
}

fn lex_all(input: &str) -> Result<Vec<Spanned<'_>>, ErrorSet> {
    let (mut lex, mut tokens, mut line, mut col, mut prev) = (Token::lexer(input), vec![], 1, 1, 0);
    while let Some(res) = lex.next() {
        let start = lex.span().start;
        for ch in input[prev..start].chars() {
            if ch == '\n' {
                (line, col) = (line + 1, 1);
            } else {
                col += 1;
            }
        }
        prev = start;
        let position = Position::new(line, col);
        let token = res.map_err(|()| {
            ErrorSet::single(
                position,
                Error::LexFailed(format!("unexpected character `{}`", lex.slice())),
            )
        })?;
        tokens.push(Spanned {
            token,
            slice: lex.slice(),
            position,
        });
    }
    Ok(tokens)
}

struct Parser<'a>(&'a [Spanned<'a>]);

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<Spanned<'a>> {
        self.0.first().copied()
    }

    fn next(&mut self) -> Option<Spanned<'a>> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*first)
    }

    fn next_tok(&mut self) -> Result<Spanned<'a>, ErrorSet> {
        self.next().ok_or_else(|| self.fail())
    }

    fn eat(&mut self, lit: &str) -> bool {
        self.peek().is_some_and(|s| s.slice == lit) && self.next().is_some()
    }

    fn fail(&self) -> ErrorSet {
        let (pos, desc) = self.peek().map_or((Position::default(), None), |s| {
            (s.position, Some(s.slice.to_owned()))
        });
        ErrorSet::single(pos, Error::ParseFailed(desc))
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

fn fail_tok(tok: Spanned<'_>) -> ErrorSet {
    ErrorSet::single(tok.position, Error::ParseFailed(Some(tok.slice.to_owned())))
}

/// Takes a program as a string and parses it into an AST
pub fn parse_line_vector<J: Jet + 'static>(input: &str) -> Result<Vec<Line>, ErrorSet> {
    let tokens = lex_all(input)?;
    let mut parser = Parser(&tokens);
    let mut lines = Vec::new();
    while !parser.0.is_empty() {
        lines.push(parse_line::<J>(&mut parser)?);
    }
    Ok(lines)
}

fn parse_line<J: Jet + 'static>(p: &mut Parser<'_>) -> Result<Line, ErrorSet> {
    let (name, position) = p.symbol()?;
    let expression = p.eat(":=").then(|| parse_expr::<J>(p, 0)).transpose()?;
    let arrow = if p.eat(":") {
        let src = parse_type(p, 0)?;
        p.expect("->")?;
        (src, parse_type(p, 0)?)
    } else if expression.is_some() {
        (None, None)
    } else {
        return Err(p.fail());
    };
    Ok(Line {
        position,
        name,
        expression,
        arrow,
    })
}

fn parse_expr<J: Jet + 'static>(p: &mut Parser<'_>, depth: usize) -> Result<Expression, ErrorSet> {
    let tok = p.next_tok()?;
    check_depth(depth, tok.position)?;
    let mut position = tok.position;
    let inner = match (tok.token, tok.slice) {
        (_, "(") => {
            let inner = parse_expr::<J>(p, depth + 1)?;
            p.expect(")")?;
            return Ok(inner);
        }
        (_, "?") => {
            let (name, sym_pos) = p.symbol()?;
            position = sym_pos;
            ExprInner::Inline(node::Inner::Witness(WitnessOrHole::TypedHole(name)))
        }
        (Token::Word, "const") => {
            let (data, bit_length, lit_pos) = parse_literal(p)?;
            if !bit_length.is_power_of_two() || bit_length > 1 << 31 {
                return Err(ErrorSet::single(
                    lit_pos,
                    Error::BadWordLength { bit_length },
                ));
            }
            position = lit_pos;
            let word =
                Word::from_bits(&mut BitIter::from(data), bit_length.trailing_zeros()).unwrap();
            ExprInner::Inline(node::Inner::Word(word))
        }
        (Token::Word, "assertl") => ExprInner::AssertL(
            Arc::new(parse_expr::<J>(p, depth + 1)?),
            parse_cmr::<J>(p, depth)?,
        ),
        (Token::Word, "assertr") => ExprInner::AssertR(
            parse_cmr::<J>(p, depth)?,
            Arc::new(parse_expr::<J>(p, depth + 1)?),
        ),
        (Token::Word, "fail") => {
            let (value, bit_length, lit_pos) = parse_literal(p)?;
            if !(128..=512).contains(&bit_length) {
                let err = if bit_length < 128 {
                    Error::EntropyInsufficient { bit_length }
                } else {
                    Error::EntropyTooMuch { bit_length }
                };
                return Err(ErrorSet::single(lit_pos, err));
            }
            let mut entropy = [0; 64];
            entropy[..value.len()].copy_from_slice(&value);
            ExprInner::Inline(node::Inner::Fail(FailEntropy::from_byte_array(entropy)))
        }
        (Token::Word, "unit") => ExprInner::Inline(node::Inner::Unit),
        (Token::Word, "iden") => ExprInner::Inline(node::Inner::Iden),
        (Token::Word, "witness") => ExprInner::Inline(node::Inner::Witness(WitnessOrHole::Witness)),
        (Token::Word, s) if is_jet(s) => {
            let Ok(jet) = J::parse(&s[4..]) else {
                return Err(ErrorSet::single(position, Error::UnknownJet(s.to_owned())));
            };
            ExprInner::Inline(node::Inner::Jet(Box::new(jet)))
        }
        (Token::Word, op @ ("injl" | "injr" | "take" | "drop")) => {
            let child = Arc::new(parse_expr::<J>(p, depth + 1)?);
            let ctor: fn(_) -> _ = match op {
                "injl" => node::Inner::InjL,
                "injr" => node::Inner::InjR,
                "take" => node::Inner::Take,
                _ => node::Inner::Drop,
            };
            ExprInner::Inline(ctor(child))
        }
        (Token::Word, op @ ("case" | "comp" | "pair" | "disconnect")) => {
            let (l, r) = (
                Arc::new(parse_expr::<J>(p, depth + 1)?),
                Arc::new(parse_expr::<J>(p, depth + 1)?),
            );
            let ctor: fn(_, _) -> _ = match op {
                "case" => node::Inner::Case,
                "comp" => node::Inner::Comp,
                "pair" => node::Inner::Pair,
                _ => node::Inner::Disconnect,
            };
            ExprInner::Inline(ctor(l, r))
        }
        (Token::Word, s) => ExprInner::Reference(Arc::from(s)),
        _ => return Err(fail_tok(tok)),
    };
    Ok(Expression { inner, position })
}

fn parse_cmr<J: Jet + 'static>(p: &mut Parser<'_>, depth: usize) -> Result<AstCmr, ErrorSet> {
    if p.eat("#{") {
        let expr = parse_expr::<J>(p, depth + 1)?;
        p.expect("}")?;
        Ok(AstCmr::Expr(Arc::new(expr)))
    } else if let Some(tok) = p.peek().filter(|s| s.token == Token::Cmr) {
        p.next();
        tok.slice[1..]
            .parse()
            .map(AstCmr::Literal)
            .map_err(|_| fail_tok(tok))
    } else {
        Err(p.fail())
    }
}

fn parse_literal(p: &mut Parser<'_>) -> Result<(Vec<u8>, usize, Position), ErrorSet> {
    let tok = p.next_tok()?;
    let (data, bit_length) = match tok.token {
        Token::Word if tok.slice == "_" => (vec![], 0),
        Token::Bin | Token::Hex => {
            let bits = if tok.token == Token::Bin { 1 } else { 4 };
            let s = &tok.slice.as_bytes()[2..];
            let data = s
                .chunks(8 / bits)
                .map(|c| {
                    c.iter().enumerate().fold(0u8, |acc, (i, &b)| {
                        let d = if b <= b'9' { b - b'0' } else { b - b'a' + 10 };
                        acc | (d << (8 - bits * (i + 1)))
                    })
                })
                .collect();
            (data, s.len() * bits)
        }
        _ => return Err(fail_tok(tok)),
    };
    Ok((data, bit_length, tok.position))
}

fn parse_type(p: &mut Parser<'_>, depth: usize) -> Result<Option<Type>, ErrorSet> {
    let mut lhs = parse_type_atom(p, depth)?;
    let mut chain = 0usize;
    while let Some(ctor) = match p.peek().map(|s| s.slice) {
        Some("+") => Some(Type::Sum as fn(_, _) -> _),
        Some("*") => Some(Type::Product as fn(_, _) -> _),
        _ => None,
    } {
        chain += 1;
        check_chain(chain, p.next_tok()?.position)?;
        let rhs = parse_type_atom(p, depth)?;
        lhs = lhs.zip(rhs).map(|(l, r)| ctor(Box::new(l), Box::new(r)));
    }
    Ok(lhs)
}

fn parse_type_atom(p: &mut Parser<'_>, depth: usize) -> Result<Option<Type>, ErrorSet> {
    let tok = p.next_tok()?;
    check_depth(depth, tok.position)?;
    let mut atom = match (tok.token, tok.slice) {
        (_, "1") => Some(Type::One),
        (_, "2") => Some(Type::Two),
        (Token::TwoExp, s) => Some(match s[2..].parse::<u32>() {
            Ok(0) => Type::One,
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
        check_chain(opts, tok.position)?;
        atom = atom.map(|ty| Type::Sum(Box::new(Type::One), Box::new(ty)));
    }
    Ok(atom)
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::jet::Core;

    #[test]
    fn iterative_ast_drop() {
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
    }

    #[test]
    fn fixed_vectors() {
        // Single line
        parse_line_vector::<Core>("a := b").unwrap();
        // Bad lex
        parse_line_vector::<Core>("?P<").unwrap_err();
        // Witness
        parse_line_vector::<Core>("U := witness").unwrap();
        // Name with type
        parse_line_vector::<Core>("U : T -> 1").unwrap();
        parse_line_vector::<Core>("U : 2 -> 1").unwrap();
        parse_line_vector::<Core>("U : 2^2 -> 1").unwrap();
        parse_line_vector::<Core>("U : 2^512 -> 1").unwrap();
        parse_line_vector::<Core>("U : (2^512) -> 1").unwrap();
        parse_line_vector::<Core>("U : (2^512 * 2^512) -> 1").unwrap();
        parse_line_vector::<Core>("U : 1 -> (2^512 * 2^512)").unwrap();
        // Witness with type and expression
        parse_line_vector::<Core>("U := witness : 1 -> 1").unwrap();
        parse_line_vector::<Core>("U := witness : _ -> 1").unwrap();
        parse_line_vector::<Core>("U := witness : 1 -> _").unwrap();
        parse_line_vector::<Core>("U := witness : _ -> _").unwrap();
        // Case with nested unit
        parse_line_vector::<Core>("ABC := case unit injl DEF").unwrap();
        // word hex
        parse_line_vector::<Core>("U := const 0xabcd").unwrap();
        // word bin
        parse_line_vector::<Core>("U := const 0b0101001011111000").unwrap();

        // asserts
        parse_line_vector::<Core>(
            "U := assertl unit #abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234",
        )
        .unwrap();
        parse_line_vector::<Core>("U := assertl unit #{comp iden iden}").unwrap();
        parse_line_vector::<Core>(
            "U := assertr #abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234abcd1234 unit",
        )
        .unwrap();
        parse_line_vector::<Core>("U := assertr #{comp iden iden} unit").unwrap();
    }

    #[test]
    fn simple_program() {
        parse_line_vector::<Core>(
            "
            v2 := unit : B -> 1                -- 62274a89
            v1 := pair v2 v2 : B -> (1 * 1)    -- 822d5a17
        ",
        )
        .unwrap();
    }

    #[test]
    fn display_optional_type() {
        // The `?` type shorthand (see the `Display` impls for `types::Final`
        // and `types::Incomplete`) means `1 + <type>`.
        let lines = parse_line_vector::<Core>("U : 2? -> 1").unwrap();
        assert_eq!(lines.len(), 1);
        assert_eq!(
            lines[0].arrow,
            (
                Some(Type::Sum(Box::new(Type::One), Box::new(Type::Two))),
                Some(Type::One),
            ),
        );

        // `?` binds tighter than `*` and `+`, mirroring the type `Display`
        // implementations; e.g. `2? * 2^2` is `(1 + 2) * 2^2`.
        let lines = parse_line_vector::<Core>("U : 2? * 2^2 -> 1").unwrap();
        assert_eq!(
            lines[0].arrow.0,
            Some(Type::Product(
                Box::new(Type::Sum(Box::new(Type::One), Box::new(Type::Two))),
                Box::new(Type::TwoTwoN(1)),
            )),
        );

        // Repeated `?` denotes nested optionals: `2??` is `1 + (1 + 2)`.
        let lines = parse_line_vector::<Core>("U : 2?? -> 1").unwrap();
        assert_eq!(
            lines[0].arrow.0,
            Some(Type::Sum(
                Box::new(Type::One),
                Box::new(Type::Sum(Box::new(Type::One), Box::new(Type::Two))),
            )),
        );

        // The shorthand may also appear inside expression type ascriptions.
        parse_line_vector::<Core>("U := witness : v + 2? -> v").unwrap();
    }
}
