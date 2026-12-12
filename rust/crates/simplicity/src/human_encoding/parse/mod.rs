// SPDX-License-Identifier: MIT OR Apache-2.0

//! Parsing

pub(crate) mod ast;

use crate::dag::{Dag, DagLike, InternalSharing};
use crate::jet::Jet;
use crate::node;
use crate::types::{self, Type};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::named_node::{NamedCommitNode, NamedConstructNode, Namer};
use super::{Error, ErrorSet, Position, WitnessOrHole};

fn drain<T>(node: &mut T, detach: impl Fn(&mut T) -> Dag<Arc<T>>) {
    let mut stack = Vec::new();
    detach(node).map(|c| stack.push(c));
    while let Some(child) = stack.pop() {
        if let Some(mut child) = Arc::into_inner(child) {
            detach(&mut child).map(|c| stack.push(c));
        }
    }
}

#[derive(Default)]
struct Unresolved<'brand> {
    position: Position,
    name: Option<Arc<str>>,
    expr: Option<ast::ExprInner>,
    user_source_types: Vec<Type<'brand>>,
    user_target_types: Vec<Type<'brand>>,
}

type ExprRef<'b> = Arc<ResolvedExpression<'b>>;

struct ResolvedExpression<'brand> {
    inner: ResolvedInner<'brand>,
    position: Position,
    name: Option<Arc<str>>,
    user_source_types: Arc<[Type<'brand>]>,
    user_target_types: Arc<[Type<'brand>]>,
}

impl<'brand> DagLike for &'_ ResolvedExpression<'brand> {
    type Node = ResolvedExpression<'brand>;
    fn data(&self) -> &ResolvedExpression<'brand> {
        self
    }

    fn as_dag_node(&self) -> Dag<Self> {
        match &self.inner {
            ResolvedInner::Missing(_) | ResolvedInner::NoExpr(_) => Dag::Nullary,
            ResolvedInner::Reference(c) => Dag::Unary(c),
            ResolvedInner::AssertL(l, r) | ResolvedInner::AssertR(l, r) => Dag::Binary(l, r),
            ResolvedInner::Inline(inner) => inner.as_dag().map(|n| n),
        }
    }
}

enum ResolvedInner<'brand> {
    Missing(Arc<str>),
    NoExpr(Arc<str>),
    Reference(ExprRef<'brand>),
    AssertL(ExprRef<'brand>, ExprRef<'brand>),
    AssertR(ExprRef<'brand>, ExprRef<'brand>),
    Inline(node::Inner<ExprRef<'brand>, ExprRef<'brand>, WitnessOrHole>),
}

impl Drop for ResolvedExpression<'_> {
    fn drop(&mut self) {
        use ResolvedInner::*;
        drain(self, |expr| {
            match std::mem::replace(&mut expr.inner, Inline(node::Inner::Unit)) {
                Missing(_) | NoExpr(_) => Dag::Nullary,
                Reference(c) => Dag::Unary(c),
                AssertL(l, r) | AssertR(l, r) => Dag::Binary(l, r),
                Inline(inner) => inner.into_dag(),
            }
        });
    }
}

pub fn parse<J: Jet>(program: &str) -> Result<HashMap<Arc<str>, Arc<NamedCommitNode>>, ErrorSet> {
    types::Context::with_context(|ctx| parse_inner::<J>(ctx, program))
}

fn parse_inner<J: Jet>(
    inference_context: types::Context<'_>,
    program: &str,
) -> Result<HashMap<Arc<str>, Arc<NamedCommitNode>>, ErrorSet> {
    let mut errors = ErrorSet::new();
    // Step 1: Read expressions into HashMap, checking for dupes and illegal names.
    let mut unresolved = HashMap::<Arc<str>, Unresolved>::new();
    for line in ast::parse_line_vector::<J>(program)? {
        if line.name.as_ref() == "_" || line.name.starts_with("prim") {
            errors.add(line.position, Error::NameIllegal(line.name));
            continue;
        }
        let entry = unresolved
            .entry(Arc::clone(&line.name))
            .or_insert_with(|| Unresolved {
                position: line.position,
                name: Some(Arc::clone(&line.name)),
                ..Default::default()
            });
        if let Some(mut expr) = line.expression {
            if entry.expr.is_some() {
                errors.add(expr.position, Error::NameRepeated(line.name));
            } else {
                entry.expr = Some(expr.take_inner());
            }
        }
        if let Some(ty) = line.arrow.0 {
            entry
                .user_source_types
                .push(ty.reify(&inference_context, line.position, 0)?);
        }
        if let Some(ty) = line.arrow.1 {
            entry
                .user_target_types
                .push(ty.reify(&inference_context, line.position, 0)?);
        }
    }

    // Step 2: Resolve every name iteratively across disconnected components.
    let mut resolved_map = HashMap::<Arc<str>, ExprRef>::with_capacity(unresolved.len());
    let mut referenced = HashSet::<Arc<str>>::new();
    while let Some(root_name) = unresolved.keys().next().cloned() {
        let mut stack = vec![(unresolved.remove(&root_name).unwrap(), false)];
        let mut inline_stack: Vec<ExprRef> = vec![];

        while let Some((item, done)) = stack.pop() {
            if !done {
                let inline = |e: &ast::Expression| Unresolved {
                    position: e.position,
                    expr: Some(e.inner.clone()),
                    ..Default::default()
                };
                let kids = match &item.expr {
                    None => [None, None],
                    Some(ast::ExprInner::Reference(r)) => [unresolved.remove(r), None],
                    Some(ast::ExprInner::AssertL(l, cmr)) => {
                        [Some(inline(l)), cmr.as_expr().map(inline)]
                    }
                    Some(ast::ExprInner::AssertR(cmr, r)) => {
                        [cmr.as_expr().map(inline), Some(inline(r))]
                    }
                    Some(ast::ExprInner::Inline(inner)) => match inner.as_dag() {
                        Dag::Nullary => [None, None],
                        Dag::Unary(c) => [Some(inline(c)), None],
                        Dag::Binary(l, r) => [Some(inline(l)), Some(inline(r))],
                    },
                };
                stack.push((item, true));
                stack.extend(kids.into_iter().flatten().map(|k| (k, false)));
                continue;
            }

            let mut pop = || inline_stack.pop().unwrap();
            let inner = match item.expr {
                None => ResolvedInner::NoExpr(Arc::clone(item.name.as_ref().unwrap())),
                Some(ast::ExprInner::Reference(ref_name)) => match resolved_map.get(&ref_name) {
                    Some(r) => {
                        referenced.insert(ref_name);
                        ResolvedInner::Reference(Arc::clone(r))
                    }
                    None => ResolvedInner::Missing(ref_name),
                },
                Some(ast::ExprInner::AssertL(_, ast::AstCmr::Literal(cmr))) => {
                    ResolvedInner::Inline(node::Inner::AssertL(pop(), cmr))
                }
                Some(ast::ExprInner::AssertR(ast::AstCmr::Literal(cmr), _)) => {
                    ResolvedInner::Inline(node::Inner::AssertR(cmr, pop()))
                }
                Some(ast::ExprInner::AssertL(..)) => ResolvedInner::AssertL(pop(), pop()),
                Some(ast::ExprInner::AssertR(..)) => ResolvedInner::AssertR(pop(), pop()),
                Some(ast::ExprInner::Inline(inner)) => ResolvedInner::Inline(
                    inner
                        .as_ref()
                        .map(|_| pop())
                        .map_disconnect(|_| pop())
                        .map_witness(WitnessOrHole::shallow_clone),
                ),
            };
            let name = item.name;
            let node = Arc::new(ResolvedExpression {
                inner,
                position: item.position,
                name: name.clone(),
                user_source_types: Arc::from(item.user_source_types),
                user_target_types: Arc::from(item.user_target_types),
            });
            if let Some(name) = name {
                resolved_map.insert(name, node);
            } else {
                inline_stack.push(node);
            }
        }
        assert!(inline_stack.is_empty());
    }

    // Step 3: Convert each root DAG into NamedCommitNodes.
    let mut roots = HashMap::<Arc<str>, Arc<NamedCommitNode>>::new();
    let mut namer = Namer::new();
    let mut inline_names = HashMap::<Position, Arc<str>>::new();
    let mut root_names: Vec<_> = resolved_map
        .keys()
        .filter(|n| !referenced.contains(*n))
        .collect();
    root_names.sort_unstable();
    for name in root_names {
        let expr = &resolved_map[name];
        let mut converted: Vec<Option<Arc<NamedConstructNode>>> = vec![];
        for data in expr.as_ref().post_order_iter::<InternalSharing>() {
            let left = data.left_index.and_then(|idx| converted[idx].clone());
            let right = data.right_index.and_then(|idx| converted[idx].clone());

            let maybe_inner = match &data.node.inner {
                ResolvedInner::Missing(name) => {
                    errors.add(data.node.position, Error::NameMissing(Arc::clone(name)));
                    None
                }
                ResolvedInner::NoExpr(name) => {
                    errors.add(data.node.position, Error::NameIncomplete(Arc::clone(name)));
                    None
                }
                ResolvedInner::Reference(..) => {
                    let child = match &data.node.name {
                        Some(n) => left.map(|node| Arc::new(node.renamed(Arc::clone(n)))),
                        None => left,
                    };
                    converted.push(child);
                    continue;
                }
                ResolvedInner::AssertL(..) => left
                    .zip(right)
                    .map(|(l, r)| node::Inner::AssertL(l, r.cmr())),
                ResolvedInner::AssertR(..) => left
                    .zip(right)
                    .map(|(l, r)| node::Inner::AssertR(l.cmr(), r)),
                ResolvedInner::Inline(inner) => inner
                    .as_ref()
                    .map_left_right(|_| left, |_| right.clone())
                    .map_disconnect(|_| right)
                    .map_witness(WitnessOrHole::shallow_clone)
                    .transpose_disconnect()
                    .and_then(node::Inner::transpose),
            };

            let node = maybe_inner.and_then(|inner| {
                let node_name = data.node.name.clone().unwrap_or_else(|| {
                    let name = inline_names.entry(data.node.position).or_insert_with(|| {
                        loop {
                            let name: Arc<str> = namer.assign_name(inner.as_ref()).into();
                            if !resolved_map.contains_key(&name)
                                || matches!(
                                    inner,
                                    node::Inner::Witness(WitnessOrHole::TypedHole(_))
                                )
                            {
                                break name;
                            }
                        }
                    });
                    Arc::clone(name)
                });
                NamedConstructNode::new(
                    &inference_context,
                    node_name,
                    data.node.position,
                    Arc::clone(&data.node.user_source_types),
                    Arc::clone(&data.node.user_target_types),
                    inner,
                )
                .map(Arc::new)
                .map_err(|e| errors.add(data.node.position, e))
                .ok()
            });
            converted.push(node);
        }

        if let Some(Some(root)) = converted.pop() {
            match root.finalize_types_inner(name.as_ref() == "main") {
                Ok(root) => {
                    roots.insert(Arc::clone(name), root);
                }
                Err(errs) => errors.merge(&errs),
            }
        }
    }

    // Step 4: Count the number of paths reaching each witness/disconnect node per root.
    for root in roots.values() {
        let nodes: Vec<_> = root.as_ref().post_order_iter::<InternalSharing>().collect();
        let mut paths = vec![0usize; nodes.len()];
        paths[nodes.len() - 1] = 1;
        let mut counts = HashMap::new();
        for data in nodes.iter().rev() {
            let count = paths[data.index];
            for child in [data.left_index, data.right_index].into_iter().flatten() {
                paths[child] = paths[child].saturating_add(count);
            }
            if matches!(
                data.node.inner(),
                node::Inner::Disconnect(..) | node::Inner::Witness(_)
            ) {
                let total = counts.entry(Arc::clone(data.node.name())).or_insert(0usize);
                *total = total.saturating_add(count);
            }
        }
        for (name, count) in counts {
            if count > 1 {
                errors.add_no_position(Error::WitnessDisconnectRepeated { name, count });
            }
        }
    }

    errors.into_result(roots)
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::dag::MaxSharing;
    use crate::human_encoding::Forest;
    use crate::jet::{Core, CoreEnv, JetEnvironment};
    use crate::node::Inner;
    use crate::value::Word;
    use crate::{BitMachine, Value};

    fn assert_cmr_witness<JE: JetEnvironment>(
        s: &str,
        cmr: &str,
        witness: &HashMap<Arc<str>, Value>,
        env: &JE,
    ) {
        match parse::<JE::Jet>(s) {
            Ok(forest) => {
                assert_eq!(forest.len(), 1);
                let main = &forest["main"];
                assert_eq!(main.cmr().to_string(), cmr);

                let program = types::Context::with_context(|ctx| {
                    main.to_construct_node(&ctx, witness, &forest)
                        .finalize_unpruned()
                        .expect("finalize")
                });

                let mut mac =
                    BitMachine::for_program(&program).expect("program has reasonable bounds");
                mac.exec(&program, env).expect("execute");
            }
            Err(errs) => {
                println!("\nErrors:\n{}", errs);
                panic!("Failed to parse program:\n{}", s);
            }
        }
    }

    fn error_contains<T>(res: Result<T, ErrorSet>, s: &str) {
        match res {
            Ok(_) => panic!("expected error, but result was Ok"),
            Err(errs) => {
                let e_msg = errs.to_string();
                assert!(
                    e_msg.contains(s),
                    "Did not find search string {} in error string: {}",
                    s,
                    e_msg,
                );
            }
        }
    }

    fn assert_const<J: Jet>(s: &str, word: Word) {
        match parse::<J>(s) {
            Ok(forest) => {
                assert_eq!(forest.len(), 1);
                let main = &forest["main"];

                for data in main.clone().post_order_iter::<MaxSharing<_>>() {
                    if let Inner::Word(parsed_word) = data.node.inner() {
                        assert_eq!(&word, parsed_word);
                    }
                }
            }
            Err(errs) => {
                println!("\nErrors:\n{}", errs);
                panic!("Failed to parse program:\n{}", s);
            }
        }
    }

    #[test]
    fn errors() {
        error_contains(
            parse::<Core>("main := a"),
            "name `a` is referred to but does not exist",
        );
        error_contains(
            parse::<Core>("main := unit : 1 -> 2"),
            "failed to apply bound `2` to existing bound `1`",
        );
        error_contains(
            parse::<Core>("main := pair unit unit"),
            "failed to apply bound `1 × 1` to existing bound `1`",
        );
    }

    #[test]
    fn simple_program() {
        let empty = HashMap::new();
        assert_cmr_witness::<CoreEnv>(
            "main := unit",
            "c40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7",
            &empty,
            &CoreEnv::new(),
        );

        let witness = HashMap::from([
            (Arc::from("wit1"), Value::u32(0x00010203)),
            (Arc::from("wit2"), Value::u32(0x00010203)),
        ]);
        assert_cmr_witness::<CoreEnv>(
            "
                wit1 := witness : 1 -> 2^32
                wit2 := witness : 1 -> 2^32

                wits_are_equal := comp (pair wit1 wit2) jet_eq_32 : 1 -> 2
                main := comp wits_are_equal jet_verify            : 1 -> 1
            ",
            "ee2d966aeccfba7f1f1e54bc130237a6ae575db9c1132193d513aeb14b18151a",
            &witness,
            &CoreEnv::new(),
        );
    }

    #[test]
    fn circular_program() {
        error_contains(
            parse::<Core>("main := comp main unit"),
            "name `main` is referred to but does not exist",
        );
    }

    #[test]
    fn preserve_name() {
        let program = &Forest::parse::<Core>("main := x    x := unit").unwrap();
        assert!(program.string_serialize().contains("main := unit"));
    }

    #[test]
    #[cfg(feature = "elements")]
    fn bip340_program() {
        use crate::jet::elements::ElementsEnv;

        let empty = HashMap::new();
        let dummy = ElementsEnv::dummy();
        assert_cmr_witness::<ElementsEnv<elements::Transaction>>(
            "main := unit",
            "c40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7",
            &empty,
            &dummy,
        );

        // See https://github.com/bitcoin/bips/blob/master/bip-0340/test-vectors.csv
        let sig = [
            0xe9, 0x07, 0x83, 0x1f, 0x80, 0x84, 0x8d, 0x10, 0x69, 0xa5, 0x37, 0x1b, 0x40, 0x24,
            0x10, 0x36, 0x4b, 0xdf, 0x1c, 0x5f, 0x83, 0x07, 0xb0, 0x08, 0x4c, 0x55, 0xf1, 0xce,
            0x2d, 0xca, 0x82, 0x15, 0x25, 0xf6, 0x6a, 0x4a, 0x85, 0xea, 0x8b, 0x71, 0xe4, 0x82,
            0xa7, 0x4f, 0x38, 0x2d, 0x2c, 0xe5, 0xeb, 0xee, 0xe8, 0xfd, 0xb2, 0x17, 0x2f, 0x47,
            0x7d, 0xf4, 0x90, 0x0d, 0x31, 0x05, 0x36, 0xc0,
        ];

        let signature = HashMap::from([(Arc::from("wit1"), Value::u512(sig))]);
        assert_cmr_witness::<ElementsEnv<elements::Transaction>>(
            "
                -- Witnesses
                wit1 := witness : 1 -> 2^512

                -- Constants
                const1 := const 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f90000000000000000000000000000000000000000000000000000000000000000 : 1 -> 2^512 -- ef40cb78

                -- Program code
                pr1 := pair const1 wit1    : 1 -> (2^512 * 2^512) -- 8080ed5e
                jt2 := jet_bip_0340_verify : (2^512 * 2^512) -> 1 -- af924cbe

                main := comp pr1 jt2       : 1 -> 1               -- 3f6422da
            ",
           "8a9e97676b24be7797d9ee0bf32dd76bcd78028e973025f785eae8dc91c8a0da",
            &signature,
            &dummy
        );
    }

    #[test]
    fn const_word() {
        let human_words = [
            ("0b0", Word::u1(0b0)),
            ("0b1", Word::u1(0b1)),
            ("0b00", Word::u2(0b00)),
            ("0b11", Word::u2(0b11)),
            ("0b0000", Word::u4(0b0000)),
            ("0b1111", Word::u4(0b1111)),
            ("0b00000000", Word::u8(0b00000000)),
            ("0b11111111", Word::u8(0b11111111)),
            (
                "0b00000001001000110100010101100111",
                Word::u32(u32::from_be_bytes([
                    0b00000001, 0b00100011, 0b01000101, 0b01100111,
                ])),
            ),
            ("0x0", Word::u4(0x0)),
            ("0xf", Word::u4(0xf)),
            ("0x00", Word::u8(0x00)),
            ("0xff", Word::u8(0xff)),
            (
                "0xdeadbeef",
                Word::u32(u32::from_be_bytes([0xde, 0xad, 0xbe, 0xef])),
            ),
        ];

        for (human, word) in human_words {
            let s = format!("main := comp const {human} unit");
            assert_const::<Core>(s.as_str(), word);
        }
    }

    #[test]
    fn duplicate_witness_in_disconnected_branch() {
        error_contains(
            parse::<Core>(
                "
                wit1 := witness
                main := comp wit1 comp disconnect iden ?dis2 unit

                wit1 := witness
                dis2 := wit1
            ",
            ),
            "name `wit1` occured mulitple times",
        );
    }
}
