// SPDX-License-Identifier: MIT OR Apache-2.0

//! Parsing

pub(crate) mod ast;

use crate::dag::{Dag, DagLike, InternalSharing, drain_arc};
use crate::jet::Jet;
use crate::node;
use crate::types::{self, Type};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::named_node::{NamedCommitNode, NamedConstructNode, Namer};
use super::{Error, ErrorSet, Position, WitnessOrHole};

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

impl_dag_like!(impl ['brand] &'_ ResolvedExpression<'brand> => ResolvedExpression<'brand> {
    self => self;
    match &self.inner {
        ResolvedInner::Missing(_) | ResolvedInner::NoExpr(_) => Dag::Nullary,
        ResolvedInner::Reference(c) => Dag::Unary(c),
        ResolvedInner::AssertL(l, r) | ResolvedInner::AssertR(l, r) => Dag::Binary(l, r),
        ResolvedInner::Inline(inner) => inner.as_dag().map(|n| n),
    }
});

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
        drain_arc(self, |expr| {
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
            entry.user_source_types.push(ty.reify(&inference_context));
        }
        if let Some(ty) = line.arrow.1 {
            entry.user_target_types.push(ty.reify(&inference_context));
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
    let namer = Namer::default();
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
    use crate::{
        BitMachine, Value,
        dag::MaxSharing,
        human_encoding::Forest,
        jet::{Core, CoreEnv, JetEnvironment},
        node::Inner,
        value::Word,
    };

    fn assert_cmr_witness<JE: JetEnvironment>(s: &str, cmr: &str, wit: &[(&str, Value)], env: &JE) {
        let forest = parse::<JE::Jet>(s).unwrap();
        assert_eq!(forest.len(), 1);
        let main = &forest["main"];
        assert_eq!(main.cmr().to_string(), cmr);
        let map = wit
            .iter()
            .map(|(k, v)| (Arc::from(*k), v.clone()))
            .collect();
        let prog = types::Context::with_context(|ctx| {
            main.to_construct_node(&ctx, &map, &forest)
                .finalize_unpruned()
                .unwrap()
        });
        BitMachine::for_program(&prog)
            .unwrap()
            .exec(&prog, env)
            .unwrap();
    }

    #[test]
    fn parse_errors_and_programs() {
        for (src, needle) in [
            ("main := a", "name `a` is referred to but does not exist"),
            (
                "main := unit : 1 -> 2",
                "failed to apply bound `2` to existing bound `1`",
            ),
            (
                "main := pair unit unit",
                "failed to apply bound `1 × 1` to existing bound `1`",
            ),
            (
                "main := comp main unit",
                "name `main` is referred to but does not exist",
            ),
            (
                "wit1 := witness main := comp wit1 comp disconnect iden ?dis2 unit wit1 := witness dis2 := wit1",
                "name `wit1` occured mulitple times",
            ),
        ] {
            let msg = parse::<Core>(src).unwrap_err().to_string();
            assert!(msg.contains(needle), "{needle} not in {msg}");
        }
        assert!(
            Forest::parse::<Core>("main := x x := unit")
                .unwrap()
                .string_serialize()
                .contains("main := unit")
        );

        let env = CoreEnv::new();
        assert_cmr_witness(
            "main := unit",
            "c40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7",
            &[],
            &env,
        );
        assert_cmr_witness(
            "wit1 := witness : 1 -> 2^32 wit2 := witness : 1 -> 2^32 \
             wits_are_equal := comp (pair wit1 wit2) jet_eq_32 : 1 -> 2 \
             main := comp wits_are_equal jet_verify : 1 -> 1",
            "ee2d966aeccfba7f1f1e54bc130237a6ae575db9c1132193d513aeb14b18151a",
            &[
                ("wit1", Value::u32(0x0001_0203)),
                ("wit2", Value::u32(0x0001_0203)),
            ],
            &env,
        );

        #[cfg(feature = "elements")]
        {
            let dummy = crate::jet::elements::ElementsEnv::dummy();
            assert_cmr_witness(
                "main := unit",
                "c40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7",
                &[],
                &dummy,
            );
            let sig = hex::decode_to_array("e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca821525f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0").unwrap();
            assert_cmr_witness(
                "wit1 := witness : 1 -> 2^512 \
                 const1 := const 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f90000000000000000000000000000000000000000000000000000000000000000 : 1 -> 2^512 \
                 pr1 := pair const1 wit1 : 1 -> (2^512 * 2^512) \
                 jt2 := jet_bip_0340_verify : (2^512 * 2^512) -> 1 \
                 main := comp pr1 jt2 : 1 -> 1",
                "8a9e97676b24be7797d9ee0bf32dd76bcd78028e973025f785eae8dc91c8a0da",
                &[("wit1", Value::u512(sig))],
                &dummy,
            );
        }

        for (human, word) in [
            ("0b0", Word::u1(0)),
            ("0b1", Word::u1(1)),
            ("0b00", Word::u2(0)),
            ("0b11", Word::u2(3)),
            ("0b0000", Word::u4(0)),
            ("0b1111", Word::u4(15)),
            ("0b00000000", Word::u8(0)),
            ("0b11111111", Word::u8(0xff)),
            ("0b00000001001000110100010101100111", Word::u32(0x0123_4567)),
            ("0x0", Word::u4(0)),
            ("0xf", Word::u4(0xf)),
            ("0x00", Word::u8(0)),
            ("0xff", Word::u8(0xff)),
            ("0xdeadbeef", Word::u32(0xdead_beef)),
        ] {
            let forest = parse::<Core>(&format!("main := comp const {human} unit")).unwrap();
            assert_eq!(forest.len(), 1);
            for d in forest["main"].clone().post_order_iter::<MaxSharing<_>>() {
                if let Inner::Word(w) = d.node.inner() {
                    assert_eq!(&word, w);
                }
            }
        }
    }
}
