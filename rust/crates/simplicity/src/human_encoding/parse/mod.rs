// SPDX-License-Identifier: MIT OR Apache-2.0

//! Parsing

pub(crate) mod ast;

use crate::dag::{Dag, DagLike, InternalSharing};
use crate::jet::Jet;
use crate::node::Inner;
use crate::types::{self, Type};
use std::collections::HashMap;
use std::sync::Arc;

use super::named_node::{NamedCommitNode, NamedConstructNode, Namer};
use super::{Error, ErrorSet, Position, WitnessOrHole};
use ast::{AstCmr, ExprInner};

type Roots = HashMap<Arc<str>, Arc<NamedCommitNode>>;
type Bindings<'a, T> = HashMap<&'a Arc<str>, T>;
type Construct<'b> = Arc<NamedConstructNode<'b>>;
type Combinator<'b> = Inner<Construct<'b>, Construct<'b>, WitnessOrHole>;

// Borrow the syntax and link children by index. Even a chain of thousands
// of named references can be walked and dropped without recursion.
struct Expr<'a, 'b> {
    position: Position,
    name: Option<&'a Arc<str>>,
    inner: Option<&'a ExprInner>,
    sources: Vec<Type<'b>>,
    targets: Vec<Type<'b>>,
    children: Dag<usize>,
    root: bool,
}

impl_dag_like!(impl ['a, 'b] (&'_ [Expr<'a, 'b>], usize) => Expr<'a, 'b> {
    self => &self.0[self.1];
    self.data().children.clone().map(|i| (self.0, i))
});

pub fn parse<J: Jet>(program: &str) -> Result<Roots, ErrorSet> {
    let lines = ast::parse_line_vector::<J>(program)?;
    types::Context::with_context(|ctx| {
        let mut errors = ErrorSet::new();
        let bindings = collect_lines(&ctx, &lines, &mut errors);
        let (nodes, names) = resolve_graph(bindings);
        let roots = build_roots(&ctx, &nodes, &names, &mut errors);
        check_linear_witnesses(&roots, &mut errors);
        errors.into_result(roots)
    })
}

fn collect_lines<'a, 'b>(
    ctx: &types::Context<'b>,
    lines: &'a [ast::Line],
    errors: &mut ErrorSet,
) -> Bindings<'a, Expr<'a, 'b>> {
    let mut bindings = HashMap::new();
    for line in lines {
        if line.name.as_ref() == "_" || line.name.starts_with("prim") {
            errors.add(line.position, Error::NameIllegal(line.name.clone()));
            continue;
        }
        let entry = bindings.entry(&line.name).or_insert_with(|| Expr {
            position: line.position,
            name: Some(&line.name),
            inner: None,
            sources: Vec::new(),
            targets: Vec::new(),
            children: Dag::Nullary,
            root: true,
        });
        if let Some(expr) = &line.expression {
            if entry.inner.is_some() {
                errors.add(expr.position, Error::NameRepeated(line.name.clone()));
            } else {
                entry.inner = Some(&expr.inner);
            }
        }
        if let Some(ty) = &line.arrow.0 {
            entry.sources.push(ty.reify(ctx));
        }
        if let Some(ty) = &line.arrow.1 {
            entry.targets.push(ty.reify(ctx));
        }
    }
    bindings
}

fn inline_children(inner: Option<&ExprInner>) -> Dag<&ast::Expression> {
    use ExprInner::*;
    match inner {
        None | Some(Reference(_)) => Dag::Nullary,
        Some(AssertL(l, cmr)) => cmr.as_expr().map_or(Dag::Unary(l), |r| Dag::Binary(l, r)),
        Some(AssertR(cmr, r)) => cmr.as_expr().map_or(Dag::Unary(r), |l| Dag::Binary(l, r)),
        Some(Inline(inner)) => inner.as_dag(),
    }
}

fn resolve_graph<'a, 'b>(
    mut pending: Bindings<'a, Expr<'a, 'b>>,
) -> (Vec<Expr<'a, 'b>>, Bindings<'a, usize>) {
    let mut nodes = Vec::with_capacity(pending.len());
    let mut resolved = HashMap::with_capacity(pending.len());
    let mut stack = Vec::new();
    let names: Vec<_> = pending.keys().copied().collect();
    for name in names {
        let Some(binding) = pending.remove(name) else {
            continue;
        };
        stack.push((nodes.len(), false));
        nodes.push(binding);
        while let Some((i, done)) = stack.pop() {
            if done {
                if let Some(name) = nodes[i].name {
                    resolved.insert(name, i);
                }
                continue;
            }
            stack.push((i, true));
            let inner = nodes[i].inner;
            let mut push = |child| {
                let index = nodes.len();
                nodes.push(child);
                stack.push((index, false));
                index
            };
            if let Some(ExprInner::Reference(name)) = inner {
                // Active bindings are in neither map. A back edge, like an
                // unknown name, stays childless for the missing-name diagnostic.
                let child = pending
                    .remove(name)
                    .map(push)
                    .or_else(|| resolved.get(name).copied());
                if let Some(child) = child {
                    nodes[child].root = false;
                    nodes[i].children = Dag::Unary(child);
                }
                continue;
            }
            nodes[i].children = inline_children(inner).map(|expr| {
                push(Expr {
                    position: expr.position,
                    name: None,
                    inner: Some(&expr.inner),
                    sources: Vec::new(),
                    targets: Vec::new(),
                    children: Dag::Nullary,
                    root: false,
                })
            });
        }
    }
    (nodes, resolved)
}

fn build_roots<'b>(
    ctx: &types::Context<'b>,
    nodes: &[Expr<'_, 'b>],
    names: &Bindings<'_, usize>,
    errors: &mut ErrorSet,
) -> Roots {
    let namer = Namer::default();
    let mut assigned = HashMap::<Position, Arc<str>>::new();
    let mut inline_name = |position, inner: &Combinator<'b>| {
        if let Inner::Witness(WitnessOrHole::TypedHole(hole)) = inner {
            return hole.clone();
        }
        let name = assigned.entry(position).or_insert_with(|| {
            loop {
                let candidate: Arc<str> = namer.assign_name(inner.as_ref()).into();
                if !names.contains_key(&candidate) {
                    break candidate;
                }
            }
        });
        name.clone()
    };

    let mut order: Vec<_> = (0..nodes.len()).filter(|&i| nodes[i].root).collect();
    order.sort_unstable_by_key(|&i| nodes[i].name);
    let mut roots = Roots::new();
    for index in order {
        let name = nodes[index].name.unwrap();
        let mut converted: Vec<Option<Construct>> = Vec::new();
        for data in (nodes, index).post_order_iter::<InternalSharing>() {
            let left = data.left_index.and_then(|i| converted[i].clone());
            let right = data.right_index.and_then(|i| converted[i].clone());
            let node = lower(ctx, data.node.data(), left, right, &mut inline_name, errors);
            converted.push(node);
        }
        let Some(Some(root)) = converted.pop() else {
            continue;
        };
        match root.finalize_types_inner(name.as_ref() == "main") {
            Ok(root) => {
                roots.insert(name.clone(), root);
            }
            Err(errs) => errors.merge(&errs),
        }
    }
    roots
}

fn lower<'b>(
    ctx: &types::Context<'b>,
    expr: &Expr<'_, 'b>,
    left: Option<Construct<'b>>,
    right: Option<Construct<'b>>,
    inline_name: &mut impl FnMut(Position, &Combinator<'b>) -> Arc<str>,
    errors: &mut ErrorSet,
) -> Option<Construct<'b>> {
    use ExprInner::*;
    let pos = expr.position;
    let inner = match expr.inner {
        None => {
            errors.add(pos, Error::NameIncomplete(expr.name.unwrap().clone()));
            return None;
        }
        Some(Reference(target)) => {
            if matches!(expr.children, Dag::Nullary) {
                errors.add(pos, Error::NameMissing(target.clone()));
            }
            return match expr.name {
                Some(name) => Some(Arc::new(left?.renamed(name.clone()))),
                None => left,
            };
        }
        Some(AssertL(_, AstCmr::Literal(cmr))) => Inner::AssertL(left?, *cmr),
        Some(AssertR(AstCmr::Literal(cmr), _)) => Inner::AssertR(*cmr, left?),
        Some(AssertL(..)) => Inner::AssertL(left?, right?.cmr()),
        Some(AssertR(..)) => Inner::AssertR(left?.cmr(), right?),
        Some(Inline(inner)) => inner
            .as_ref()
            .map_left_right(|_| left, |_| right.clone())
            .map_disconnect(|_| right)
            .map_witness(WitnessOrHole::shallow_clone)
            .transpose_disconnect()?
            .transpose()?,
    };
    let name = expr
        .name
        .cloned()
        .unwrap_or_else(|| inline_name(pos, &inner));
    NamedConstructNode::new(
        ctx,
        name,
        pos,
        expr.sources.as_slice().into(),
        expr.targets.as_slice().into(),
        inner,
    )
    .map(Arc::new)
    .map_err(|err| errors.add(pos, err))
    .ok()
}

fn check_linear_witnesses(roots: &Roots, errors: &mut ErrorSet) {
    for root in roots.values() {
        let nodes: Vec<_> = root.as_ref().post_order_iter::<InternalSharing>().collect();
        let mut paths = vec![0usize; nodes.len()];
        paths[nodes.len() - 1] = 1;
        let mut counts: HashMap<Arc<str>, usize> = HashMap::new();

        for data in nodes.iter().rev() {
            let count = paths[data.index];
            for child in [data.left_index, data.right_index].into_iter().flatten() {
                paths[child] = paths[child].saturating_add(count);
            }
            if matches!(data.node.inner(), Inner::Disconnect(..) | Inner::Witness(_)) {
                let total = counts.entry(Arc::clone(data.node.name())).or_insert(0);
                *total = total.saturating_add(count);
            }
        }

        for (name, count) in counts {
            if count > 1 {
                errors.add_no_position(Error::WitnessDisconnectRepeated { name, count });
            }
        }
    }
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
    fn parse_diagnostic_errors_and_forward_alias() {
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
    }

    #[test]
    fn parse_and_execute_programs() {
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
            let sig = hex::decode_to_array(
                "e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca8215\
                 25f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0",
            )
            .unwrap();
            assert_cmr_witness(
                "wit1 := witness : 1 -> 2^512 \
                 const1 := const 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9\
                 0000000000000000000000000000000000000000000000000000000000000000 : 1 -> 2^512 \
                 pr1 := pair const1 wit1 : 1 -> (2^512 * 2^512) \
                 jt2 := jet_bip_0340_verify : (2^512 * 2^512) -> 1 \
                 main := comp pr1 jt2 : 1 -> 1",
                "8a9e97676b24be7797d9ee0bf32dd76bcd78028e973025f785eae8dc91c8a0da",
                &[("wit1", Value::u512(sig))],
                &dummy,
            );
        }
    }

    #[test]
    fn parse_const_word_literals() {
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

    #[test]
    fn shared_names_and_deep_aliases() {
        use std::fmt::Write;
        let mut program = String::from("n0 := comp unit unit\n");
        for i in 1..=8192 {
            writeln!(program, "n{i} := n{}", i - 1).unwrap();
        }
        program.push_str("z := n8192\na := n8192\n");
        let roots = parse::<Core>(&program).unwrap();
        assert_eq!(roots.len(), 2);
        for name in ["a", "z"] {
            let Inner::Comp(left, right) = roots[name].inner() else {
                panic!("alias did not resolve to comp");
            };
            assert_eq!(left.name().as_ref(), "ut1");
            assert_eq!(right.name().as_ref(), "ut2");
        }
    }

    #[test]
    fn inline_name_collisions_and_phase_errors() {
        assert!(matches!(
            parse::<Core>("_ := unit").unwrap_err().first_error(),
            Some((_, Error::NameIllegal(n))) if n.as_ref() == "_"
        ));
        assert!(matches!(
            parse::<Core>("prim_x := unit").unwrap_err().first_error(),
            Some((_, Error::NameIllegal(n))) if n.as_ref() == "prim_x"
        ));
        assert!(matches!(
            parse::<Core>("x := unit\nx := iden").unwrap_err().first_error(),
            Some((_, Error::NameRepeated(n))) if n.as_ref() == "x"
        ));
        assert!(matches!(
            parse::<Core>("x : 1 -> 1\nmain := comp x unit").unwrap_err().first_error(),
            Some((_, Error::NameIncomplete(n))) if n.as_ref() == "x"
        ));

        // Inline expressions skip user-occupied names, while typed holes keep `?name`.
        let forest = parse::<Core>(
            "ut1 := iden\n\
             hole := unit\n\
             main := comp (disconnect (pair unit unit) ?hole) unit",
        )
        .unwrap();
        let names: Vec<_> = forest["main"]
            .as_ref()
            .post_order_iter::<InternalSharing>()
            .map(|d| d.node.name().as_ref().to_owned())
            .collect();
        assert!(!names.iter().any(|n| n == "ut1"));
        assert!(
            forest["main"]
                .as_ref()
                .post_order_iter::<InternalSharing>()
                .any(|d| matches!(d.node.inner(), Inner::Disconnect(_, h) if h.as_ref() == "hole"))
        );
    }
}
