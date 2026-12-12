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

struct ResolvedGraph<'brand> {
    nodes: HashMap<Arc<str>, ExprRef<'brand>>,
    referenced: HashSet<Arc<str>>,
}

impl<'brand> ResolvedGraph<'brand> {
    fn root_names(&self) -> Vec<&Arc<str>> {
        let mut names: Vec<_> = self
            .nodes
            .keys()
            .filter(|name| !self.referenced.contains(*name))
            .collect();
        names.sort_unstable();
        names
    }
}

enum ResolveStep<'brand> {
    Visit(Unresolved<'brand>),
    Finish(Unresolved<'brand>),
}

/// Assigns deterministic, collision-safe names to unnamed inline expressions.
struct InlineNameAllocator<'a, 'brand> {
    namer: Namer,
    assigned: HashMap<Position, Arc<str>>,
    taken_names: &'a HashMap<Arc<str>, ExprRef<'brand>>,
}

impl<'a, 'brand> InlineNameAllocator<'a, 'brand> {
    fn new(taken_names: &'a HashMap<Arc<str>, ExprRef<'brand>>) -> Self {
        Self {
            namer: Namer::default(),
            assigned: HashMap::new(),
            taken_names,
        }
    }

    fn name_for<C, X>(
        &mut self,
        explicit_name: Option<&Arc<str>>,
        position: Position,
        inner: &node::Inner<C, X, WitnessOrHole>,
    ) -> Arc<str> {
        if let Some(name) = explicit_name {
            return Arc::clone(name);
        }
        let name = self.assigned.entry(position).or_insert_with(|| {
            // Typed holes keep their user-written `?name`, even when a top-level
            // binding in the same file uses that name.
            if let node::Inner::Witness(WitnessOrHole::TypedHole(hole)) = inner {
                return Arc::clone(hole);
            }
            loop {
                let candidate: Arc<str> = self.namer.assign_name(inner.as_ref()).into();
                if !self.taken_names.contains_key(&candidate) {
                    break candidate;
                }
            }
        });
        Arc::clone(name)
    }
}

pub fn parse<J: Jet>(program: &str) -> Result<HashMap<Arc<str>, Arc<NamedCommitNode>>, ErrorSet> {
    types::Context::with_context(|ctx| parse_inner::<J>(ctx, program))
}

fn parse_inner<J: Jet>(
    inference_context: types::Context<'_>,
    program: &str,
) -> Result<HashMap<Arc<str>, Arc<NamedCommitNode>>, ErrorSet> {
    let lines = ast::parse_line_vector::<J>(program)?;
    let mut errors = ErrorSet::new();
    let unresolved = collect_lines(&inference_context, lines, &mut errors);
    let graph = resolve_graph(unresolved);
    let roots = build_commit_dags(&inference_context, &graph, &mut errors);
    check_linear_witnesses(&roots, &mut errors);
    errors.into_result(roots)
}

/// Phase 1: Index top-level bindings and type annotations, checking for illegal or repeated names.
fn collect_lines<'brand>(
    ctx: &types::Context<'brand>,
    lines: Vec<ast::Line>,
    errors: &mut ErrorSet,
) -> HashMap<Arc<str>, Unresolved<'brand>> {
    let mut unresolved = HashMap::<Arc<str>, Unresolved<'brand>>::new();

    for line in lines {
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
            entry.user_source_types.push(ty.reify(ctx));
        }
        if let Some(ty) = line.arrow.1 {
            entry.user_target_types.push(ty.reify(ctx));
        }
    }

    unresolved
}

fn inline_unresolved<'brand>(expr: &ast::Expression) -> Unresolved<'brand> {
    Unresolved {
        position: expr.position,
        expr: Some(expr.inner.clone()),
        ..Default::default()
    }
}

fn unresolved_children<'brand>(
    expr: &Option<ast::ExprInner>,
    unresolved: &mut HashMap<Arc<str>, Unresolved<'brand>>,
) -> [Option<Unresolved<'brand>>; 2] {
    match expr {
        None => [None, None],
        Some(ast::ExprInner::Reference(name)) => [unresolved.remove(name), None],
        Some(ast::ExprInner::AssertL(left, cmr)) => [
            Some(inline_unresolved(left)),
            cmr.as_expr().map(inline_unresolved),
        ],
        Some(ast::ExprInner::AssertR(cmr, right)) => [
            cmr.as_expr().map(inline_unresolved),
            Some(inline_unresolved(right)),
        ],
        Some(ast::ExprInner::Inline(inner)) => match inner.as_dag() {
            Dag::Nullary => [None, None],
            Dag::Unary(child) => [Some(inline_unresolved(child)), None],
            Dag::Binary(left, right) => [
                Some(inline_unresolved(left)),
                Some(inline_unresolved(right)),
            ],
        },
    }
}

fn finish_resolved<'brand>(
    item: Unresolved<'brand>,
    resolved: &HashMap<Arc<str>, ExprRef<'brand>>,
    referenced: &mut HashSet<Arc<str>>,
    inline_stack: &mut Vec<ExprRef<'brand>>,
) -> ExprRef<'brand> {
    let mut pop_inline = || inline_stack.pop().unwrap();
    let inner = match item.expr {
        None => ResolvedInner::NoExpr(Arc::clone(item.name.as_ref().unwrap())),
        Some(ast::ExprInner::Reference(ref_name)) => match resolved.get(&ref_name) {
            Some(target) => {
                referenced.insert(ref_name);
                ResolvedInner::Reference(Arc::clone(target))
            }
            None => ResolvedInner::Missing(ref_name),
        },
        Some(ast::ExprInner::AssertL(_, ast::AstCmr::Literal(cmr))) => {
            ResolvedInner::Inline(node::Inner::AssertL(pop_inline(), cmr))
        }
        Some(ast::ExprInner::AssertR(ast::AstCmr::Literal(cmr), _)) => {
            ResolvedInner::Inline(node::Inner::AssertR(cmr, pop_inline()))
        }
        Some(ast::ExprInner::AssertL(..)) => ResolvedInner::AssertL(pop_inline(), pop_inline()),
        Some(ast::ExprInner::AssertR(..)) => ResolvedInner::AssertR(pop_inline(), pop_inline()),
        Some(ast::ExprInner::Inline(inner)) => ResolvedInner::Inline(
            inner
                .as_ref()
                .map(|_| pop_inline())
                .map_disconnect(|_| pop_inline())
                .map_witness(WitnessOrHole::shallow_clone),
        ),
    };
    Arc::new(ResolvedExpression {
        inner,
        position: item.position,
        name: item.name,
        user_source_types: Arc::from(item.user_source_types),
        user_target_types: Arc::from(item.user_target_types),
    })
}

/// Phase 2: Iteratively resolve references and inline subexpressions across all components.
fn resolve_graph<'brand>(
    mut unresolved: HashMap<Arc<str>, Unresolved<'brand>>,
) -> ResolvedGraph<'brand> {
    let mut nodes = HashMap::with_capacity(unresolved.len());
    let mut referenced = HashSet::new();

    while let Some(root_name) = unresolved.keys().next().cloned() {
        let root = unresolved.remove(&root_name).unwrap();
        let mut stack = vec![ResolveStep::Visit(root)];
        let mut inline_stack = Vec::new();

        while let Some(step) = stack.pop() {
            match step {
                ResolveStep::Visit(item) => {
                    // Push children left-then-right so LIFO resolves right first and
                    // `Finish` pops left before right from `inline_stack`.
                    let children = unresolved_children(&item.expr, &mut unresolved);
                    stack.push(ResolveStep::Finish(item));
                    stack.extend(children.into_iter().flatten().map(ResolveStep::Visit));
                }
                ResolveStep::Finish(item) => {
                    let node = finish_resolved(item, &nodes, &mut referenced, &mut inline_stack);
                    if let Some(name) = node.name.clone() {
                        nodes.insert(name, node);
                    } else {
                        inline_stack.push(node);
                    }
                }
            }
        }
        assert!(inline_stack.is_empty());
    }

    ResolvedGraph { nodes, referenced }
}

fn lower_resolved_node<'brand>(
    ctx: &types::Context<'brand>,
    expr: &ResolvedExpression<'brand>,
    left: Option<Arc<NamedConstructNode<'brand>>>,
    right: Option<Arc<NamedConstructNode<'brand>>>,
    allocator: &mut InlineNameAllocator<'_, 'brand>,
    errors: &mut ErrorSet,
) -> Option<Arc<NamedConstructNode<'brand>>> {
    let inner = match &expr.inner {
        ResolvedInner::Missing(name) => {
            errors.add(expr.position, Error::NameMissing(Arc::clone(name)));
            return None;
        }
        ResolvedInner::NoExpr(name) => {
            errors.add(expr.position, Error::NameIncomplete(Arc::clone(name)));
            return None;
        }
        ResolvedInner::Reference(..) => {
            return match &expr.name {
                Some(name) => left.map(|node| Arc::new(node.renamed(Arc::clone(name)))),
                None => left,
            };
        }
        ResolvedInner::AssertL(..) => {
            let (l, r) = left.zip(right)?;
            node::Inner::AssertL(l, r.cmr())
        }
        ResolvedInner::AssertR(..) => {
            let (l, r) = left.zip(right)?;
            node::Inner::AssertR(l.cmr(), r)
        }
        ResolvedInner::Inline(inner) => inner
            .as_ref()
            .map_left_right(|_| left, |_| right.clone())
            .map_disconnect(|_| right)
            .map_witness(WitnessOrHole::shallow_clone)
            .transpose_disconnect()
            .and_then(node::Inner::transpose)?,
    };

    let node_name = allocator.name_for(expr.name.as_ref(), expr.position, &inner);
    NamedConstructNode::new(
        ctx,
        node_name,
        expr.position,
        Arc::clone(&expr.user_source_types),
        Arc::clone(&expr.user_target_types),
        inner,
    )
    .map(Arc::new)
    .map_err(|err| errors.add(expr.position, err))
    .ok()
}

fn build_construct_dag<'brand>(
    ctx: &types::Context<'brand>,
    root: &ResolvedExpression<'brand>,
    allocator: &mut InlineNameAllocator<'_, 'brand>,
    errors: &mut ErrorSet,
) -> Option<Arc<NamedConstructNode<'brand>>> {
    let mut converted: Vec<Option<Arc<NamedConstructNode<'brand>>>> = Vec::new();

    for data in root.post_order_iter::<InternalSharing>() {
        let left = data.left_index.and_then(|idx| converted[idx].clone());
        let right = data.right_index.and_then(|idx| converted[idx].clone());
        let node = lower_resolved_node(ctx, data.node, left, right, allocator, errors);
        converted.push(node);
    }

    converted.pop().flatten()
}

/// Phase 3: Lower each unreferenced root into a type-finalized [`NamedCommitNode`] DAG.
fn build_commit_dags<'brand>(
    ctx: &types::Context<'brand>,
    graph: &ResolvedGraph<'brand>,
    errors: &mut ErrorSet,
) -> HashMap<Arc<str>, Arc<NamedCommitNode>> {
    let mut roots = HashMap::new();
    let mut allocator = InlineNameAllocator::new(&graph.nodes);

    for name in graph.root_names() {
        let expr = &graph.nodes[name];
        let Some(root) = build_construct_dag(ctx, expr, &mut allocator, errors) else {
            continue;
        };
        match root.finalize_types_inner(name.as_ref() == "main") {
            Ok(commit_root) => {
                roots.insert(Arc::clone(name), commit_root);
            }
            Err(errs) => errors.merge(&errs),
        }
    }

    roots
}

/// Phase 4: Reject roots where any witness or disconnect node is reachable via multiple paths.
fn check_linear_witnesses(roots: &HashMap<Arc<str>, Arc<NamedCommitNode>>, errors: &mut ErrorSet) {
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
            if matches!(
                data.node.inner(),
                node::Inner::Disconnect(..) | node::Inner::Witness(_)
            ) {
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
