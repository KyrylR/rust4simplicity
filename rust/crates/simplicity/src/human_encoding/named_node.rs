// SPDX-License-Identifier: MIT OR Apache-2.0

//! Named nodes, type annotations and disconnect holes.

use std::cell::Cell;
use std::collections::HashMap;
use std::io;
use std::marker::PhantomData;
use std::sync::Arc;

use crate::dag::{DagLike, InternalSharing, MaxSharing, PostOrderIterItem};
use crate::human_encoding::{Error, ErrorSet, Position, WitnessOrHole};
use crate::node::{
    self, Commit, CommitData, CommitNode, Construct, ConstructData, Constructible as _, Converter,
    CoreConstructible as _, Inner, NoDisconnect, NoWitness, Node,
};
use crate::types::{self, Arrow, FinalArrow};
use crate::{BitWriter, Cmr, ConstructNode, Ihr, Value, encode};

/// A committed node with a name for use in human-readable programs.
pub type NamedCommitNode = Node<NC>;
pub(super) type NamedConstructNode<'brand> = Node<NCons<'brand>>;

type Item<'a, M> = &'a PostOrderIterItem<&'a Node<M>>;
type NC = Named<Commit>;
type NCons<'b> = Named<Construct<'b>>;

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct Named<N> {
    never: std::convert::Infallible,
    phantom: PhantomData<N>,
}

impl node::Marker for NC {
    type CachedData = NamedCommitData;
    type Witness = <Commit as node::Marker>::Witness;
    type Disconnect = Arc<str>;
    type SharingId = <Commit as node::Marker>::SharingId;

    fn compute_sharing_id(cmr: Cmr, cached_data: &Self::CachedData) -> Option<Self::SharingId> {
        Commit::compute_sharing_id(cmr, &cached_data.internal)
    }
}

impl<'brand> node::Marker for NCons<'brand> {
    type CachedData = NamedConstructData<'brand>;
    type Witness = WitnessOrHole;
    type Disconnect = Arc<NamedConstructNode<'brand>>;
    type SharingId = <Construct<'brand> as node::Marker>::SharingId;

    fn compute_sharing_id(cmr: Cmr, cached_data: &Self::CachedData) -> Option<Self::SharingId> {
        Construct::compute_sharing_id(cmr, &cached_data.internal)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NamedCommitData {
    internal: Arc<CommitData>,
    name: Arc<str>,
}

impl NamedCommitNode {
    /// Name the root `main` and assign names to its shared subexpressions.
    pub fn from_node(root: &CommitNode) -> Arc<Self> {
        let namer = Namer::default();

        root.convert_with::<MaxSharing<Commit>, NC, ()>(
            |_, _| Ok(NoWitness),
            |_, _, _| {
                let idx = namer.other_idx.replace(namer.other_idx.get() + 1);
                Ok(Arc::from(format!("hole{idx}")))
            },
            |data, inner| {
                let name = if data.node.cmr() == root.cmr() {
                    Arc::from("main")
                } else {
                    namer.assign_name(&inner)
                };
                Ok(NamedCommitData {
                    internal: Arc::clone(data.node.cached_data()),
                    name,
                })
            },
        )
        .unwrap()
    }

    /// Return the expression name.
    pub fn name(&self) -> &Arc<str> {
        &self.cached_data().name
    }

    /// Return the identity hash root if the node is fully determined.
    pub fn ihr(&self) -> Option<Ihr> {
        self.cached_data().internal.ihr()
    }

    /// Return the finalized source and target types.
    pub fn arrow(&self) -> &FinalArrow {
        self.cached_data().internal.arrow()
    }

    /// Forget the names, yielding an ordinary [`CommitNode`].
    pub fn to_commit_node(&self) -> Arc<CommitNode> {
        self.convert_with::<InternalSharing, Commit, ()>(
            |_, _| Ok(NoWitness),
            |_, _, _| Ok(NoDisconnect),
            |d, _| Ok(Arc::clone(&d.node.cached_data().internal)),
        )
        .unwrap()
    }

    /// Populate reachable holes in dependency order, rejecting cycles and type errors.
    pub fn try_to_construct_node<'brand>(
        &self,
        ctx: &types::Context<'brand>,
        witness: &HashMap<Arc<str>, Value>,
        disconnect: &HashMap<Arc<str>, Arc<NamedCommitNode>>,
    ) -> Result<Arc<ConstructNode<'brand>>, Error> {
        enum Step {
            Visit,
            Build,
        }

        // An entry stays empty while its dependencies are on the stack.
        let mut holes: HashMap<&str, Option<Arc<ConstructNode<'brand>>>> = HashMap::new();
        let cycle =
            |name: &str| Error::ParseFailed(Some(format!("cyclic disconnect hole ?{name}")));
        let root_name = self.name().as_ref();
        let mut stack = vec![(Step::Visit, root_name, self)];

        while let Some((step, name, root)) = stack.pop() {
            match step {
                Step::Visit => {
                    match holes.get(name) {
                        Some(Some(_)) => continue,
                        Some(None) => return Err(cycle(name)),
                        None => {}
                    }

                    holes.insert(name, None);
                    stack.push((Step::Build, name, root));

                    for item in root.post_order_iter::<InternalSharing>() {
                        if let Inner::Disconnect(_, hole) = item.node.inner()
                            && let Some(child) = disconnect.get(hole)
                        {
                            stack.push((Step::Visit, hole, child));
                        }
                    }
                }
                Step::Build => {
                    let node = root.convert_with::<InternalSharing, Construct<'brand>, Error>(
                        |data, _| Ok(witness.get(data.node.name()).cloned()),
                        |_, _, hole| match holes.get(hole.as_ref()) {
                            Some(Some(node)) => Ok(Some(Arc::clone(node))),
                            Some(None) => Err(cycle(hole)),
                            None => Ok(None),
                        },
                        |_, inner| {
                            ConstructData::from_inner(
                                ctx,
                                inner.map(|n| n.cached_data()).map_witness(Clone::clone),
                            )
                            .map_err(Error::from)
                        },
                    )?;
                    holes.insert(name, Some(node));
                }
            }
        }

        holes.remove(root_name).flatten().ok_or(Error::NoMain)
    }

    /// Populate reachable holes in dependency order.
    pub fn to_construct_node<'brand>(
        &self,
        inference_context: &types::Context<'brand>,
        witness: &HashMap<Arc<str>, Value>,
        disconnect: &HashMap<Arc<str>, Arc<NamedCommitNode>>,
    ) -> Arc<ConstructNode<'brand>> {
        self.try_to_construct_node(inference_context, witness, disconnect)
            .expect("types are already finalized")
    }

    /// Encode the expression without witness data.
    #[deprecated(since = "0.5.0", note = "use Self::encode_without_witness instead")]
    pub fn encode(&self, w: &mut BitWriter<&mut dyn io::Write>) -> io::Result<usize> {
        let bits = encode::encode_program(self, w)?;
        w.flush_all()?;
        Ok(bits)
    }

    /// Encode a Simplicity program to a vector of bytes, without any witness data.
    #[deprecated(since = "0.5.0", note = "use Self::to_vec_without_witness instead")]
    pub fn encode_to_vec(&self) -> Vec<u8> {
        self.to_vec_without_witness()
    }
}

#[derive(Clone, Debug)]
pub struct NamedConstructData<'brand> {
    internal: ConstructData<'brand>,
    name: Arc<str>,
    position: Position,
    user_source_types: Arc<[types::Type<'brand>]>,
    user_target_types: Arc<[types::Type<'brand>]>,
}

impl<'brand> NamedConstructNode<'brand> {
    /// Infer a named expression while retaining its source annotations.
    pub fn new(
        inference_context: &types::Context<'brand>,
        name: Arc<str>,
        position: Position,
        user_source_types: Arc<[types::Type<'brand>]>,
        user_target_types: Arc<[types::Type<'brand>]>,
        inner: Inner<Arc<Self>, Arc<Self>, WitnessOrHole>,
    ) -> Result<Self, types::Error> {
        let internal = ConstructData::from_inner(
            inference_context,
            inner
                .as_ref()
                .map(|data| &data.cached_data().internal)
                .map_disconnect(|_| &None)
                .map_witness(|_| None),
        )?;

        Ok(Node::from_parts(
            inner,
            NamedConstructData {
                internal,
                name,
                position,
                user_source_types,
                user_target_types,
            },
        ))
    }

    /// Copy the expression under another name.
    pub fn renamed(&self, new_name: Arc<str>) -> Self {
        let mut data = self.cached_data().clone();
        data.name = new_name;
        Self::from_parts(self.inner().clone(), data)
    }

    /// Return the expression name.
    pub fn name(&self) -> &Arc<str> {
        &self.cached_data().name
    }

    /// Return the expression's source position.
    pub fn position(&self) -> Position {
        self.cached_data().position
    }

    /// Return the inferred source and target types.
    pub fn arrow(&self) -> &Arrow<'brand> {
        self.cached_data().internal.arrow()
    }

    /// Return the context shared by this node's types.
    pub fn inference_context(&self) -> &types::Context<'brand> {
        self.cached_data().internal.inference_context()
    }

    /// Finalize `main`, defaulting unannotated source and target types to unit.
    pub fn finalize_types_main(&self) -> Result<Arc<NamedCommitNode>, ErrorSet> {
        self.finalize_types_inner(true)
    }

    /// Finalize a non-program root without imposing unit types.
    pub fn finalize_types_non_main(&self) -> Result<Arc<NamedCommitNode>, ErrorSet> {
        self.finalize_types_inner(false)
    }

    pub fn finalize_types_inner(&self, for_main: bool) -> Result<Arc<NamedCommitNode>, ErrorSet> {
        let mut finalizer = FinalizeTypes {
            for_main,
            errors: ErrorSet::default(),
            pending_hole_error: None,
        };

        if for_main {
            let (ctx, cached) = (self.inference_context(), self.cached_data());
            let unit = types::Type::unit(ctx);
            for (tys, arrow_ty, msg) in [
                (
                    &cached.user_source_types,
                    &self.arrow().source,
                    "setting root source to unit",
                ),
                (
                    &cached.user_target_types,
                    &self.arrow().target,
                    "setting root target to unit",
                ),
            ] {
                if tys.is_empty()
                    && let Err(e) = ctx.unify(arrow_ty, &unit, msg)
                {
                    finalizer.errors.add(self.position(), e);
                }
            }
        }

        let root = self.convert::<InternalSharing, _, _>(&mut finalizer)?;
        finalizer.errors.into_result(root)
    }
}

struct FinalizeTypes {
    for_main: bool,
    errors: ErrorSet,
    pending_hole_error: Option<(Position, Error)>,
}

impl FinalizeTypes {
    fn unify_arrow<'b>(
        &mut self,
        node: &NamedConstructNode<'b>,
        src: &types::Type<'b>,
        tgt: &types::Type<'b>,
    ) {
        let (ctx, cached) = (node.inference_context(), node.cached_data());

        for (lhs, tys, msg) in [
            (
                src,
                &cached.user_source_types,
                "binding source type annotation",
            ),
            (
                tgt,
                &cached.user_target_types,
                "binding target type annotation",
            ),
        ] {
            for ty in tys.as_ref() {
                if let Err(e) = ctx.unify(lhs, ty, msg) {
                    self.errors.add(node.position(), e);
                }
            }
        }
    }
}

impl<'brand> Converter<NCons<'brand>, NC> for FinalizeTypes {
    type Error = ErrorSet;

    fn visit_node(&mut self, data: Item<NCons<'brand>>) {
        // In postorder a valid hole is immediately followed by its disconnect.
        let inner = data.node.inner();
        if let Some((pos, err)) = self.pending_hole_error.take()
            && !matches!(inner, Inner::Disconnect(..))
        {
            self.errors.add(pos, err);
        }

        if let Inner::Witness(WitnessOrHole::TypedHole(name)) = inner {
            let src = data.node.arrow().source.to_incomplete();
            self.pending_hole_error = Some((
                data.node.position(),
                Error::HoleAtCommitTime {
                    name: Arc::clone(name),
                    arrow_source: Arc::clone(&src),
                    arrow_target: src,
                },
            ));
        }
    }

    fn convert_witness(
        &mut self,
        _: Item<NCons<'brand>>,
        _: &WitnessOrHole,
    ) -> Result<NoWitness, ErrorSet> {
        Ok(NoWitness)
    }

    fn convert_disconnect(
        &mut self,
        data: Item<NCons<'brand>>,
        _: Option<&Arc<NamedCommitNode>>,
        disc: &Arc<NamedConstructNode<'brand>>,
    ) -> Result<Arc<str>, ErrorSet> {
        match disc.inner() {
            Inner::Witness(WitnessOrHole::TypedHole(hole_name)) => Ok(Arc::clone(hole_name)),
            _ => {
                self.errors
                    .add(data.node.position(), Error::HoleFilledAtCommitTime);
                Ok(Arc::from(""))
            }
        }
    }

    fn convert_data(
        &mut self,
        data: Item<NCons<'brand>>,
        inner: Inner<&Arc<NamedCommitNode>, &Arc<str>, &NoWitness>,
    ) -> Result<NamedCommitData, ErrorSet> {
        let converted = inner
            .as_ref()
            .map(|n| &n.cached_data().internal)
            .map_disconnect(|_| &NoDisconnect)
            .copy_witness();
        let node = data.node;
        let arrow = node.arrow();

        // Only `main` checks its annotations against the finalized arrow.
        if !self.for_main {
            self.unify_arrow(node, &arrow.source, &arrow.target);
        }

        let internal = CommitData::new(arrow, converted).map_err(|err| {
            self.errors.add(node.position(), err);
            std::mem::take(&mut self.errors)
        })?;

        if self.for_main {
            let ctx = node.inference_context();
            let src = types::Type::complete(ctx, Arc::clone(&internal.arrow().source));
            let tgt = types::Type::complete(ctx, Arc::clone(&internal.arrow().target));
            self.unify_arrow(node, &src, &tgt);
        }

        Ok(NamedCommitData {
            name: Arc::clone(node.name()),
            internal: Arc::new(internal),
        })
    }
}

#[derive(Default)]
pub(super) struct Namer {
    const_idx: Cell<usize>,
    wit_idx: Cell<usize>,
    other_idx: Cell<usize>,
}

impl Namer {
    pub fn assign_name<C, X, W>(&self, inner: &Inner<C, X, W>) -> Arc<str> {
        let prefix = match inner {
            Inner::Iden => "id",
            Inner::Unit => "ut",
            Inner::InjL(..) => "jl",
            Inner::InjR(..) => "jr",
            Inner::Drop(..) => "dp",
            Inner::Take(..) => "tk",
            Inner::Comp(..) => "cp",
            Inner::Case(..) => "cs",
            Inner::AssertL(..) => "asstl",
            Inner::AssertR(..) => "asstr",
            Inner::Pair(..) => "pr",
            Inner::Disconnect(..) => "disc",
            Inner::Witness(_) => "wit",
            Inner::Fail(..) => "FAIL",
            Inner::Jet(..) => "jt",
            Inner::Word(..) => "const",
        };

        let cell = match inner {
            Inner::Word(..) => &self.const_idx,
            Inner::Witness(..) => &self.wit_idx,
            _ => &self.other_idx,
        };

        let index = cell.get() + 1;
        cell.set(index);
        format!("{prefix}{index}").into()
    }
}
