// SPDX-License-Identifier: MIT OR Apache-2.0

//! Human-readable Nodes

use crate::dag::{DagLike, InternalSharing, MaxSharing, PostOrderIterItem};
use crate::human_encoding::{Error, ErrorSet, Position, WitnessOrHole};
use crate::node::{
    self, Commit, CommitData, CommitNode, Construct, ConstructData, Constructible as _, Converter,
    CoreConstructible as _, Inner, NoDisconnect, NoWitness, Node,
};
use crate::types::{self, Arrow, FinalArrow};
use crate::{BitWriter, Cmr, ConstructNode, Ihr, Value, encode};

use std::collections::HashMap;
use std::io;
use std::marker::PhantomData;
use std::sync::Arc;

type Item<'a, M> = &'a PostOrderIterItem<&'a Node<M>>;
type NC = Named<Commit>;
type NCons<'b> = Named<Construct<'b>>;

macro_rules! impl_converter {
    (
        impl<$($lt:lifetime),*> $ty:ty: $src:ty => $dst:ty, err = $err:ty, $this:ident {
            $(visit($vd:ident) $vb:block)?
            wit($wd:pat, $ww:pat) => $wb:expr;
            disc($dd:pat, $dm:pat, $dx:pat) => $db:expr;
            data($cd:pat, $ci:pat) => $cb:expr;
        }
    ) => {
        impl<$($lt),*> Converter<$src, $dst> for $ty {
            type Error = $err;
            $(fn visit_node(&mut $this, $vd: Item<$src>) $vb)?
            fn convert_witness(
                &mut $this,
                $wd: Item<$src>,
                $ww: &<$src as node::Marker>::Witness,
            ) -> Result<<$dst as node::Marker>::Witness, $err> {
                $wb
            }
            fn convert_disconnect(
                &mut $this,
                $dd: Item<$src>,
                $dm: Option<&Arc<Node<$dst>>>,
                $dx: &<$src as node::Marker>::Disconnect,
            ) -> Result<<$dst as node::Marker>::Disconnect, $err> {
                $db
            }
            fn convert_data(
                &mut $this,
                $cd: Item<$src>,
                $ci: Inner<
                    &Arc<Node<$dst>>,
                    &<$dst as node::Marker>::Disconnect,
                    &<$dst as node::Marker>::Witness,
                >,
            ) -> Result<<$dst as node::Marker>::CachedData, $err> {
                $cb
            }
        }
    };
}

pub type NamedCommitNode = Node<NC>;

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

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NamedCommitData {
    internal: Arc<CommitData>,
    name: Arc<str>,
}

struct Forgetter;
impl_converter!(impl<> Forgetter: NC => Commit, err = (), self {
    wit(_, _) => Ok(NoWitness);
    disc(_, _, _) => Ok(NoDisconnect);
    data(d, _) => Ok(Arc::clone(&d.node.cached_data().internal));
});

struct Populator<'a, 'brand> {
    witness: &'a HashMap<Arc<str>, Value>,
    // None means that the root is currently on the dependency stack.
    holes: HashMap<Arc<str>, Option<Arc<ConstructNode<'brand>>>>,
    ctx: &'a types::Context<'brand>,
}

impl_converter!(impl<'brand> Populator<'_, 'brand>: NC => Construct<'brand>, err = Error, self {
    wit(d, _) => Ok(self.witness.get(d.node.name()).cloned());
    disc(_, _, hole) => match self.holes.get(hole) {
        Some(None) => Err(Error::ParseFailed(Some(format!(
            "cyclic disconnect hole ?{hole}"
        )))),
        populated => Ok(populated.cloned().flatten()),
    };
    data(_, inner) => {
        let inner = inner.map(|n| n.cached_data()).map_witness(Clone::clone);
        ConstructData::from_inner(self.ctx, inner).map_err(Error::from)
    };
});

impl NamedCommitNode {
    pub fn from_node(root: &CommitNode) -> Arc<Self> {
        root.convert::<MaxSharing<Commit>, _, _>(&mut Namer::new_rooted(root.cmr()))
            .unwrap()
    }

    /// Accessor for the node's name
    pub fn name(&self) -> &Arc<str> {
        &self.cached_data().name
    }

    /// Accessor for the node's IHR
    pub fn ihr(&self) -> Option<Ihr> {
        self.cached_data().internal.ihr()
    }

    /// Accessor for the node's type arrow
    pub fn arrow(&self) -> &FinalArrow {
        self.cached_data().internal.arrow()
    }

    /// Forget the names, yielding an ordinary [`CommitNode`].
    pub fn to_commit_node(&self) -> Arc<CommitNode> {
        self.convert::<InternalSharing, _, _>(&mut Forgetter)
            .unwrap()
    }

    /// Populate reachable holes in dependency order, rejecting cycles and type errors.
    pub fn try_to_construct_node<'brand>(
        &self,
        inference_context: &types::Context<'brand>,
        witness: &HashMap<Arc<str>, Value>,
        disconnect: &HashMap<Arc<str>, Arc<NamedCommitNode>>,
    ) -> Result<Arc<ConstructNode<'brand>>, Error> {
        let mut populator = Populator {
            witness,
            holes: HashMap::new(),
            ctx: inference_context,
        };
        let mut stack = vec![(self.name(), self, false)];
        while let Some((name, root, ready)) = stack.pop() {
            if ready {
                let node = root.convert::<InternalSharing, _, _>(&mut populator)?;
                populator.holes.insert(Arc::clone(name), Some(node));
                continue;
            }
            match populator.holes.get(name) {
                Some(Some(_)) => continue,
                Some(None) => {
                    return Err(Error::ParseFailed(Some(format!(
                        "cyclic disconnect hole ?{name}"
                    ))));
                }
                None => {}
            }
            populator.holes.insert(Arc::clone(name), None);
            stack.push((name, root, true));
            for item in root.post_order_iter::<InternalSharing>() {
                if let Inner::Disconnect(_, hole) = item.node.inner()
                    && let Some(child) = disconnect.get(hole)
                {
                    stack.push((hole, child.as_ref(), false));
                }
            }
        }
        populator
            .holes
            .remove(self.name())
            .flatten()
            .ok_or(Error::NoMain)
    }

    /// Populate reachable holes in dependency order.
    ///
    /// Prefer [`Self::try_to_construct_node`] when handling untrusted disconnect
    /// maps that may contain cycles or type mismatches.
    pub fn to_construct_node<'brand>(
        &self,
        inference_context: &types::Context<'brand>,
        witness: &HashMap<Arc<str>, Value>,
        disconnect: &HashMap<Arc<str>, Arc<NamedCommitNode>>,
    ) -> Arc<ConstructNode<'brand>> {
        self.try_to_construct_node(inference_context, witness, disconnect)
            .expect("types are already finalized")
    }

    /// Encode a Simplicity expression to bits without any witness data
    #[deprecated(since = "0.5.0", note = "use Self::encode_without_witness instead")]
    pub fn encode(&self, w: &mut BitWriter<&mut dyn io::Write>) -> io::Result<usize> {
        let program_bits = encode::encode_program(self, w)?;
        w.flush_all()?;
        Ok(program_bits)
    }

    /// Encode a Simplicity program to a vector of bytes, without any witness data.
    #[deprecated(since = "0.5.0", note = "use Self::to_vec_without_witness instead")]
    pub fn encode_to_vec(&self) -> Vec<u8> {
        self.to_vec_without_witness()
    }
}

pub type NamedConstructNode<'brand> = Node<NCons<'brand>>;

impl<'brand> node::Marker for NCons<'brand> {
    type CachedData = NamedConstructData<'brand>;
    type Witness = WitnessOrHole;
    type Disconnect = Arc<NamedConstructNode<'brand>>;
    type SharingId = <Construct<'brand> as node::Marker>::SharingId;

    fn compute_sharing_id(cmr: Cmr, cached_data: &Self::CachedData) -> Option<Self::SharingId> {
        Construct::compute_sharing_id(cmr, &cached_data.internal)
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

impl_converter!(impl<'brand> FinalizeTypes: NCons<'brand> => NC, err = ErrorSet, self {
    visit(data) {
        match data.node.inner() {
            Inner::Disconnect(..) => self.pending_hole_error = None,
            inner => {
                if let Some((pos, err)) = self.pending_hole_error.take() {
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
        }
    }
    wit(_, _) => Ok(NoWitness);
    disc(data, _, disc) => match disc.inner() {
        Inner::Witness(WitnessOrHole::TypedHole(hole_name)) => Ok(Arc::clone(hole_name)),
        _ => {
            self.errors
                .add(data.node.position(), Error::HoleFilledAtCommitTime);
            Ok(Arc::from(""))
        }
    };
    data(data, inner) => {
        let converted = inner
            .as_ref()
            .map(|n| &n.cached_data().internal)
            .map_disconnect(|_| &NoDisconnect)
            .copy_witness();
        let ctx = data.node.inference_context();
        if !self.for_main {
            self.unify_arrow(data.node, &data.node.arrow().source, &data.node.arrow().target);
        }
        let internal = match CommitData::new(data.node.arrow(), converted) {
            Ok(d) => Arc::new(d),
            Err(e) => {
                self.errors.add(data.node.position(), e);
                return Err(self.errors.clone());
            }
        };
        if self.for_main {
            let src = types::Type::complete(ctx, Arc::clone(&internal.arrow().source));
            let tgt = types::Type::complete(ctx, Arc::clone(&internal.arrow().target));
            self.unify_arrow(data.node, &src, &tgt);
        }
        Ok(NamedCommitData { name: Arc::clone(data.node.name()), internal })
    };
});

impl<'brand> NamedConstructNode<'brand> {
    /// Construct a named construct node from parts.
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

    /// Creates a copy of a node with a different name.
    pub fn renamed(&self, new_name: Arc<str>) -> Self {
        let mut data = self.cached_data().clone();
        data.name = new_name;
        Self::from_parts(self.inner().clone(), data)
    }

    /// Accessor for the node's name
    pub fn name(&self) -> &Arc<str> {
        &self.cached_data().name
    }

    /// Accessor for the node's position
    pub fn position(&self) -> Position {
        self.cached_data().position
    }

    /// Accessor for the node's arrow
    pub fn arrow(&self) -> &Arrow<'brand> {
        self.cached_data().internal.arrow()
    }

    /// Accessor for the node's type inference context.
    pub fn inference_context(&self) -> &types::Context<'brand> {
        self.cached_data().internal.inference_context()
    }

    /// Finalizes the types of the underlying [`crate::ConstructNode`].
    pub fn finalize_types_main(&self) -> Result<Arc<NamedCommitNode>, ErrorSet> {
        self.finalize_types_inner(true)
    }

    /// Finalizes the types of the underlying [`crate::ConstructNode`], without setting
    /// the root node's arrow to 1->1.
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

#[derive(Clone, Debug, Default)]
pub struct Namer {
    const_idx: usize,
    wit_idx: usize,
    other_idx: usize,
    root_cmr: Option<Cmr>,
}

impl Namer {
    /// Construct a new `Namer`. Will assign the name `main` to the node with
    /// the given CMR.
    pub fn new_rooted(root_cmr: Cmr) -> Self {
        Namer {
            root_cmr: Some(root_cmr),
            ..Self::default()
        }
    }

    /// Construct a new `Namer`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Generate a fresh name for the given node.
    pub fn assign_name<C, X>(&mut self, inner: Inner<C, X, &WitnessOrHole>) -> String {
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
            Inner::Witness(WitnessOrHole::Witness) => "wit",
            Inner::Witness(WitnessOrHole::TypedHole(name)) => return name.to_string(),
            Inner::Fail(..) => "FAIL",
            Inner::Jet(..) => "jt",
            Inner::Word(..) => "const",
        };
        let index = match inner {
            Inner::Word(..) => &mut self.const_idx,
            Inner::Witness(..) => &mut self.wit_idx,
            _ => &mut self.other_idx,
        };
        *index += 1;
        format!("{prefix}{index}")
    }
}

impl_converter!(impl<> Namer: Commit => NC, err = (), self {
    wit(_, _) => Ok(NoWitness);
    disc(_, _, _) => {
        let hole_idx = self.other_idx;
        self.other_idx += 1;
        Ok(Arc::from(format!("hole{hole_idx}")))
    };
    data(data, inner) => {
        let name = if Some(data.node.cmr()) == self.root_cmr {
            Arc::from("main")
        } else {
            Arc::from(self.assign_name(inner.map_witness(WitnessOrHole::from).as_ref()))
        };
        Ok(NamedCommitData { internal: Arc::clone(data.node.cached_data()), name })
    };
});
