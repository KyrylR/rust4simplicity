// SPDX-License-Identifier: MIT OR Apache-2.0

//! Simplicity expressions form DAGs with three stages of construction.
//!
//! * [`ConstructNode`] tracks type inference while building the expression.
//! * [`CommitNode`] fixes the types and leaves witness and disconnect data open.
//! * [`RedeemNode`] supplies the data needed to execute and prune the expression.

mod commit;
mod construct;
mod convert;
mod disconnect;
mod display;
mod hiding;
mod inner;
mod prune;
mod redeem;

use std::sync::Arc;
use std::{fmt, hash, io};

use crate::dag::{DagLike, InternalSharing, MaxSharing, SharingTracker, drain_arc};
use crate::encode;
use crate::jet::Jet;
use crate::value::{ValueRef, ValueView, Word};
use crate::{Amr, BitWriter, Cmr, DecodeError, FailEntropy, HasCmr, Ihr, Imr, Value, types};

pub use self::commit::{Commit, CommitData, CommitNode};
pub use self::construct::{Construct, ConstructData, ConstructNode};
pub use self::convert::{Converter, Hide, SimpleFinalizer};
pub use self::disconnect::{Disconnectable, NoDisconnect};
pub use self::display::{Display, DisplayAsGraph, DisplayExpr, GraphFormat, SharingLevel};
pub use self::hiding::Hiding;
pub use self::inner::Inner;
pub use self::redeem::{Redeem, RedeemData, RedeemNode};

#[doc(hidden)]
#[deprecated(note = "subsumed by CoreConstructible")]
pub enum JetConstructible {}

/// Marker trait defining the cached, witness, disconnect, and sharing-ID types of a [`Node`].
pub trait Marker:
    Copy + Clone + PartialEq + Eq + PartialOrd + Ord + fmt::Debug + hash::Hash
{
    /// Precomputed data about the node (arrow, Merkle roots, bounds, etc.).
    type CachedData: Clone;
    /// Witness payload attached to witness combinators.
    type Witness: Clone;
    /// Disconnected expression payload attached to disconnect combinators.
    type Disconnect: Disconnectable<Node<Self>> + Clone;
    /// Unique identifier for sharing during DAG iteration.
    type SharingId: hash::Hash + Clone + Eq;

    /// Compute the sharing ID from CMR and cached data, or `None` if unshareable.
    fn compute_sharing_id(cmr: Cmr, cached_data: &Self::CachedData) -> Option<Self::SharingId>;
}

/// Placeholder for [`Marker::Witness`] before a witness is supplied.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct NoWitness;

impl From<NoWitness> for Option<Value> {
    fn from(_: NoWitness) -> Self {
        None
    }
}

pub trait Constructible<'brand, X, W>:
    DisconnectConstructible<'brand, X>
    + WitnessConstructible<'brand, W>
    + CoreConstructible<'brand>
    + Sized
{
    fn from_inner(
        ctx: &types::Context<'brand>,
        inner: Inner<&Self, &X, W>,
    ) -> Result<Self, types::Error> {
        match inner {
            Inner::Iden => Ok(Self::iden(ctx)),
            Inner::Unit => Ok(Self::unit(ctx)),
            Inner::InjL(c) => Ok(Self::injl(c)),
            Inner::InjR(c) => Ok(Self::injr(c)),
            Inner::Take(c) => Ok(Self::take(c)),
            Inner::Drop(c) => Ok(Self::drop_(c)),
            Inner::Comp(l, r) => Self::comp(l, r),
            Inner::Case(l, r) => Self::case(l, r),
            Inner::AssertL(l, r) => Self::assertl(l, r),
            Inner::AssertR(l, r) => Self::assertr(l, r),
            Inner::Pair(l, r) => Self::pair(l, r),
            Inner::Disconnect(l, r) => Self::disconnect(l, r),
            Inner::Fail(e) => Ok(Self::fail(ctx, e)),
            Inner::Word(word) => Ok(Self::const_word(ctx, word)),
            Inner::Jet(j) => Ok(Self::jet(ctx, j.as_ref())),
            Inner::Witness(w) => Ok(Self::witness(ctx, w)),
        }
    }
}

impl<'brand, X, W, T> Constructible<'brand, X, W> for T where
    T: DisconnectConstructible<'brand, X>
        + WitnessConstructible<'brand, W>
        + CoreConstructible<'brand>
        + Sized
{
}

pub trait CoreConstructible<'brand>: Sized {
    fn iden(inference_context: &types::Context<'brand>) -> Self;
    fn unit(inference_context: &types::Context<'brand>) -> Self;
    fn injl(child: &Self) -> Self;
    fn injr(child: &Self) -> Self;
    fn take(child: &Self) -> Self;
    fn drop_(child: &Self) -> Self;
    fn comp(left: &Self, right: &Self) -> Result<Self, types::Error>;
    fn case(left: &Self, right: &Self) -> Result<Self, types::Error>;
    fn assertl(left: &Self, right: Cmr) -> Result<Self, types::Error>;
    fn assertr(left: Cmr, right: &Self) -> Result<Self, types::Error>;
    fn pair(left: &Self, right: &Self) -> Result<Self, types::Error>;
    fn fail(inference_context: &types::Context<'brand>, entropy: FailEntropy) -> Self;
    fn const_word(inference_context: &types::Context<'brand>, word: Word) -> Self;
    fn jet(inference_context: &types::Context<'brand>, jet: &dyn Jet) -> Self;

    /// Return the context that tracks this expression's type constraints.
    #[inline]
    fn inference_context(&self) -> &types::Context<'brand> {
        &self.arrow().inference_context
    }

    fn arrow(&self) -> &types::Arrow<'brand>;

    /// Create an expression that produces `value`, minimized using word jets.
    fn scribe(ctx: &types::Context<'brand>, value: &Value) -> Self {
        enum Task<'v> {
            Process(ValueRef<'v>),
            Inject(bool),
            Pair,
        }

        let mut stack = vec![Task::Process(value.as_ref())];
        let mut out = Vec::new();

        while let Some(task) = stack.pop() {
            match task {
                Task::Process(v) => {
                    if let Some(word) = v.to_word() {
                        out.push(Self::const_word(ctx, word));
                        continue;
                    }

                    match v.view() {
                        ValueView::Unit => out.push(Self::unit(ctx)),
                        ValueView::Sum(tag, child) => {
                            stack.extend([Task::Inject(tag), Task::Process(child)]);
                        }
                        ValueView::Product(left, right) => {
                            stack.extend([Task::Pair, Task::Process(right), Task::Process(left)]);
                        }
                    }
                }
                Task::Inject(right) => {
                    let child = out.pop().unwrap();
                    let inject = if right { Self::injr } else { Self::injl };
                    out.push(inject(&child));
                }
                Task::Pair => {
                    let right = out.pop().unwrap();
                    let left = out.pop().unwrap();
                    out.push(Self::pair(&left, &right).expect("input type is unrestricted"));
                }
            }
        }

        debug_assert_eq!(out.len(), 1);
        out.pop().unwrap()
    }

    /// Constant bit `0` (_A → 2_).
    fn bit_false(ctx: &types::Context<'brand>) -> Self {
        Self::injl(&Self::unit(ctx))
    }

    /// Constant bit `1` (_A → 2_).
    fn bit_true(ctx: &types::Context<'brand>) -> Self {
        Self::injr(&Self::unit(ctx))
    }

    /// Evaluate `left` for bit `1` and `right` for bit `0` (_2 × A → B_).
    fn cond(left: &Self, right: &Self) -> Result<Self, types::Error> {
        Self::case(&Self::drop_(right), &Self::drop_(left))
    }

    /// Assert `child` returns `true`, failing with `hash` otherwise (_A → 1_).
    fn assert(child: &Self, hash: Cmr) -> Result<Self, types::Error> {
        let unit = Self::unit(child.inference_context());
        Self::comp(&Self::pair(child, &unit)?, &Self::assertr(hash, &unit)?)
    }

    /// Boolean _NOT_ of `child` (_A → 2_).
    #[allow(clippy::should_implement_trait)]
    fn not(child: &Self) -> Result<Self, types::Error> {
        let ctx = child.inference_context();
        Self::comp(
            &Self::pair(child, &Self::unit(ctx))?,
            &Self::case(&Self::bit_true(ctx), &Self::bit_false(ctx))?,
        )
    }

    /// Boolean _AND_ of `left` and `right` (_A → 2_).
    fn and(left: &Self, right: &Self) -> Result<Self, types::Error> {
        let ctx = left.inference_context();
        ctx.check_eq(right.inference_context())?;

        Self::comp(
            &Self::pair(left, &Self::iden(ctx))?,
            &Self::case(&Self::bit_false(ctx), &Self::drop_(right))?,
        )
    }

    /// Boolean _OR_ of `left` and `right` (_A → 2_).
    fn or(left: &Self, right: &Self) -> Result<Self, types::Error> {
        let ctx = left.inference_context();
        ctx.check_eq(right.inference_context())?;

        Self::comp(
            &Self::pair(left, &Self::iden(ctx))?,
            &Self::case(&Self::drop_(right), &Self::bit_true(ctx))?,
        )
    }
}

pub trait DisconnectConstructible<'brand, X>: Sized {
    fn disconnect(left: &Self, right: &X) -> Result<Self, types::Error>;
}

pub trait WitnessConstructible<'brand, W>: Sized {
    fn witness(inference_context: &types::Context<'brand>, witness: W) -> Self;
}

/// A node in a Simplicity expression DAG.
pub struct Node<N: Marker> {
    inner: Inner<Arc<Node<N>>, N::Disconnect, N::Witness>,
    cmr: Cmr,
    data: N::CachedData,
}

impl<N: Marker> Node<N> {
    /// Return the node's combinator.
    pub fn inner(&self) -> &Inner<Arc<Node<N>>, N::Disconnect, N::Witness> {
        &self.inner
    }

    /// Return the node's CMR.
    pub fn cmr(&self) -> Cmr {
        self.cmr
    }

    /// Return the node's sharing ID, if any.
    pub fn sharing_id(&self) -> Option<N::SharingId> {
        N::compute_sharing_id(self.cmr, &self.data)
    }

    /// Return the node's cached data.
    pub fn cached_data(&self) -> &N::CachedData {
        &self.data
    }

    /// Construct a node from its combinator and cached data, computing its CMR automatically.
    pub fn from_parts(
        inner: Inner<Arc<Self>, N::Disconnect, N::Witness>,
        data: N::CachedData,
    ) -> Self {
        let cmr = match &inner {
            Inner::Unit => Cmr::unit(),
            Inner::Iden => Cmr::iden(),
            Inner::InjL(c) => Cmr::injl(c.cmr()),
            Inner::InjR(c) => Cmr::injr(c.cmr()),
            Inner::Take(c) => Cmr::take(c.cmr()),
            Inner::Drop(c) => Cmr::drop(c.cmr()),
            Inner::Comp(l, r) => Cmr::comp(l.cmr(), r.cmr()),
            Inner::Case(l, r) => Cmr::case(l.cmr(), r.cmr()),
            Inner::AssertL(c, cmr) => Cmr::case(c.cmr(), *cmr),
            Inner::AssertR(cmr, c) => Cmr::case(*cmr, c.cmr()),
            Inner::Pair(l, r) => Cmr::pair(l.cmr(), r.cmr()),
            Inner::Disconnect(l, _) => Cmr::disconnect(l.cmr()),
            Inner::Witness(_) => Cmr::witness(),
            Inner::Fail(e) => Cmr::fail(*e),
            Inner::Jet(j) => Cmr::jet(j.as_ref()),
            Inner::Word(w) => Cmr::const_word(w),
        };

        Node { cmr, inner, data }
    }

    /// Convert the DAG in postorder with the requested sharing and `case` pruning rules.
    pub fn convert<S, M, C>(&self, converter: &mut C) -> Result<Arc<Node<M>>, C::Error>
    where
        S: for<'a> SharingTracker<&'a Self> + Default,
        M: Marker,
        C: Converter<N, M>,
    {
        let mut converted: Vec<Arc<Node<M>>> = Vec::new();

        for data in self.post_order_iter::<S>() {
            converter.visit_node(&data);
            let child = |index: Option<usize>| Arc::clone(&converted[index.expect("DAG child")]);

            let inner = data
                .node
                .inner
                .as_ref()
                .map_witness_result(|wit| converter.convert_witness(&data, wit))?
                .map_disconnect_result(|disc| {
                    let right = data.right_index.map(|i| &converted[i]);
                    converter.convert_disconnect(&data, right, disc)
                })?
                .map_left_right(|_| child(data.left_index), |_| child(data.right_index));

            let inner = match inner {
                Inner::Case(l, r) => match converter.prune_case(&data, &l, &r)? {
                    Hide::Neither => Inner::Case(l, r),
                    Hide::Left => Inner::AssertR(l.cmr(), r),
                    Hide::Right => Inner::AssertL(l, r.cmr()),
                },
                other => other,
            };

            converted.push(Arc::new(Node {
                data: converter.convert_data(&data, inner.as_ref())?,
                cmr: data.node.cmr,
                inner,
            }));
        }

        Ok(converted.pop().unwrap())
    }

    /// Display the program and, when available, its witness data.
    pub fn display(&self) -> Display<'_, N> {
        Display::from(self)
    }

    /// Display the Simplicity expression as a linear string (without sharing).
    pub fn display_expr(&self) -> DisplayExpr<'_, N> {
        DisplayExpr::from(self)
    }

    /// Display the Simplicity expression as a graph in the given format and sharing level.
    pub fn display_as_graph(
        &self,
        format: GraphFormat,
        sharing_level: SharingLevel,
    ) -> DisplayAsGraph<'_, N> {
        DisplayAsGraph::new(self, format, sharing_level)
    }

    /// Display the Simplicity expression as a Graphviz DOT graph.
    pub fn display_as_dot(&self) -> DisplayAsGraph<'_, N> {
        self.display_as_graph(GraphFormat::Dot, SharingLevel::None)
    }

    /// Display the Simplicity expression as a Mermaid diagram.
    pub fn display_as_mermaid(&self) -> DisplayAsGraph<'_, N> {
        self.display_as_graph(GraphFormat::Mermaid, SharingLevel::None)
    }

    /// Encode a Simplicity expression to bits without any witness data.
    pub fn encode_without_witness(&self, prog: &mut dyn io::Write) -> io::Result<usize> {
        self.encode_program(&mut BitWriter::new(prog))
    }

    /// Encode a Simplicity expression to a vector of bytes, without any witness data.
    pub fn to_vec_without_witness(&self) -> Vec<u8> {
        let mut program = Vec::new();
        self.encode_without_witness(&mut program)
            .expect("Vec::write is infallible");
        debug_assert!(!program.is_empty());
        program
    }

    fn encode_program(&self, writer: &mut BitWriter<&mut dyn io::Write>) -> io::Result<usize> {
        let bits = encode::encode_program(self, writer)?;
        writer.flush_all()?;
        Ok(bits)
    }
}

impl<N: Marker<Witness = Value>> Node<N> {
    /// Encode the program and witness data to bits, returning `(program_bits, witness_bits)`.
    pub fn encode_with_witness(
        &self,
        prog: &mut dyn io::Write,
        witness: &mut dyn io::Write,
    ) -> io::Result<(usize, usize)> {
        encode::encode_program_with_witness(
            self,
            &mut BitWriter::new(prog),
            &mut BitWriter::new(witness),
        )
    }

    /// Encode the program and witness data to byte vectors.
    pub fn to_vec_with_witness(&self) -> (Vec<u8>, Vec<u8>) {
        let (mut prog, mut wit) = (Vec::new(), Vec::new());
        self.encode_with_witness(&mut prog, &mut wit)
            .expect("Vec::write is infallible");
        (prog, wit)
    }
}

impl<N: Marker<SharingId = Ihr>> Node<N> {
    fn check_sharing(&self) -> Result<(), DecodeError> {
        let ids: Vec<_> = self
            .post_order_iter::<InternalSharing>()
            .filter_map(|item| item.node.sharing_id().map(Ihr::to_byte_array))
            .collect();
        crate::arena::check_sharing(&ids).map_err(DecodeError::Decode)
    }
}

impl<N: Marker> PartialEq for Node<N>
where
    N::CachedData: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.cmr == other.cmr && self.data == other.data
    }
}

impl<N: Marker> Eq for Node<N> where N::CachedData: Eq {}

impl<N: Marker> hash::Hash for Node<N>
where
    N::CachedData: hash::Hash,
{
    fn hash<H: hash::Hasher>(&self, h: &mut H) {
        self.cmr.hash(h);
        self.data.hash(h);
    }
}

impl<N: Marker> fmt::Debug for Node<N>
where
    for<'a> &'a Node<N>: DagLike,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.post_order_iter::<MaxSharing<N>>().into_display(
            f,
            |node, f| fmt::Display::fmt(&node.inner, f),
            |_, _| Ok(()),
        )
    }
}

#[cfg(feature = "base64")]
impl<N: Marker> fmt::Display for Node<N> {
    /// Display the program in base64.
    /// Use [`Node::display`] to include witness data.
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use crate::base64::{display::Base64Display, engine::general_purpose};

        Base64Display::new(&self.to_vec_without_witness(), &general_purpose::STANDARD).fmt(f)
    }
}

impl<N: Marker> HasCmr for Node<N> {
    fn cmr(&self) -> Cmr {
        self.cmr
    }
}

impl<N: Marker> HasCmr for Arc<Node<N>> {
    fn cmr(&self) -> Cmr {
        self.cmr
    }
}

impl<N: Marker> Drop for Node<N> {
    fn drop(&mut self) {
        drain_arc(self, |n| {
            std::mem::replace(&mut n.inner, Inner::Unit).into_dag()
        });
    }
}

macro_rules! fwd_arc {
    (ctx: $($f:ident => $v:ident),+) => {$(
        fn $f(ctx: &types::Context<'brand>) -> Self {
            new_arc(Inner::$v, N::CachedData::$f(ctx))
        }
    )+};
    (unary: $($f:ident => $v:ident),+) => {$(
        fn $f(c: &Self) -> Self {
            new_arc(Inner::$v(Arc::clone(c)), N::CachedData::$f(&c.data))
        }
    )+};
    (binary: $($f:ident => $v:ident),+) => {$(
        fn $f(l: &Self, r: &Self) -> Result<Self, types::Error> {
            Ok(new_arc(
                Inner::$v(Arc::clone(l), Arc::clone(r)),
                N::CachedData::$f(&l.data, &r.data)?,
            ))
        }
    )+};
}

impl<'brand, N> CoreConstructible<'brand> for Arc<Node<N>>
where
    N: Marker,
    N::CachedData: CoreConstructible<'brand>,
{
    fwd_arc!(ctx: iden => Iden, unit => Unit);
    fwd_arc!(unary: injl => InjL, injr => InjR, take => Take, drop_ => Drop);
    fwd_arc!(binary: comp => Comp, case => Case, pair => Pair);

    fn assertl(l: &Self, r: Cmr) -> Result<Self, types::Error> {
        Ok(new_arc(
            Inner::AssertL(Arc::clone(l), r),
            N::CachedData::assertl(&l.data, r)?,
        ))
    }

    fn assertr(l: Cmr, r: &Self) -> Result<Self, types::Error> {
        Ok(new_arc(
            Inner::AssertR(l, Arc::clone(r)),
            N::CachedData::assertr(l, &r.data)?,
        ))
    }

    fn fail(ctx: &types::Context<'brand>, entropy: FailEntropy) -> Self {
        new_arc(Inner::Fail(entropy), N::CachedData::fail(ctx, entropy))
    }

    fn const_word(ctx: &types::Context<'brand>, word: Word) -> Self {
        let data = N::CachedData::const_word(ctx, word.shallow_clone());
        new_arc(Inner::Word(word), data)
    }

    fn jet(ctx: &types::Context<'brand>, jet: &dyn Jet) -> Self {
        new_arc(Inner::Jet(jet.dyn_clone()), N::CachedData::jet(ctx, jet))
    }

    fn arrow(&self) -> &types::Arrow<'brand> {
        self.data.arrow()
    }
}

impl<'brand, N> DisconnectConstructible<'brand, N::Disconnect> for Arc<Node<N>>
where
    N: Marker,
    N::CachedData: DisconnectConstructible<'brand, N::Disconnect>,
{
    fn disconnect(left: &Self, right: &N::Disconnect) -> Result<Self, types::Error> {
        Ok(new_arc(
            Inner::Disconnect(Arc::clone(left), right.clone()),
            N::CachedData::disconnect(&left.data, right)?,
        ))
    }
}

impl<'brand, N> WitnessConstructible<'brand, N::Witness> for Arc<Node<N>>
where
    N: Marker,
    N::CachedData: WitnessConstructible<'brand, N::Witness>,
{
    fn witness(ctx: &types::Context<'brand>, value: N::Witness) -> Self {
        let data = N::CachedData::witness(ctx, value.clone());
        new_arc(Inner::Witness(value), data)
    }
}

type MerkleChild<'a> = (&'a types::FinalArrow, Imr, Amr);

fn new_arc<N: Marker>(
    inner: Inner<Arc<Node<N>>, N::Disconnect, N::Witness>,
    data: N::CachedData,
) -> Arc<Node<N>> {
    Arc::new(Node::from_parts(inner, data))
}

fn merkle_step(
    arrow: &types::FinalArrow,
    inner: Inner<MerkleChild<'_>, Option<MerkleChild<'_>>, Option<Value>>,
) -> Option<(Imr, Amr)> {
    Some(match inner {
        Inner::Iden => (Imr::iden(), Amr::iden(arrow)),
        Inner::Unit => (Imr::unit(), Amr::unit(arrow)),
        Inner::InjL((_, i, a)) => (Imr::injl(i), Amr::injl(arrow, a)),
        Inner::InjR((_, i, a)) => (Imr::injr(i), Amr::injr(arrow, a)),
        Inner::Take((_, i, a)) => (Imr::take(i), Amr::take(arrow, a)),
        Inner::Drop((_, i, a)) => (Imr::drop(i), Amr::drop(arrow, a)),
        Inner::Comp((la, li, l), (_, ri, r)) => (Imr::comp(li, ri), Amr::comp(arrow, la, l, r)),
        Inner::Case((_, li, l), (_, ri, r)) => (Imr::case(li, ri), Amr::case(arrow, l, r)),
        Inner::AssertL((_, li, l), r) => {
            (Imr::case(li, r.into()), Amr::assertl(arrow, l, r.into()))
        }
        Inner::AssertR(l, (_, ri, r)) => {
            (Imr::case(l.into(), ri), Amr::assertr(arrow, l.into(), r))
        }
        Inner::Pair((la, li, l), (ra, ri, r)) => {
            (Imr::pair(li, ri), Amr::pair(arrow, la, ra, l, r))
        }
        Inner::Disconnect((_, li, l), r) => {
            let (ra, ri, r) = r?;
            (Imr::disconnect(li, ri), Amr::disconnect(arrow, ra, l, r))
        }
        Inner::Witness(v) => {
            let v = v?;
            (Imr::witness(arrow, &v), Amr::witness(arrow, &v))
        }
        Inner::Fail(e) => (Imr::fail(e), Amr::fail(e)),
        Inner::Jet(j) => (Imr::jet(j.as_ref()), Amr::jet(j.as_ref())),
        Inner::Word(ref w) => (Imr::const_word(w), Amr::const_word(w)),
    })
}

pub(super) fn redeem_data(
    arrow: types::FinalArrow,
    inner: Inner<&Arc<RedeemNode>, &Arc<RedeemNode>, &Value>,
) -> Arc<RedeemData> {
    Arc::new(RedeemData::new(
        arrow,
        inner
            .map(|n| n.cached_data())
            .map_disconnect(|n| n.cached_data())
            .map_witness(Value::shallow_clone),
    ))
}

#[cfg(feature = "base64")]
pub(super) fn decode_base64(
    s: &str,
) -> Result<crate::BitIter<std::vec::IntoIter<u8>>, crate::ParseError> {
    use crate::base64::{Engine as _, engine::general_purpose};

    general_purpose::STANDARD
        .decode(s)
        .map(crate::BitIter::from)
        .map_err(crate::ParseError::Base64)
}

#[cfg(all(test, feature = "elements"))]
mod tests {
    use super::RedeemNode;
    use crate::jet::Elements;
    use crate::{BitIter, Cost};

    #[test]
    fn progs_cmr() {
        let [schnorr0, schnorr6] = [
            "c6d5f261140324b1862092689f0bf13aa4536a63908b06df33610c03e22779c06df20000000000000000000000000000000000000000000000000000000000000000e28d8c0400",
            "c6d5bfe3aefe54ce38be6c306e4db646837cb1fd5c3b45bd9db086481ef6a0574cb2bc5ab1b16779be3575bd8f0520a9f21bb5300b556ad8ee66604973a14a116eb8e28d8c0400",
        ]
        .map(|hex| hex::decode_to_vec(hex).unwrap());

        let vectors = [
            (
                schnorr0.as_slice(),
                "e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca821525f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0",
                "8a9e97676b24be7797d9ee0bf32dd76bcd78028e973025f785eae8dc91c8a0da",
                "ec97c8774cb6bfb381fdbbcc8d964380fb3a3b45779322624490d6231ae777a4",
                "ad7c38b16b9129646dc89b52cff144de94a80e383c4983b53de65e3575abcf38",
                51_635,
            ),
            (
                schnorr6.as_slice(),
                "fff97bd5755eeea420453a14355235d382f6472f8568a18b2f057a14602975563cc27944640ac607cd107ae10923d9ef7a73c643e166be5ebeafa34b1ac553e2",
                "83b6b5bcc9bdc956af326376f201aa7a2e65bb9eedca6a06659764525203cf68",
                "76440fea109aaf4cd2e62eeed46f168cf848b90e9f11cb54445b7d455e20a18e",
                "53acece2a5e61e36d6c57f924cff9c450a283bad853aab59ebdf384d26264fef",
                51_635,
            ),
            (
                include_bytes!("ctx8_4809.bin").as_slice(),
                "",
                "7f11746fb68fdaed3cadda80c7cd0245a341b927e98e60f8745dc441e11ce1a3",
                "3e7c69acf73edce8386c121ec3b4d11b14923861e97ae926cccd9f1f85a076d5",
                "8e8742ac27f42d29d87f522902bc0ae2bcfc12981641a2dd77091830b79bf12d",
                u32::MAX,
            ),
            (
                include_bytes!("ctx8_5015.bin").as_slice(),
                "",
                "7f11746fb68fdaed3cadda80c7cd0245a341b927e98e60f8745dc441e11ce1a3",
                "6ee37b0c66d306847f3c8290bbd9e65f30576a3a904cae07932c379092a8310d",
                "8e8742ac27f42d29d87f522902bc0ae2bcfc12981641a2dd77091830b79bf12d",
                274_149_781,
            ),
        ];

        for (program, witness, cmr, amr, ihr, cost) in vectors {
            let witness = hex::decode_to_vec(witness).unwrap();
            let node = RedeemNode::decode::<_, _, Elements>(
                BitIter::from(program),
                BitIter::from(witness),
            )
            .unwrap();

            assert_eq!(node.cmr().to_string(), cmr);
            assert_eq!(node.amr().to_string(), amr);
            assert_eq!(node.ihr().to_string(), ihr);
            assert_eq!(node.bounds().cost, Cost::from_milliweight(cost));
        }
    }
}
