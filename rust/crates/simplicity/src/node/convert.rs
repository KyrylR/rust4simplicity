// SPDX-License-Identifier: MIT OR Apache-2.0

//! Convert expression DAGs in postorder.

use crate::Value;
use crate::dag::{PostOrderIterItem, SharingTracker};

use super::{Commit, Inner, Marker, NoDisconnect, NoWitness, Node, Redeem, RedeemData, RedeemNode};

use std::sync::Arc;

/// The branch of a `case` to hide during [`Node::convert`].
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum Hide {
    Neither,
    Left,
    Right,
}

/// Control how [`Node::convert`] transforms each node after converting its children.
pub trait Converter<N: Marker, M: Marker> {
    /// The error type returned by methods on this trait.
    type Error;

    /// Inspect each node before converting it.
    fn visit_node(&mut self, _data: &PostOrderIterItem<&Node<N>>) {}

    /// Convert witness data for a witness node.
    fn convert_witness(
        &mut self,
        data: &PostOrderIterItem<&Node<N>>,
        witness: &N::Witness,
    ) -> Result<M::Witness, Self::Error>;

    /// Convert the disconnect payload and its right child, if present.
    fn convert_disconnect(
        &mut self,
        data: &PostOrderIterItem<&Node<N>>,
        maybe_converted: Option<&Arc<Node<M>>>,
        disconnect: &N::Disconnect,
    ) -> Result<M::Disconnect, Self::Error>;

    /// Choose a branch to prune, keeping both by default.
    fn prune_case(
        &mut self,
        _data: &PostOrderIterItem<&Node<N>>,
        _left: &Arc<Node<M>>,
        _right: &Arc<Node<M>>,
    ) -> Result<Hide, Self::Error> {
        Ok(Hide::Neither)
    }

    /// Compute cached data for the converted node.
    fn convert_data(
        &mut self,
        data: &PostOrderIterItem<&Node<N>>,
        inner: Inner<&Arc<Node<M>>, &M::Disconnect, &M::Witness>,
    ) -> Result<M::CachedData, Self::Error>;
}

type Item<'a, N> = &'a PostOrderIterItem<&'a Node<N>>;
pub(super) type ConvInner<'a, M> =
    Inner<&'a Arc<Node<M>>, &'a <M as Marker>::Disconnect, &'a <M as Marker>::Witness>;

impl<N: Marker> Node<N> {
    pub(crate) fn convert_with<S, M, E>(
        &self,
        witness: impl FnMut(Item<N>, &N::Witness) -> Result<M::Witness, E>,
        disconnect: impl FnMut(
            Item<N>,
            Option<&Arc<Node<M>>>,
            &N::Disconnect,
        ) -> Result<M::Disconnect, E>,
        data: impl FnMut(Item<N>, ConvInner<M>) -> Result<M::CachedData, E>,
    ) -> Result<Arc<Node<M>>, E>
    where
        S: for<'a> SharingTracker<&'a Self> + Default,
        M: Marker,
    {
        self.convert::<S, M, _>(&mut FnConverter {
            witness,
            disconnect,
            data,
        })
    }
}

struct FnConverter<FW, FD, FC> {
    witness: FW,
    disconnect: FD,
    data: FC,
}

impl<N: Marker, M: Marker, E, FW, FD, FC> Converter<N, M> for FnConverter<FW, FD, FC>
where
    FW: FnMut(Item<N>, &N::Witness) -> Result<M::Witness, E>,
    FD: FnMut(Item<N>, Option<&Arc<Node<M>>>, &N::Disconnect) -> Result<M::Disconnect, E>,
    FC: FnMut(Item<N>, ConvInner<M>) -> Result<M::CachedData, E>,
{
    type Error = E;

    fn convert_witness(&mut self, item: Item<N>, witness: &N::Witness) -> Result<M::Witness, E> {
        (self.witness)(item, witness)
    }

    fn convert_disconnect(
        &mut self,
        item: Item<N>,
        right: Option<&Arc<Node<M>>>,
        disconnect: &N::Disconnect,
    ) -> Result<M::Disconnect, E> {
        (self.disconnect)(item, right, disconnect)
    }

    fn convert_data(&mut self, item: Item<N>, inner: ConvInner<M>) -> Result<M::CachedData, E> {
        (self.data)(item, inner)
    }
}

/// Convert a [`super::CommitNode`] to a [`RedeemNode`] using witnesses from an iterator.
/// Missing witnesses default to [`Value::zero`], and an unfilled disconnect is an error.
pub struct SimpleFinalizer<W: Iterator<Item = Value>> {
    iter: W,
}

impl<W: Iterator<Item = Value>> SimpleFinalizer<W> {
    pub fn new(iter: W) -> Self {
        Self { iter }
    }
}

impl<W: Iterator<Item = Value>> Converter<Commit, Redeem> for SimpleFinalizer<W> {
    type Error = crate::FinalizeError;

    fn convert_witness(&mut self, data: Item<Commit>, _: &NoWitness) -> Result<Value, Self::Error> {
        Ok(self
            .iter
            .next()
            .unwrap_or_else(|| Value::zero(&data.node.arrow().target)))
    }

    fn convert_disconnect(
        &mut self,
        _: Item<Commit>,
        _: Option<&Arc<RedeemNode>>,
        _: &NoDisconnect,
    ) -> Result<Arc<RedeemNode>, Self::Error> {
        Err(crate::FinalizeError::DisconnectRedeemTime)
    }

    fn convert_data(
        &mut self,
        data: Item<Commit>,
        inner: ConvInner<Redeem>,
    ) -> Result<Arc<RedeemData>, Self::Error> {
        Ok(super::redeem_data(data.node.arrow().shallow_clone(), inner))
    }
}
