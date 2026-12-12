// SPDX-License-Identifier: MIT OR Apache-2.0

//! Node Conversion

use crate::Value;
use crate::dag::PostOrderIterItem;

use super::{Commit, Inner, Marker, NoDisconnect, NoWitness, Node, Redeem, RedeemData, RedeemNode};

use std::sync::Arc;

/// Decision about which child branch (if any) of a `case` combinator to hide
/// during a [`Node::convert`] conversion.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum Hide {
    Neither,
    Left,
    Right,
}

/// Primary trait controlling how [`Node::convert`] transforms a DAG in post order.
pub trait Converter<N: Marker, M: Marker> {
    /// The error type returned by methods on this trait.
    type Error;

    /// Called on every node before conversion. Default does nothing.
    fn visit_node(&mut self, _data: &PostOrderIterItem<&Node<N>>) {}

    /// Convert witness data for a witness node.
    fn convert_witness(
        &mut self,
        data: &PostOrderIterItem<&Node<N>>,
        witness: &N::Witness,
    ) -> Result<M::Witness, Self::Error>;

    /// Convert disconnect data for a disconnect node.
    fn convert_disconnect(
        &mut self,
        data: &PostOrderIterItem<&Node<N>>,
        maybe_converted: Option<&Arc<Node<M>>>,
        disconnect: &N::Disconnect,
    ) -> Result<M::Disconnect, Self::Error>;

    /// Decide which child (if any) of a `case` node to prune. Default hides neither.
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
type ConvInner<'a, M> =
    Inner<&'a Arc<Node<M>>, &'a <M as Marker>::Disconnect, &'a <M as Marker>::Witness>;

pub(super) struct FnConverter<FW, FD, FC>(pub FW, pub FD, pub FC);

impl<N: Marker, M: Marker, E, FW, FD, FC> Converter<N, M> for FnConverter<FW, FD, FC>
where
    FW: FnMut(Item<N>, &N::Witness) -> Result<M::Witness, E>,
    FD: FnMut(Item<N>, Option<&Arc<Node<M>>>, &N::Disconnect) -> Result<M::Disconnect, E>,
    FC: FnMut(Item<N>, ConvInner<M>) -> Result<M::CachedData, E>,
{
    type Error = E;
    fn convert_witness(&mut self, d: Item<N>, w: &N::Witness) -> Result<M::Witness, E> {
        (self.0)(d, w)
    }
    fn convert_disconnect(
        &mut self,
        d: Item<N>,
        m: Option<&Arc<Node<M>>>,
        x: &N::Disconnect,
    ) -> Result<M::Disconnect, E> {
        (self.1)(d, m, x)
    }
    fn convert_data(&mut self, d: Item<N>, i: ConvInner<M>) -> Result<M::CachedData, E> {
        (self.2)(d, i)
    }
}

/// Basic finalizer converting a [`super::CommitNode`] to a [`RedeemNode`] by attaching witness
/// values from an iterator (filling missing witnesses with [`Value::zero`]).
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
