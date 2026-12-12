// SPDX-License-Identifier: MIT OR Apache-2.0

//! Node Conversion
//!
//! Defines the [`Converter`] trait used by [`Node::convert`] to translate cached data,
//! witness/disconnect payloads, and optionally prune `case` branches into assertions.

use crate::Value;
use crate::dag::PostOrderIterItem;

use super::{
    Commit, CommitNode, Inner, Marker, NoDisconnect, NoWitness, Node, Redeem, RedeemData,
    RedeemNode,
};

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
///
/// For each node:
/// 1. [`Self::visit_node`] is called.
/// 2. Witness and disconnect payloads are converted via [`Self::convert_witness`] and
///    [`Self::convert_disconnect`].
/// 3. For `case` nodes, [`Self::prune_case`] decides whether to turn the node into
///    `assertl` or `assertr`.
/// 4. [`Self::convert_data`] computes the new cached data from the converted children.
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

pub(super) struct FnConverter<FW, FD, FC>(pub FW, pub FD, pub FC);

impl<N, M, E, FW, FD, FC> Converter<N, M> for FnConverter<FW, FD, FC>
where
    N: Marker,
    M: Marker,
    FW: FnMut(&PostOrderIterItem<&Node<N>>, &N::Witness) -> Result<M::Witness, E>,
    FD: FnMut(
        &PostOrderIterItem<&Node<N>>,
        Option<&Arc<Node<M>>>,
        &N::Disconnect,
    ) -> Result<M::Disconnect, E>,
    FC: FnMut(
        &PostOrderIterItem<&Node<N>>,
        Inner<&Arc<Node<M>>, &M::Disconnect, &M::Witness>,
    ) -> Result<M::CachedData, E>,
{
    type Error = E;
    fn convert_witness(
        &mut self,
        d: &PostOrderIterItem<&Node<N>>,
        w: &N::Witness,
    ) -> Result<M::Witness, E> {
        (self.0)(d, w)
    }
    fn convert_disconnect(
        &mut self,
        d: &PostOrderIterItem<&Node<N>>,
        m: Option<&Arc<Node<M>>>,
        x: &N::Disconnect,
    ) -> Result<M::Disconnect, E> {
        (self.1)(d, m, x)
    }
    fn convert_data(
        &mut self,
        d: &PostOrderIterItem<&Node<N>>,
        i: Inner<&Arc<Node<M>>, &M::Disconnect, &M::Witness>,
    ) -> Result<M::CachedData, E> {
        (self.2)(d, i)
    }
}

/// Basic finalizer converting a [`CommitNode`] to a [`RedeemNode`] by attaching witness
/// values from an iterator (filling missing witnesses with [`Value::zero`]).
///
/// Does not type-check witness values and errors on disconnect nodes.
/// **Not suitable for production use.**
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

    fn convert_witness(
        &mut self,
        data: &PostOrderIterItem<&CommitNode>,
        _: &NoWitness,
    ) -> Result<Value, Self::Error> {
        Ok(self
            .iter
            .next()
            .unwrap_or_else(|| Value::zero(&data.node.arrow().target)))
    }

    fn convert_disconnect(
        &mut self,
        _: &PostOrderIterItem<&CommitNode>,
        _: Option<&Arc<RedeemNode>>,
        _: &NoDisconnect,
    ) -> Result<Arc<RedeemNode>, Self::Error> {
        Err(crate::FinalizeError::DisconnectRedeemTime)
    }

    fn convert_data(
        &mut self,
        data: &PostOrderIterItem<&CommitNode>,
        inner: Inner<&Arc<RedeemNode>, &Arc<RedeemNode>, &Value>,
    ) -> Result<Arc<RedeemData>, Self::Error> {
        Ok(super::redeem_data(data.node.arrow().shallow_clone(), inner))
    }
}
