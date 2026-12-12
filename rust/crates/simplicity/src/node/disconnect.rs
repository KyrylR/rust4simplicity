// SPDX-License-Identifier: MIT OR Apache-2.0

//! Disconnect Nodes
//!
//! Defines the [`Disconnectable`] trait applied to the right child of `disconnect`
//! combinators, representing disconnected expressions that contribute to IHR but not CMR.

use crate::dag::Dag;
use std::sync::Arc;

/// Null data type used as dummy for [`crate::node::Marker::Disconnect`].
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct NoDisconnect;

/// Trait representing a "disconnected expression".
pub trait Disconnectable<L> {
    /// Given a left child and `self` as the disconnected right child, produce a [`Dag`] node
    /// ([`Dag::Binary`] if present, [`Dag::Unary`] if absent).
    fn disconnect_dag_arc(self, other: Arc<L>) -> Dag<Arc<L>>;

    /// Same as [`Disconnectable::disconnect_dag_arc`] but takes `self` by reference.
    fn disconnect_dag_ref<'s>(&'s self, other: &'s L) -> Dag<&'s L>;
}

macro_rules! impl_unary_disconnect {
    ($($ty:ty),+) => {$(
        impl<L> Disconnectable<L> for $ty {
            fn disconnect_dag_arc(self, other: Arc<L>) -> Dag<Arc<L>> {
                Dag::Unary(other)
            }
            fn disconnect_dag_ref<'s>(&'s self, other: &'s L) -> Dag<&'s L> {
                Dag::Unary(other)
            }
        }
    )+};
}

impl_unary_disconnect!(NoDisconnect, Arc<str>);

impl<L> Disconnectable<L> for Arc<L> {
    fn disconnect_dag_arc(self, other: Arc<L>) -> Dag<Arc<L>> {
        Dag::Binary(other, self)
    }
    fn disconnect_dag_ref<'s>(&'s self, other: &'s L) -> Dag<&'s L> {
        Dag::Binary(other, self)
    }
}

impl<L> Disconnectable<L> for Option<Arc<L>> {
    fn disconnect_dag_arc(self, other: Arc<L>) -> Dag<Arc<L>> {
        match self {
            Some(right) => Dag::Binary(other, right),
            None => Dag::Unary(other),
        }
    }
    fn disconnect_dag_ref<'s>(&'s self, other: &'s L) -> Dag<&'s L> {
        match self {
            Some(right) => Dag::Binary(other, right),
            None => Dag::Unary(other),
        }
    }
}
