// SPDX-License-Identifier: MIT OR Apache-2.0

//! A disconnected right child contributes to the IHR but leaves the CMR unchanged.

use std::sync::Arc;

use crate::dag::Dag;

/// Placeholder for a disconnected child at commitment time.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct NoDisconnect;

/// The right child of a `disconnect` combinator, which may still be absent.
pub trait Disconnectable<L> {
    /// Return both children when the right child is present, or just the left child otherwise.
    fn disconnect_dag_arc(self, left: Arc<L>) -> Dag<Arc<L>>;

    /// Borrow the children in the same order as [`Self::disconnect_dag_arc`].
    fn disconnect_dag_ref<'s>(&'s self, left: &'s L) -> Dag<&'s L>;
}

macro_rules! impl_unary_disconnect {
    ($($ty:ty),+) => {$(
        impl<L> Disconnectable<L> for $ty {
            fn disconnect_dag_arc(self, left: Arc<L>) -> Dag<Arc<L>> {
                Dag::Unary(left)
            }

            fn disconnect_dag_ref<'s>(&'s self, left: &'s L) -> Dag<&'s L> {
                Dag::Unary(left)
            }
        }
    )+};
}

impl_unary_disconnect!(NoDisconnect, Arc<str>);

impl<L> Disconnectable<L> for Arc<L> {
    fn disconnect_dag_arc(self, left: Arc<L>) -> Dag<Arc<L>> {
        Dag::Binary(left, self)
    }

    fn disconnect_dag_ref<'s>(&'s self, left: &'s L) -> Dag<&'s L> {
        Dag::Binary(left, self)
    }
}

impl<L> Disconnectable<L> for Option<Arc<L>> {
    fn disconnect_dag_arc(self, left: Arc<L>) -> Dag<Arc<L>> {
        children(left, self)
    }

    fn disconnect_dag_ref<'s>(&'s self, left: &'s L) -> Dag<&'s L> {
        children(left, self.as_deref())
    }
}

fn children<T>(left: T, right: Option<T>) -> Dag<T> {
    match right {
        Some(right) => Dag::Binary(left, right),
        None => Dag::Unary(left),
    }
}
