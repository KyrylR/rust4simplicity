// SPDX-License-Identifier: MIT OR Apache-2.0

use super::{Disconnectable, FailEntropy};
use crate::Cmr;
use crate::dag::Dag;
use crate::jet::Jet;
use crate::value::Word;
use std::convert::Infallible;
use std::fmt;
use std::sync::Arc;

/// Internal "Simplicity DAG" structure indicating the combinator and its children.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum Inner<C, X, W> {
    /// Identity
    Iden,
    /// Unit constant
    Unit,
    /// Left injection of some child
    InjL(C),
    /// Right injection of some child
    InjR(C),
    /// Take of some child
    Take(C),
    /// Drop of some child
    Drop(C),
    /// Composition of a left and right child
    Comp(C, C),
    /// Case of a left and right child
    Case(C, C),
    /// Left assertion of a left child and right CMR
    AssertL(C, Cmr),
    /// Right assertion of a left CMR and right child
    AssertR(Cmr, C),
    /// Pair of a left and right child
    Pair(C, C),
    /// Disconnect of a left and right child
    Disconnect(C, X),
    /// Witness data (missing during commitment, inserted during redemption)
    Witness(W),
    /// Universal fail
    Fail(FailEntropy),
    /// Application jet
    Jet(Box<dyn Jet>),
    /// Constant word
    Word(Word),
}

fn infallible<T>(r: Result<T, Infallible>) -> T {
    match r {
        Ok(v) => v,
    }
}

trait ChildMap<C, D, E> {
    fn one(self, c: C) -> Result<D, E>;
    fn two<R>(self, l: C, r: C, f: fn(D, D) -> R) -> Result<R, E>;
}

impl<C, D, E, F: FnMut(C) -> Result<D, E>> ChildMap<C, D, E> for F {
    fn one(mut self, c: C) -> Result<D, E> {
        self(c)
    }
    fn two<R>(mut self, l: C, r: C, f: fn(D, D) -> R) -> Result<R, E> {
        Ok(f(self(l)?, self(r)?))
    }
}

impl<C, D, E, FL: FnOnce(C) -> Result<D, E>, FR: FnOnce(C) -> Result<D, E>> ChildMap<C, D, E>
    for (FL, FR)
{
    fn one(self, c: C) -> Result<D, E> {
        (self.0)(c)
    }
    fn two<R>(self, l: C, r: C, f: fn(D, D) -> R) -> Result<R, E> {
        Ok(f((self.0)(l)?, (self.1)(r)?))
    }
}

macro_rules! match_dag {
    ($self:expr, $child:expr, ($l:ident, $r:ident) => $disc:expr) => {
        match $self {
            Inner::Iden
            | Inner::Unit
            | Inner::Witness(_)
            | Inner::Fail(_)
            | Inner::Jet(_)
            | Inner::Word(_) => Dag::Nullary,
            Inner::InjL(c)
            | Inner::InjR(c)
            | Inner::Take(c)
            | Inner::Drop(c)
            | Inner::AssertL(c, _)
            | Inner::AssertR(_, c) => Dag::Unary($child(c)),
            Inner::Comp(l, r) | Inner::Case(l, r) | Inner::Pair(l, r) => {
                Dag::Binary($child(l), $child(r))
            }
            Inner::Disconnect($l, $r) => $disc,
        }
    };
}

impl<C, X, W> Inner<C, X, W> {
    fn try_map_all<D, Y, V, E>(
        self,
        fc: impl ChildMap<C, D, E>,
        fx: impl FnOnce(X) -> Result<Y, E>,
        fw: impl FnOnce(W) -> Result<V, E>,
    ) -> Result<Inner<D, Y, V>, E> {
        Ok(match self {
            Inner::Iden => Inner::Iden,
            Inner::Unit => Inner::Unit,
            Inner::InjL(c) => Inner::InjL(fc.one(c)?),
            Inner::InjR(c) => Inner::InjR(fc.one(c)?),
            Inner::Take(c) => Inner::Take(fc.one(c)?),
            Inner::Drop(c) => Inner::Drop(fc.one(c)?),
            Inner::Comp(l, r) => fc.two(l, r, Inner::Comp)?,
            Inner::Case(l, r) => fc.two(l, r, Inner::Case)?,
            Inner::AssertL(c, cmr) => Inner::AssertL(fc.one(c)?, cmr),
            Inner::AssertR(cmr, c) => Inner::AssertR(cmr, fc.one(c)?),
            Inner::Pair(l, r) => fc.two(l, r, Inner::Pair)?,
            Inner::Disconnect(l, r) => Inner::Disconnect(fc.one(l)?, fx(r)?),
            Inner::Witness(w) => Inner::Witness(fw(w)?),
            Inner::Fail(e) => Inner::Fail(e),
            Inner::Jet(j) => Inner::Jet(j),
            Inner::Word(w) => Inner::Word(w),
        })
    }

    /// Convert a node's combinator data to a different type.
    pub fn map<D, F: FnMut(C) -> D>(self, mut f: F) -> Inner<D, X, W> {
        infallible(self.map_result(|c| Ok(f(c))))
    }

    /// Convert a node's combinator data to a different type, fallibly.
    pub fn map_result<D, E, F: FnMut(C) -> Result<D, E>>(self, f: F) -> Result<Inner<D, X, W>, E> {
        self.try_map_all(f, Ok, Ok)
    }

    /// Convert a node's combinator data to a different type, mapping each child separately.
    ///
    /// Importantly, the child of an `AssertR` node is considered the left child because it is
    /// the sole DAG child.
    pub fn map_left_right<D, FL, FR>(self, fl: FL, fr: FR) -> Inner<D, X, W>
    where
        FL: FnOnce(C) -> D,
        FR: FnOnce(C) -> D,
    {
        infallible(self.try_map_all((|c| Ok(fl(c)), |c| Ok(fr(c))), Ok, Ok))
    }

    /// Take references to all contained data.
    pub fn as_ref(&self) -> Inner<&C, &X, &W> {
        match self {
            Inner::Iden => Inner::Iden,
            Inner::Unit => Inner::Unit,
            Inner::InjL(c) => Inner::InjL(c),
            Inner::InjR(c) => Inner::InjR(c),
            Inner::Take(c) => Inner::Take(c),
            Inner::Drop(c) => Inner::Drop(c),
            Inner::Comp(l, r) => Inner::Comp(l, r),
            Inner::Case(l, r) => Inner::Case(l, r),
            Inner::AssertL(c, cmr) => Inner::AssertL(c, *cmr),
            Inner::AssertR(cmr, c) => Inner::AssertR(*cmr, c),
            Inner::Pair(l, r) => Inner::Pair(l, r),
            Inner::Disconnect(l, r) => Inner::Disconnect(l, r),
            Inner::Witness(w) => Inner::Witness(w),
            Inner::Fail(e) => Inner::Fail(*e),
            Inner::Jet(j) => Inner::Jet(j.clone()),
            Inner::Word(w) => Inner::Word(w.shallow_clone()),
        }
    }

    /// Take references to only the disconnect node.
    pub fn disconnect_as_ref(&self) -> Inner<C, &X, W>
    where
        C: Copy,
        W: Copy,
    {
        self.as_ref().map(|&c| c).map_witness(|&w| w)
    }

    /// Convert a node's disconnect data to a different type.
    pub fn map_disconnect<Y, F: FnOnce(X) -> Y>(self, f: F) -> Inner<C, Y, W> {
        infallible(self.map_disconnect_result(|x| Ok(f(x))))
    }

    /// Convert a node's disconnect data to a different type, fallibly.
    pub fn map_disconnect_result<Y, E, F: FnOnce(X) -> Result<Y, E>>(
        self,
        f: F,
    ) -> Result<Inner<C, Y, W>, E> {
        self.try_map_all(Ok, f, Ok)
    }

    /// Convert a node's witness data to a different type.
    pub fn map_witness<V, F: FnOnce(W) -> V>(self, f: F) -> Inner<C, X, V> {
        infallible(self.map_witness_result(|w| Ok(f(w))))
    }

    /// Convert a node's witness data to a different type, fallibly.
    pub fn map_witness_result<V, E, F: FnOnce(W) -> Result<V, E>>(
        self,
        f: F,
    ) -> Result<Inner<C, X, V>, E> {
        self.try_map_all(Ok, Ok, f)
    }
}

impl<C, X: Disconnectable<C>, W> Inner<Arc<C>, X, W> {
    /// Collapse the node information to a `Dag`.
    pub fn into_dag(self) -> Dag<Arc<C>> {
        match_dag!(self, std::convert::identity, (l, r) => r.disconnect_dag_arc(l))
    }

    /// Collapse the node information to a `Dag`.
    pub fn as_dag(&self) -> Dag<&C> {
        match_dag!(self, Arc::as_ref, (l, r) => r.disconnect_dag_ref(l))
    }

    pub(crate) fn as_dag_arc(&self) -> Dag<Arc<C>>
    where
        X: Clone,
    {
        match_dag!(self, Arc::clone, (l, r) => r.clone().disconnect_dag_arc(Arc::clone(l)))
    }
}

impl<C, X, W> Inner<Option<C>, X, W> {
    /// Convert an `Inner<Option<C>, X, W>` to an `Option<Inner<C, X, W>>`.
    pub fn transpose(self) -> Option<Inner<C, X, W>> {
        self.map_result(|c| c.ok_or(())).ok()
    }
}

impl<C, X, W> Inner<C, Option<X>, W> {
    /// Convert an `Inner<C, Option<X>, W>` to an `Option<Inner<C, X, W>>`.
    pub fn transpose_disconnect(self) -> Option<Inner<C, X, W>> {
        self.map_disconnect_result(|x| x.ok_or(())).ok()
    }
}

impl<C, X, W> Inner<C, X, Option<W>> {
    /// Convert an `Inner<C, X, Option<W>>` to an `Option<Inner<C, X, W>>`.
    pub fn transpose_witness(self) -> Option<Inner<C, X, W>> {
        self.map_witness_result(|w| w.ok_or(())).ok()
    }
}

impl<C, X, W: Copy> Inner<C, X, &W> {
    /// Copies witness data.
    pub fn copy_witness(self) -> Inner<C, X, W> {
        self.map_witness(W::clone)
    }
}

impl<C, X: Copy, W> Inner<C, &X, W> {
    /// Copies disconnect data.
    pub fn copy_disconnect(self) -> Inner<C, X, W> {
        self.map_disconnect(X::clone)
    }
}

impl<C, X, W> fmt::Display for Inner<C, X, W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Inner::Iden => f.write_str("iden"),
            Inner::Unit => f.write_str("unit"),
            Inner::InjL(_) => f.write_str("injl"),
            Inner::InjR(_) => f.write_str("injr"),
            Inner::Take(_) => f.write_str("take"),
            Inner::Drop(_) => f.write_str("drop"),
            Inner::Comp(_, _) => f.write_str("comp"),
            Inner::Case(_, _) => f.write_str("case"),
            Inner::AssertL(_, _) => f.write_str("assertl"),
            Inner::AssertR(_, _) => f.write_str("assertr"),
            Inner::Pair(_, _) => f.write_str("pair"),
            Inner::Disconnect(_, _) => f.write_str("disconnect"),
            Inner::Witness(..) => f.write_str("witness"),
            Inner::Fail(..) => f.write_str("fail"),
            Inner::Jet(jet) => write!(f, "jet({jet})"),
            Inner::Word(w) => write!(f, "word({w})"),
        }
    }
}
