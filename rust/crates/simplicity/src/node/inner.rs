// SPDX-License-Identifier: MIT OR Apache-2.0

use std::convert::Infallible;
use std::fmt;
use std::sync::Arc;

use super::{Disconnectable, FailEntropy};
use crate::Cmr;
use crate::dag::Dag;
use crate::jet::Jet;
use crate::value::Word;

/// A combinator with children `C`, disconnect payload `X` and witness payload `W`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum Inner<C, X, W> {
    /// Return the input unchanged.
    Iden,
    /// Return the unit value.
    Unit,
    /// Inject the result into the left side of a sum.
    InjL(C),
    /// Inject the result into the right side of a sum.
    InjR(C),
    /// Apply the child to the first component of a product.
    Take(C),
    /// Apply the child to the second component of a product.
    Drop(C),
    /// Feed the first result into the second child.
    Comp(C, C),
    /// Choose a child by the tag of a sum.
    Case(C, C),
    /// Run the left branch and commit to the hidden right branch.
    AssertL(C, Cmr),
    /// Commit to the hidden left branch and run the right branch.
    AssertR(Cmr, C),
    /// Pair both results on the same input.
    Pair(C, C),
    /// Supply the right child at redemption time.
    Disconnect(C, X),
    /// Supply a witness value at redemption time.
    Witness(W),
    /// Fail unconditionally.
    Fail(FailEntropy),
    /// Apply a jet.
    Jet(Box<dyn Jet>),
    /// Return a constant word.
    Word(Word),
}

impl<C, X, W> Inner<C, X, W> {
    /// Map each ordinary child in DAG order.
    pub fn map<D, F: FnMut(C) -> D>(self, mut f: F) -> Inner<D, X, W> {
        infallible(self.map_result(|c| Ok(f(c))))
    }

    /// Map each ordinary child in DAG order, stopping at the first error.
    pub fn map_result<D, E, F: FnMut(C) -> Result<D, E>>(self, f: F) -> Result<Inner<D, X, W>, E> {
        self.try_map_all(f, Ok, Ok)
    }

    /// Map the left and right children separately.
    /// The only child of [`Inner::AssertR`] counts as the left child in DAG order.
    pub fn map_left_right<D, FL, FR>(self, fl: FL, fr: FR) -> Inner<D, X, W>
    where
        FL: FnOnce(C) -> D,
        FR: FnOnce(C) -> D,
    {
        infallible(self.try_map_all((|c| Ok(fl(c)), |c| Ok(fr(c))), Ok, Ok))
    }

    /// Borrow the children, disconnect payload and witness, cloning any jet or word.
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

    /// Map the disconnect payload, if present.
    pub fn map_disconnect<Y, F: FnOnce(X) -> Y>(self, f: F) -> Inner<C, Y, W> {
        infallible(self.map_disconnect_result(|x| Ok(f(x))))
    }

    /// Map the disconnect payload, propagating any error.
    pub fn map_disconnect_result<Y, E, F: FnOnce(X) -> Result<Y, E>>(
        self,
        f: F,
    ) -> Result<Inner<C, Y, W>, E> {
        self.try_map_all(Ok, f, Ok)
    }

    /// Map the witness payload, if present.
    pub fn map_witness<V, F: FnOnce(W) -> V>(self, f: F) -> Inner<C, X, V> {
        infallible(self.map_witness_result(|w| Ok(f(w))))
    }

    /// Map the witness payload, propagating any error.
    pub fn map_witness_result<V, E, F: FnOnce(W) -> Result<V, E>>(
        self,
        f: F,
    ) -> Result<Inner<C, X, V>, E> {
        self.try_map_all(Ok, Ok, f)
    }

    fn try_map_all<D, Y, V, E>(
        self,
        children: impl ChildMap<C, D, E>,
        disconnect: impl FnOnce(X) -> Result<Y, E>,
        witness: impl FnOnce(W) -> Result<V, E>,
    ) -> Result<Inner<D, Y, V>, E> {
        Ok(match self {
            Inner::Iden => Inner::Iden,
            Inner::Unit => Inner::Unit,
            Inner::InjL(c) => Inner::InjL(children.one(c)?),
            Inner::InjR(c) => Inner::InjR(children.one(c)?),
            Inner::Take(c) => Inner::Take(children.one(c)?),
            Inner::Drop(c) => Inner::Drop(children.one(c)?),
            Inner::Comp(l, r) => children.two(l, r, Inner::Comp)?,
            Inner::Case(l, r) => children.two(l, r, Inner::Case)?,
            Inner::AssertL(c, cmr) => Inner::AssertL(children.one(c)?, cmr),
            Inner::AssertR(cmr, c) => Inner::AssertR(cmr, children.one(c)?),
            Inner::Pair(l, r) => children.two(l, r, Inner::Pair)?,
            Inner::Disconnect(l, r) => Inner::Disconnect(children.one(l)?, disconnect(r)?),
            Inner::Witness(w) => Inner::Witness(witness(w)?),
            Inner::Fail(e) => Inner::Fail(e),
            Inner::Jet(j) => Inner::Jet(j),
            Inner::Word(w) => Inner::Word(w),
        })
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

impl<C, X: Disconnectable<C>, W> Inner<Arc<C>, X, W> {
    /// Move the children into a DAG node.
    pub fn into_dag(self) -> Dag<Arc<C>> {
        match_dag!(self, std::convert::identity, (l, r) => r.disconnect_dag_arc(l))
    }

    /// Borrow the children as a DAG node.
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
        self.map_witness(|&w| w)
    }
}

impl<C, X: Copy, W> Inner<C, &X, W> {
    /// Copies disconnect data.
    pub fn copy_disconnect(self) -> Inner<C, X, W> {
        self.map_disconnect(|&x| x)
    }
}

impl<C, X, W> fmt::Display for Inner<C, X, W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Inner::Iden => "iden",
            Inner::Unit => "unit",
            Inner::InjL(_) => "injl",
            Inner::InjR(_) => "injr",
            Inner::Take(_) => "take",
            Inner::Drop(_) => "drop",
            Inner::Comp(..) => "comp",
            Inner::Case(..) => "case",
            Inner::AssertL(..) => "assertl",
            Inner::AssertR(..) => "assertr",
            Inner::Pair(..) => "pair",
            Inner::Disconnect(..) => "disconnect",
            Inner::Witness(_) => "witness",
            Inner::Fail(_) => "fail",
            Inner::Jet(jet) => return write!(f, "jet({jet})"),
            Inner::Word(word) => return write!(f, "word({word})"),
        })
    }
}

pub(super) fn infallible<T>(result: Result<T, Infallible>) -> T {
    let Ok(value) = result;
    value
}

// Accept either one reusable mapper or a distinct one-shot mapper for each child.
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
        let (left, _) = self;
        left(c)
    }

    fn two<R>(self, l: C, r: C, f: fn(D, D) -> R) -> Result<R, E> {
        let (left, right) = self;
        Ok(f(left(l)?, right(r)?))
    }
}
