// SPDX-License-Identifier: MIT OR Apache-2.0

use super::inner::infallible;
use super::{CoreConstructible, DisconnectConstructible, WitnessConstructible};
use crate::jet::Jet;
use crate::types::{Arrow, Context, Error};
use crate::{Cmr, FailEntropy, HasCmr, Word};

/// A node that can be hidden behind its CMR during construction.
///
/// A `case` with one hidden branch becomes an assertion.
/// For other combinators, hiding a child hides the entire expression.
#[derive(Clone, Debug)]
pub struct Hiding<'brand, N> {
    inner: HidingInner<'brand, N>,
}

impl<'brand, N> Hiding<'brand, N> {
    /// Create a hidden node with a fresh arrow in `ctx`.
    pub fn hidden(cmr: Cmr, ctx: &Context<'brand>) -> Self {
        Self {
            inner: HidingInner::Hidden {
                cmr,
                arrow: Arrow::hidden(ctx),
            },
        }
    }

    /// Apply `mapfn` to the node if visible, or `cmrfn` to its CMR if hidden.
    #[inline]
    pub fn map_ref<M>(
        &self,
        mapfn: impl FnOnce(&N) -> M,
        cmrfn: impl FnOnce(Cmr) -> Cmr,
    ) -> Hiding<'brand, M> {
        infallible(self.map_ref_result(|node| Ok(mapfn(node)), cmrfn))
    }

    /// Fallibly apply `mapfn` to the node if visible, or `cmrfn` to its CMR if hidden.
    #[inline]
    pub fn map_ref_result<M, Err>(
        &self,
        mapfn: impl FnOnce(&N) -> Result<M, Err>,
        cmrfn: impl FnOnce(Cmr) -> Cmr,
    ) -> Result<Hiding<'brand, M>, Err> {
        match &self.inner {
            HidingInner::Node(node) => mapfn(node).map(Hiding::from),
            HidingInner::Hidden { cmr, arrow } => {
                Ok(Hiding::hidden(cmrfn(*cmr), arrow.inference_context()))
            }
        }
    }

    /// Borrow the node if it is visible.
    pub fn as_node(&self) -> Option<&N> {
        match &self.inner {
            HidingInner::Node(n) => Some(n),
            HidingInner::Hidden { .. } => None,
        }
    }

    /// Consume the wrapper and return the node if it is visible.
    pub fn into_node(self) -> Option<N> {
        match self.inner {
            HidingInner::Node(n) => Some(n),
            HidingInner::Hidden { .. } => None,
        }
    }
}

impl<'brand, N: HasCmr + CoreConstructible<'brand>> Hiding<'brand, N> {
    /// Replace a visible node with its CMR and a fresh free type arrow.
    pub fn hide(self) -> Self {
        match self.inner {
            HidingInner::Node(node) => Self::hidden(node.cmr(), node.inference_context()),
            HidingInner::Hidden { .. } => self,
        }
    }

    fn zip_ref(
        &self,
        other: &Self,
        combine: impl FnOnce(&N, &N) -> Result<N, Error>,
        combine_cmr: impl FnOnce(Cmr, Cmr) -> Cmr,
    ) -> Result<Self, Error> {
        match (self.as_node(), other.as_node()) {
            (Some(left), Some(right)) => combine(left, right).map(Self::from),
            _ => {
                let ctx = self.inference_context();
                ctx.check_eq(other.inference_context())?;
                Ok(Self::hidden(combine_cmr(self.cmr(), other.cmr()), ctx))
            }
        }
    }
}

impl<N: HasCmr> HasCmr for Hiding<'_, N> {
    fn cmr(&self) -> Cmr {
        match &self.inner {
            HidingInner::Node(node) => node.cmr(),
            HidingInner::Hidden { cmr, .. } => *cmr,
        }
    }
}

impl<'brand, N> From<N> for Hiding<'brand, N> {
    fn from(node: N) -> Self {
        Self {
            inner: HidingInner::Node(node),
        }
    }
}

macro_rules! fwd_hiding {
    (ctx: $($f:ident $(($a:ident: $t:ty))?),+) => {$(
        fn $f(ctx: &Context<'brand> $(, $a: $t)?) -> Self {
            N::$f(ctx $(, $a)?).into()
        }
    )+};
    (unary: $($f:ident => $c:ident),+) => {$(
        fn $f(child: &Self) -> Self {
            child.map_ref(N::$f, Cmr::$c)
        }
    )+};
    (binary: $($f:ident),+) => {$(
        fn $f(left: &Self, right: &Self) -> Result<Self, Error> {
            left.zip_ref(right, N::$f, Cmr::$f)
        }
    )+};
}

impl<'brand, N: HasCmr + CoreConstructible<'brand>> CoreConstructible<'brand>
    for Hiding<'brand, N>
{
    fwd_hiding!(ctx: iden, unit, fail(e: FailEntropy), const_word(w: Word), jet(j: &dyn Jet));
    fwd_hiding!(unary: injl => injl, injr => injr, take => take, drop_ => drop);
    fwd_hiding!(binary: comp, pair);

    fn case(left: &Self, right: &Self) -> Result<Self, Error> {
        use HidingInner::{Hidden, Node};

        let ctx = left.inference_context();
        ctx.check_eq(right.inference_context())?;

        match (&left.inner, &right.inner) {
            (Node(l), Node(r)) => N::case(l, r).map(Self::from),
            (Hidden { cmr, .. }, Node(r)) => N::assertr(*cmr, r).map(Self::from),
            (Node(l), Hidden { cmr, .. }) => N::assertl(l, *cmr).map(Self::from),
            (Hidden { cmr: l, .. }, Hidden { cmr: r, .. }) => {
                Ok(Self::hidden(Cmr::case(*l, *r), ctx))
            }
        }
    }

    fn assertl(left: &Self, right: Cmr) -> Result<Self, Error> {
        left.map_ref_result(|l| N::assertl(l, right), |l| Cmr::case(l, right))
    }

    fn assertr(left: Cmr, right: &Self) -> Result<Self, Error> {
        right.map_ref_result(|r| N::assertr(left, r), |r| Cmr::case(left, r))
    }

    fn arrow(&self) -> &Arrow<'brand> {
        match &self.inner {
            HidingInner::Node(node) => node.arrow(),
            HidingInner::Hidden { arrow, .. } => arrow,
        }
    }
}

impl<'brand, X, N> DisconnectConstructible<'brand, Option<X>> for Hiding<'brand, N>
where
    N: DisconnectConstructible<'brand, Option<X>> + CoreConstructible<'brand> + HasCmr,
{
    fn disconnect(left: &Self, right: &Option<X>) -> Result<Self, Error> {
        left.map_ref_result(|l| N::disconnect(l, right), Cmr::disconnect)
    }
}

impl<'brand, W, N> WitnessConstructible<'brand, W> for Hiding<'brand, N>
where
    N: WitnessConstructible<'brand, W> + CoreConstructible<'brand>,
{
    fn witness(ctx: &Context<'brand>, witness: W) -> Self {
        N::witness(ctx, witness).into()
    }
}

#[derive(Clone, Debug)]
enum HidingInner<'brand, N> {
    Node(N),
    Hidden { cmr: Cmr, arrow: Arrow<'brand> },
}
