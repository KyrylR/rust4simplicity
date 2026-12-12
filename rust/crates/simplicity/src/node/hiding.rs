// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::jet::Jet;
use crate::node::{CoreConstructible, DisconnectConstructible, WitnessConstructible};
use crate::types::{Arrow, Context, Error};
use crate::{Cmr, FailEntropy, HasCmr, Word};

#[derive(Clone, Debug)]
enum HidingInner<'brand, N> {
    Node(N),
    Hidden { cmr: Cmr, arrow: Arrow<'brand> },
}

/// Wrapper allowing a node to be virtually "hidden" during program construction.
///
/// A `case` with one hidden child becomes `assertl`/`assertr`; any other combinator
/// with a hidden child propagates as hidden with the combined CMR.
#[derive(Clone, Debug)]
pub struct Hiding<'brand, N> {
    inner: HidingInner<'brand, N>,
}

impl<'brand, N> Hiding<'brand, N> {
    /// Create a "hidden" node with the given CMR in `ctx`.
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
        match self.map_ref_result::<_, core::convert::Infallible>(|node| Ok(mapfn(node)), cmrfn) {
            Ok(res) => res,
        }
    }

    /// Fallibly apply `mapfn` to the node if visible, or `cmrfn` to its CMR if hidden.
    #[inline]
    pub fn map_ref_result<M, Err>(
        &self,
        mapfn: impl FnOnce(&N) -> Result<M, Err>,
        cmrfn: impl FnOnce(Cmr) -> Cmr,
    ) -> Result<Hiding<'brand, M>, Err> {
        Ok(match &self.inner {
            HidingInner::Node(n) => Hiding::from(mapfn(n)?),
            HidingInner::Hidden { cmr, arrow } => {
                Hiding::hidden(cmrfn(*cmr), arrow.inference_context())
            }
        })
    }

    /// Access the non-hidden node inside the wrapper, or `None` if hidden.
    pub fn as_node(&self) -> Option<&N> {
        match &self.inner {
            HidingInner::Node(n) => Some(n),
            HidingInner::Hidden { .. } => None,
        }
    }

    /// Consume the wrapper and return the non-hidden node, or `None` if hidden.
    pub fn into_node(self) -> Option<N> {
        match self.inner {
            HidingInner::Node(n) => Some(n),
            HidingInner::Hidden { .. } => None,
        }
    }
}

impl<'brand, N: HasCmr + CoreConstructible<'brand>> Hiding<'brand, N> {
    fn zip_ref<M: CoreConstructible<'brand>>(
        &self,
        other: &Self,
        node_zipfn: impl FnOnce(&N, &N) -> Result<M, Error>,
        cmr_zipfn: impl FnOnce(Cmr, Cmr) -> Cmr,
    ) -> Result<Hiding<'brand, M>, Error> {
        Ok(match (&self.inner, &other.inner) {
            (HidingInner::Node(l), HidingInner::Node(r)) => Hiding::from(node_zipfn(l, r)?),
            _ => {
                self.inference_context()
                    .check_eq(other.inference_context())?;
                Hiding::hidden(cmr_zipfn(self.cmr(), other.cmr()), self.inference_context())
            }
        })
    }

    /// Replace a visible node with its CMR and a fresh free type arrow.
    pub fn hide(self) -> Self {
        match self.inner {
            HidingInner::Node(node) => Self::hidden(node.cmr(), node.inference_context()),
            HidingInner::Hidden { .. } => self,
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
    (unary: $($f:ident => $c:ident),+) => {$( fn $f(c: &Self) -> Self { c.map_ref(N::$f, Cmr::$c) } )+};
    (binary: $($f:ident),+) => {$( fn $f(l: &Self, r: &Self) -> Result<Self, Error> { l.zip_ref(r, N::$f, Cmr::$f) } )+};
}

impl<'brand, N: HasCmr + CoreConstructible<'brand>> CoreConstructible<'brand>
    for Hiding<'brand, N>
{
    fwd_hiding!(ctx: iden, unit, fail(e: FailEntropy), const_word(w: Word), jet(j: &dyn Jet));
    fwd_hiding!(unary: injl => injl, injr => injr, take => take, drop_ => drop);
    fwd_hiding!(binary: comp, pair);

    fn case(left: &Self, right: &Self) -> Result<Self, Error> {
        use HidingInner as I;
        left.inference_context()
            .check_eq(right.inference_context())?;
        Ok(match (&left.inner, &right.inner) {
            (I::Node(l), I::Node(r)) => N::case(l, r)?.into(),
            (I::Hidden { cmr, .. }, I::Node(r)) => N::assertr(*cmr, r)?.into(),
            (I::Node(l), I::Hidden { cmr, .. }) => N::assertl(l, *cmr)?.into(),
            (I::Hidden { cmr: l, .. }, I::Hidden { cmr: r, .. }) => {
                Self::hidden(Cmr::case(*l, *r), left.inference_context())
            }
        })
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
