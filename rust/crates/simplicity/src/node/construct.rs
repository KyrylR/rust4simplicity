// SPDX-License-Identifier: MIT OR Apache-2.0

use std::io;
use std::sync::Arc;

use super::{
    Commit, CommitData, CommitNode, Constructible, CoreConstructible, DisconnectConstructible,
    Marker, NoDisconnect, NoWitness, Node, Redeem, WitnessConstructible,
};
use crate::dag::InternalSharing;
use crate::jet::{Jet, JetEnvironment};
use crate::types::{self, Arrow};
use crate::{BitIter, BitWriter, Cmr, FailEntropy, FinalizeError, RedeemNode, Value, Word};

/// Construction nodes have no sharing ID while type inference is in progress.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum ConstructId {}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct Construct<'brand> {
    never: std::convert::Infallible,
    phantom: std::marker::PhantomData<&'brand ()>,
}

impl<'brand> Marker for Construct<'brand> {
    type CachedData = ConstructData<'brand>;
    type Witness = Option<Value>;
    type Disconnect = Option<Arc<ConstructNode<'brand>>>;
    type SharingId = ConstructId;

    fn compute_sharing_id(_: Cmr, _: &ConstructData<'brand>) -> Option<ConstructId> {
        None
    }
}

/// A node whose types are still being inferred.
pub type ConstructNode<'brand> = Node<Construct<'brand>>;

impl<'brand> ConstructNode<'brand> {
    /// Return the node's current type arrow.
    pub fn arrow(&self) -> &Arrow<'brand> {
        self.data.arrow()
    }

    /// Constrain both ends of the root arrow to unit.
    pub fn set_arrow_to_program(&self) -> Result<(), types::Error> {
        let arrow = self.arrow();
        let ctx = arrow.inference_context();
        let unit = types::Type::unit(ctx);

        ctx.unify(&arrow.source, &unit, "setting root source to unit")?;
        ctx.unify(&arrow.target, &unit, "setting root target to unit")
    }

    /// Finalize all types and unify source and target with unit to produce a [`CommitNode`].
    pub fn finalize_types(&self) -> Result<Arc<CommitNode>, types::Error> {
        self.set_arrow_to_program()?;
        self.finalize_types_non_program()
    }

    /// Finalize all types without forcing source and target to unit.
    pub fn finalize_types_non_program(&self) -> Result<Arc<CommitNode>, types::Error> {
        self.convert_with::<InternalSharing, Commit, _>(
            |_, _| Ok(NoWitness),
            |_, _, _| Ok(NoDisconnect),
            |d, inner| {
                CommitData::new(d.node.arrow(), inner.map(|n| n.cached_data())).map(Arc::new)
            },
        )
    }

    /// Finalize as an unpruned [`RedeemNode`], zero-filling unpopulated witnesses.
    pub fn finalize_unpruned(&self) -> Result<Arc<RedeemNode>, FinalizeError> {
        self.to_redeem(
            FinalizeError::Type,
            || FinalizeError::DisconnectRedeemTime,
            |node, wit| match wit {
                Some(wit) => Ok(wit.shallow_clone()),
                None => node
                    .arrow()
                    .target
                    .finalize()
                    .map(|ty| Value::zero(&ty))
                    .map_err(FinalizeError::Type),
            },
        )
    }

    /// Finalize and prune for `env` (see [`RedeemNode::prune`]).
    pub fn finalize_pruned<JE: JetEnvironment>(
        &self,
        env: &JE,
    ) -> Result<Arc<RedeemNode>, FinalizeError> {
        self.finalize_unpruned()?
            .prune(env)
            .map_err(FinalizeError::Execution)
    }

    /// Decode a Simplicity expression from bits, without witness data.
    pub fn decode<I: Iterator<Item = u8>, J: Jet>(
        context: &types::Context<'brand>,
        mut bits: BitIter<I>,
    ) -> Result<Arc<Self>, crate::decode::Error> {
        let expression = crate::decode::decode_expression::<I, J>(context, &mut bits)?;
        bits.close()?;
        Ok(expression)
    }

    #[cfg(feature = "base64")]
    #[allow(clippy::should_implement_trait)] // Parsing requires a type context and returns an `Arc`.
    pub fn from_str<J: Jet>(
        context: &types::Context<'brand>,
        s: &str,
    ) -> Result<Arc<Self>, crate::ParseError> {
        Self::decode::<_, J>(context, super::decode_base64(s)?)
            .map_err(|e| crate::ParseError::Decode(crate::DecodeError::Decode(e)))
    }

    /// Encode a Simplicity expression to bits, with no witness data.
    #[deprecated(since = "0.5.0", note = "use Self::encode_without_witness instead")]
    pub fn encode(&self, w: &mut BitWriter<&mut dyn io::Write>) -> io::Result<usize> {
        self.encode_program(w)
    }

    pub(super) fn to_redeem<E>(
        &self,
        mut on_type: impl FnMut(types::Error) -> E,
        mut missing_disc: impl FnMut() -> E,
        mut witness: impl FnMut(&ConstructNode<'brand>, Option<&Value>) -> Result<Value, E>,
    ) -> Result<Arc<RedeemNode>, E> {
        self.convert_with::<InternalSharing, Redeem, E>(
            |d, wit| witness(d.node, wit.as_ref()),
            |_, right, _| right.cloned().ok_or_else(&mut missing_disc),
            |d, inner| {
                let arrow = d.node.arrow().finalize().map_err(&mut on_type)?;
                Ok(super::redeem_data(arrow, inner))
            },
        )
    }
}

#[derive(Clone, Debug)]
pub struct ConstructData<'brand> {
    arrow: Arrow<'brand>,
}

impl<'brand> ConstructData<'brand> {
    /// Constructs a new [`ConstructData`] from an unfinalized type arrow.
    pub fn new(arrow: Arrow<'brand>) -> Self {
        Self { arrow }
    }

    /// Return the node's current type arrow.
    pub fn arrow(&self) -> &Arrow<'brand> {
        &self.arrow
    }

    pub(super) fn from_nodes(
        ctx: &types::Context<'brand>,
        inner: super::convert::ConvInner<Construct<'brand>>,
    ) -> Result<Self, types::Error> {
        Self::from_inner(
            ctx,
            inner.map(|n| n.cached_data()).map_witness(Clone::clone),
        )
    }
}

macro_rules! fwd_arrow {
    (ctx: $($f:ident),+) => {$(
        fn $f(ctx: &types::Context<'brand>) -> Self {
            Self::new(Arrow::$f(ctx))
        }
    )+};
    (unary: $($f:ident),+) => {$(
        fn $f(child: &Self) -> Self {
            Self::new(Arrow::$f(&child.arrow))
        }
    )+};
    (binary: $($f:ident),+) => {$(
        fn $f(left: &Self, right: &Self) -> Result<Self, types::Error> {
            Arrow::$f(&left.arrow, &right.arrow).map(Self::new)
        }
    )+};
}

impl<'brand> CoreConstructible<'brand> for ConstructData<'brand> {
    fwd_arrow!(ctx: iden, unit);
    fwd_arrow!(unary: injl, injr, take, drop_);
    fwd_arrow!(binary: comp, case, pair);

    fn assertl(l: &Self, _: Cmr) -> Result<Self, types::Error> {
        Arrow::assertl(&l.arrow).map(Self::new)
    }

    fn assertr(_: Cmr, r: &Self) -> Result<Self, types::Error> {
        Arrow::assertr(&r.arrow).map(Self::new)
    }

    fn fail(ctx: &types::Context<'brand>, _: FailEntropy) -> Self {
        Self::new(Arrow::fail(ctx))
    }

    fn const_word(ctx: &types::Context<'brand>, word: Word) -> Self {
        Self::new(Arrow::const_word(ctx, &word))
    }

    fn jet(ctx: &types::Context<'brand>, jet: &dyn Jet) -> Self {
        Self::new(Arrow::jet(ctx, jet))
    }

    fn arrow(&self) -> &Arrow<'brand> {
        &self.arrow
    }
}

impl<'brand> DisconnectConstructible<'brand, Option<Arc<ConstructNode<'brand>>>>
    for ConstructData<'brand>
{
    fn disconnect(
        left: &Self,
        right: &Option<Arc<ConstructNode<'brand>>>,
    ) -> Result<Self, types::Error> {
        Arrow::disconnect(&left.arrow, &right.as_deref().map(ConstructNode::arrow)).map(Self::new)
    }
}

impl<'brand> WitnessConstructible<'brand, Option<Value>> for ConstructData<'brand> {
    fn witness(ctx: &types::Context<'brand>, _: Option<Value>) -> Self {
        Self::new(Arrow::witness(ctx))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Final;

    type N<'b> = Arc<ConstructNode<'b>>;

    #[test]
    fn occurs_checks_and_errors() {
        let assert_occurs = |build: for<'a> fn(&types::Context<'a>) -> N<'a>| {
            types::Context::with_context(|ctx| {
                assert!(matches!(
                    build(&ctx).finalize_types_non_program(),
                    Err(types::Error::OccursCheck { .. })
                ));
            });
        };

        assert_occurs(|ctx| {
            let id = N::iden(ctx);
            N::disconnect(&id, &Some(Arc::clone(&id))).unwrap()
        });

        assert_occurs(|ctx| {
            let id = N::iden(ctx);
            let d = N::drop_(&N::pair(&N::injr(&id), &id).unwrap());
            let c1 = N::case(&d, &d).unwrap();
            let c2 = N::case(&c1, &c1).unwrap();
            N::comp(&N::comp(&c2, &c2).unwrap(), &c1).unwrap()
        });

        assert_occurs(|ctx| {
            let mut x = N::drop_(&N::witness(ctx, None));
            for _ in 0..4 {
                x = N::comp(&x, &x).unwrap();
            }

            let c5 = N::comp(&x, &x).unwrap();
            let case = N::case(&c5, &x).unwrap();
            let c2 = N::case(&N::drop_(&case), &case).unwrap();
            let c6 = N::comp(&c2, &c2).unwrap();
            let c3 = N::case(&c6, &c6).unwrap();
            let c7 = N::comp(&c3, &c3).unwrap();
            N::comp(&c7, &c7).unwrap()
        });

        types::Context::with_context(|ctx| {
            let u = N::unit(&ctx);
            let case = N::case(&u, &u).unwrap();
            assert!(matches!(
                N::disconnect(&case, &Some(u)),
                Err(types::Error::Bind { .. })
            ));

            let w0 = N::witness(&ctx, None);
            let d2 = N::drop_(&N::iden(&ctx));
            let t5 = N::take(&N::iden(&ctx));
            let ca6 = N::case(&N::iden(&ctx), &t5).unwrap();
            let ca7 = N::case(&d2, &ca6).unwrap();
            let c10 = N::comp(&N::comp(&w0, &ca7).unwrap(), &N::unit(&ctx)).unwrap();
            assert!(matches!(
                c10.finalize_types(),
                Err(types::Error::OccursCheck { .. })
            ));
        });
    }

    #[test]
    fn scribe_and_regression_286() {
        types::Context::with_context(|ctx| {
            let u = N::unit(&ctx);
            let b0 = N::const_word(&ctx, Word::u1(0));
            let b1 = N::const_word(&ctx, Word::u1(1));

            for (node, val) in [
                (Arc::clone(&u), Value::unit()),
                (Arc::clone(&b0), Value::u1(0)),
                (Arc::clone(&b1), Value::u1(1)),
                (N::const_word(&ctx, Word::u2(1)), Value::u2(1)),
                (N::injl(&b0), Value::left(Value::u1(0), Final::unit())),
                (N::injr(&b1), Value::right(Final::unit(), Value::u1(1))),
                (
                    N::pair(&u, &u).unwrap(),
                    Value::product(Value::unit(), Value::unit()),
                ),
            ] {
                assert_eq!(node.cmr(), N::scribe(&ctx, &val).cmr());
            }

            let cmr = Cmr::from_byte_array([0xde; 32]);
            let i4 = N::injl(&N::injr(&N::injr(&N::injl(&N::unit(&ctx)))));
            let i7 = N::injr(&N::injl(&N::unit(&ctx)));
            let a10 = N::assertr(cmr, &N::unit(&ctx)).unwrap();
            let a13 = N::assertl(&N::assertr(cmr, &N::unit(&ctx)).unwrap(), cmr).unwrap();
            let c15 = N::comp(&N::pair(&i4, &i7).unwrap(), &N::case(&a10, &a13).unwrap()).unwrap();

            let fin = c15.finalize_types().unwrap();
            let prog = fin.to_vec_without_witness();

            assert_eq!(
                hex::DisplayHex::as_hex(&prog[..]).to_string(),
                "dc920a28812b6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f243090e00b10e00680",
            );
            assert_eq!(
                fin,
                CommitNode::decode::<_, crate::jet::Core>(BitIter::from(prog)).unwrap()
            );
        });
    }
}
