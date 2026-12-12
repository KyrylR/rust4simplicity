// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::dag::InternalSharing;
use crate::jet::{Jet, JetEnvironment};
use crate::types::{self, Arrow};
use crate::{BitIter, BitWriter, Cmr, FailEntropy, FinalizeError, RedeemNode, Value, Word, encode};

use std::io;
use std::sync::Arc;

use super::{
    Commit, CommitData, CommitNode, CoreConstructible, DisconnectConstructible, Marker,
    NoDisconnect, NoWitness, Node, Redeem, WitnessConstructible,
};

/// Unconstructible sharing ID ensuring [`ConstructNode`]s are never shared by ID.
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

pub type ConstructNode<'brand> = Node<Construct<'brand>>;

impl<'brand> ConstructNode<'brand> {
    /// Accessor for the node's arrow.
    pub fn arrow(&self) -> &Arrow<'brand> {
        self.data.arrow()
    }

    /// Sets the source and target type of the node to unit.
    pub fn set_arrow_to_program(&self) -> Result<(), types::Error> {
        let ctx = self.data.inference_context();
        let unit = types::Type::unit(ctx);
        ctx.unify(&self.arrow().source, &unit, "setting root source to unit")?;
        ctx.unify(&self.arrow().target, &unit, "setting root target to unit")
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
                CommitData::new(&d.node.data.arrow, inner.map(|n| n.cached_data())).map(Arc::new)
            },
        )
    }

    pub(super) fn to_redeem<E>(
        &self,
        mut on_type: impl FnMut(types::Error) -> E,
        mut missing_disc: impl FnMut() -> E,
        mut witness: impl FnMut(&ConstructNode<'brand>, &Option<Value>) -> Result<Value, E>,
    ) -> Result<Arc<RedeemNode>, E> {
        self.convert_with::<InternalSharing, Redeem, E>(
            |d, wit| witness(d.node, wit),
            |_, right, _| right.cloned().ok_or_else(&mut missing_disc),
            |d, inner| {
                Ok(super::redeem_data(
                    d.node.arrow().finalize().map_err(&mut on_type)?,
                    inner,
                ))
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
                None => {
                    let ty = node
                        .arrow()
                        .target
                        .finalize()
                        .map_err(FinalizeError::Type)?;
                    Ok(Value::zero(&ty))
                }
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
        let res = crate::decode::decode_expression::<I, J>(context, &mut bits)?;
        bits.close()?;
        Ok(res)
    }

    #[cfg(feature = "base64")]
    #[allow(clippy::should_implement_trait)] // returns Arc<Self>, needs tyctx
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
        let bits = encode::encode_program(self, w)?;
        w.flush_all()?;
        Ok(bits)
    }
}

#[derive(Clone, Debug)]
pub struct ConstructData<'brand> {
    arrow: Arrow<'brand>,
}

impl<'brand> ConstructData<'brand> {
    /// Constructs a new [`ConstructData`] from an unfinalized type arrow.
    pub fn new(arrow: Arrow<'brand>) -> Self {
        ConstructData { arrow }
    }

    /// Accessor for the node's arrow.
    pub fn arrow(&self) -> &Arrow<'brand> {
        &self.arrow
    }
}

macro_rules! fwd_arrow {
    (ctx: $($f:ident),+) => {$( fn $f(ctx: &types::Context<'brand>) -> Self { Self::new(Arrow::$f(ctx)) } )+};
    (unary: $($f:ident),+) => {$( fn $f(c: &Self) -> Self { Self::new(Arrow::$f(&c.arrow)) } )+};
    (binary: $($f:ident),+) => {$( fn $f(l: &Self, r: &Self) -> Result<Self, types::Error> { Arrow::$f(&l.arrow, &r.arrow).map(Self::new) } )+};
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
        Arrow::disconnect(&left.arrow, &right.as_ref().map(|n| n.arrow())).map(Self::new)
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
    use crate::Value;
    use crate::types::Final;

    #[test]
    fn occurs_check_error() {
        types::Context::with_context(|ctx| {
            let iden = Arc::<ConstructNode>::iden(&ctx);
            let node = Arc::<ConstructNode>::disconnect(&iden, &Some(Arc::clone(&iden))).unwrap();

            assert!(matches!(
                node.finalize_types_non_program(),
                Err(types::Error::OccursCheck { .. }),
            ));
        });
    }

    #[test]
    fn occurs_check_2() {
        types::Context::with_context(|ctx| {
            // A more complicated occurs-check test that caused a deadlock in the past.
            let iden = Arc::<ConstructNode>::iden(&ctx);
            let injr = Arc::<ConstructNode>::injr(&iden);
            let pair = Arc::<ConstructNode>::pair(&injr, &iden).unwrap();
            let drop = Arc::<ConstructNode>::drop_(&pair);

            let case1 = Arc::<ConstructNode>::case(&drop, &drop).unwrap();
            let case2 = Arc::<ConstructNode>::case(&case1, &case1).unwrap();

            let comp1 = Arc::<ConstructNode>::comp(&case2, &case2).unwrap();
            let comp2 = Arc::<ConstructNode>::comp(&comp1, &case1).unwrap();

            assert!(matches!(
                comp2.finalize_types_non_program(),
                Err(types::Error::OccursCheck { .. }),
            ));
        });
    }

    #[test]
    fn occurs_check_3() {
        types::Context::with_context(|ctx| {
            // A similar example that caused a slightly different deadlock in the past.
            let wit = Arc::<ConstructNode>::witness(&ctx, None);
            let drop = Arc::<ConstructNode>::drop_(&wit);

            let comp1 = Arc::<ConstructNode>::comp(&drop, &drop).unwrap();
            let comp2 = Arc::<ConstructNode>::comp(&comp1, &comp1).unwrap();
            let comp3 = Arc::<ConstructNode>::comp(&comp2, &comp2).unwrap();
            let comp4 = Arc::<ConstructNode>::comp(&comp3, &comp3).unwrap();
            let comp5 = Arc::<ConstructNode>::comp(&comp4, &comp4).unwrap();

            let case = Arc::<ConstructNode>::case(&comp5, &comp4).unwrap();
            let drop2 = Arc::<ConstructNode>::drop_(&case);
            let case2 = Arc::<ConstructNode>::case(&drop2, &case).unwrap();
            let comp6 = Arc::<ConstructNode>::comp(&case2, &case2).unwrap();
            let case3 = Arc::<ConstructNode>::case(&comp6, &comp6).unwrap();

            let comp7 = Arc::<ConstructNode>::comp(&case3, &case3).unwrap();
            let comp8 = Arc::<ConstructNode>::comp(&comp7, &comp7).unwrap();

            assert!(matches!(
                comp8.finalize_types_non_program(),
                Err(types::Error::OccursCheck { .. }),
            ));
        });
    }

    #[test]
    fn type_check_error() {
        types::Context::with_context(|ctx| {
            let unit = Arc::<ConstructNode>::unit(&ctx);
            let case = Arc::<ConstructNode>::case(&unit, &unit).unwrap();

            assert!(matches!(
                Arc::<ConstructNode>::disconnect(&case, &Some(unit)),
                Err(types::Error::Bind { .. }),
            ));
        });
    }

    #[test]
    fn scribe() {
        // Ok to use same type inference context for all the below tests,
        // since everything has concrete types and anyway we only care
        // about CMRs, for which type inference is irrelevant.
        types::Context::with_context(|ctx| {
            let unit = Arc::<ConstructNode>::unit(&ctx);
            let bit0 = Arc::<ConstructNode>::const_word(&ctx, Word::u1(0));
            let bit1 = Arc::<ConstructNode>::const_word(&ctx, Word::u1(1));

            assert_eq!(
                unit.cmr(),
                Arc::<ConstructNode>::scribe(&ctx, &Value::unit()).cmr()
            );
            assert_eq!(
                bit0.cmr(),
                Arc::<ConstructNode>::scribe(&ctx, &Value::u1(0)).cmr()
            );
            assert_eq!(
                bit1.cmr(),
                Arc::<ConstructNode>::scribe(&ctx, &Value::u1(1)).cmr()
            );
            assert_eq!(
                Arc::<ConstructNode>::const_word(&ctx, Word::u2(1)).cmr(),
                Arc::<ConstructNode>::scribe(&ctx, &Value::u2(1)).cmr()
            );
            assert_eq!(
                Arc::<ConstructNode>::injl(&bit0).cmr(),
                Arc::<ConstructNode>::scribe(&ctx, &Value::left(Value::u1(0), Final::unit())).cmr()
            );
            assert_eq!(
                Arc::<ConstructNode>::injr(&bit1).cmr(),
                Arc::<ConstructNode>::scribe(&ctx, &Value::right(Final::unit(), Value::u1(1)))
                    .cmr()
            );
            assert_eq!(
                Arc::<ConstructNode>::pair(&unit, &unit).unwrap().cmr(),
                Arc::<ConstructNode>::scribe(&ctx, &Value::product(Value::unit(), Value::unit()))
                    .cmr()
            );
        });
    }

    #[test]
    fn regression_286_1() {
        // This is the smallest pure Simplicity program I was able to find that exhibits the bad
        // behavior seen in https://github.com/BlockstreamResearch/rust-simplicity/issues/286
        types::Context::with_context(|ctx| {
            let cmr = Cmr::from_byte_array([0xde; 32]);

            let u0 = Arc::<ConstructNode>::unit(&ctx);
            let i1 = Arc::<ConstructNode>::injl(&u0);
            let i2 = Arc::<ConstructNode>::injr(&i1);
            let i3 = Arc::<ConstructNode>::injr(&i2);
            let i4 = Arc::<ConstructNode>::injl(&i3);
            let u5 = Arc::<ConstructNode>::unit(&ctx);
            let i6 = Arc::<ConstructNode>::injl(&u5);
            let i7 = Arc::<ConstructNode>::injr(&i6);
            let p8 = Arc::<ConstructNode>::pair(&i4, &i7).unwrap();
            let u9 = Arc::<ConstructNode>::unit(&ctx);
            let a10 = Arc::<ConstructNode>::assertr(cmr, &u9).unwrap();
            let u11 = Arc::<ConstructNode>::unit(&ctx);
            let a12 = Arc::<ConstructNode>::assertr(cmr, &u11).unwrap();
            let a13 = Arc::<ConstructNode>::assertl(&a12, cmr).unwrap();
            let c14 = Arc::<ConstructNode>::case(&a10, &a13).unwrap();
            let c15 = Arc::<ConstructNode>::comp(&p8, &c14).unwrap();

            let finalized: Arc<CommitNode> = c15.finalize_types().unwrap();
            let prog = finalized.to_vec_without_witness();
            // In #286 we are encoding correctly...
            assert_eq!(
                hex::DisplayHex::as_hex(&prog[..]).to_string(),
                "dc920a28812b6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f6f243090e00b10e00680",
            );

            let prog = BitIter::from(prog);
            let decode = CommitNode::decode::<_, crate::jet::Core>(prog).unwrap();

            // ...but then during decoding we read the program incorrectly and this assertion fails.
            assert_eq!(finalized, decode);
        });
    }

    #[test]
    fn regression_286_2() {
        // This one is smaller because it starts with a witness node which has a large type.
        // This example is easier to read but cannot be serialized as a complete program.
        // without providing the witness data, which limits its ability to share with the
        // other libraries.
        //
        // It also exhibits the bug earlier than the other one -- it *should* just fail to
        // typecheck and not be constructible. So we can't get an encoding of it.
        types::Context::with_context(|ctx| {
            let w0 = Arc::<ConstructNode>::witness(&ctx, None);
            let i1 = Arc::<ConstructNode>::iden(&ctx);
            let d2 = Arc::<ConstructNode>::drop_(&i1);
            let i3 = Arc::<ConstructNode>::iden(&ctx);
            let i4 = Arc::<ConstructNode>::iden(&ctx);
            let t5 = Arc::<ConstructNode>::take(&i4);
            let ca6 = Arc::<ConstructNode>::case(&i3, &t5).unwrap();
            let ca7 = Arc::<ConstructNode>::case(&d2, &ca6).unwrap();
            let c8 = Arc::<ConstructNode>::comp(&w0, &ca7).unwrap();
            let u9 = Arc::<ConstructNode>::unit(&ctx);
            let c10 = Arc::<ConstructNode>::comp(&c8, &u9).unwrap();

            // In #286 we incorrectly succeed finalizing the types, and then encode a bad program.
            let err = c10.finalize_types().unwrap_err();
            assert!(matches!(err, types::Error::OccursCheck { .. }));
        });
    }
}
