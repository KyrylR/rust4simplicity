// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::Tmr;
#[cfg(feature = "elements")]
use crate::jet::Jet;
#[cfg(feature = "elements")]
use crate::node::{CoreConstructible, WitnessConstructible};
#[cfg(feature = "elements")]
use crate::types::{self, Arrow, Error};
use crate::value::Word;

use super::{impl_cmr_common, impl_mr_ops, impl_mr_type};

impl_mr_type! {
    /// Commitment Merkle root
    ///
    /// A Merkle root that commits to a node's combinator and recursively its children.
    ///
    /// Importantly, witness data and right disconnect branches are _not_ included in the hash.
    /// This makes these elements malleable while preserving program identity (SegWit, delegation).
    ///
    /// Uniquely identifies a program's structure in terms of combinators at commitment time.
    pub struct Cmr([u8; 32]) from [Tmr];
}

impl_cmr_common!(Cmr);

impl Cmr {
    impl_mr_ops!(iv: witness => CMR_WITNESS_IV);
    impl_mr_ops!(un: disconnect => cmr_disconnect);

    pub fn const_word(word: &Word) -> Self {
        use crate::BitCollector;
        let (bytes, _) = word.as_value().iter_padded().collect_bits();
        Self(simplicity_core::codec::word_cmr(word.n() as u32, &bytes, 0).expect("valid word"))
    }
}

/// Wrapper around a CMR which allows it to be constructed with the
/// `*Constructible*` traits, allowing CMRs to be computed using the
/// same generic construction code that nodes are.
#[cfg(feature = "elements")]
pub struct ConstructibleCmr<'brand> {
    pub cmr: Cmr,
    pub arrow: Arrow<'brand>,
}

#[cfg(feature = "elements")]
impl<'brand> ConstructibleCmr<'brand> {
    fn new(cmr: Cmr, arrow: Arrow<'brand>) -> Self {
        Self { cmr, arrow }
    }
}

#[cfg(feature = "elements")]
macro_rules! impl_ccmr {
    (ctx: $($f:ident),*) => {
        $(fn $f(ctx: &types::Context<'brand>) -> Self { Self::new(Cmr::$f(), Arrow::$f(ctx)) })*
    };
    (un: $($f:ident => $c:ident),*) => {
        $(fn $f(x: &Self) -> Self { Self::new(Cmr::$c(x.cmr), Arrow::$f(&x.arrow)) })*
    };
    (bin: $($f:ident),*) => {
        $(fn $f(l: &Self, r: &Self) -> Result<Self, Error> {
            Ok(Self::new(Cmr::$f(l.cmr, r.cmr), Arrow::$f(&l.arrow, &r.arrow)?))
        })*
    };
}

#[cfg(feature = "elements")]
impl<'brand> CoreConstructible<'brand> for ConstructibleCmr<'brand> {
    impl_ccmr!(ctx: iden, unit);
    impl_ccmr!(un: injl => injl, injr => injr, take => take, drop_ => drop);
    impl_ccmr!(bin: comp, case, pair);

    fn assertl(l: &Self, r: Cmr) -> Result<Self, Error> {
        Ok(Self::new(Cmr::case(l.cmr, r), Arrow::assertl(&l.arrow)?))
    }
    fn assertr(l: Cmr, r: &Self) -> Result<Self, Error> {
        Ok(Self::new(Cmr::case(l, r.cmr), Arrow::assertr(&r.arrow)?))
    }
    fn fail(ctx: &types::Context<'brand>, entropy: crate::FailEntropy) -> Self {
        Self::new(Cmr::fail(entropy), Arrow::fail(ctx))
    }
    fn const_word(ctx: &types::Context<'brand>, word: Word) -> Self {
        Self::new(Cmr::const_word(&word), Arrow::const_word(ctx, &word))
    }
    fn jet(ctx: &types::Context<'brand>, jet: &dyn Jet) -> Self {
        Self::new(jet.cmr(), Arrow::jet(ctx, jet))
    }
    fn arrow(&self) -> &Arrow<'brand> {
        &self.arrow
    }
}

#[cfg(feature = "elements")]
impl<'brand, W> WitnessConstructible<'brand, W> for ConstructibleCmr<'brand> {
    fn witness(ctx: &types::Context<'brand>, _witness: W) -> Self {
        Self::new(Cmr::witness(), Arrow::witness(ctx))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::{ConstructNode, CoreConstructible};
    use crate::types;
    use simplicity_core::merkle as roots;
    use std::str::FromStr;
    use std::sync::Arc;

    const BIT_HEX: [&str; 2] = [
        "8881aff5160cc0c9f8ecead8b401fa97eef5fc60752e98d247561a4da6ce965e",
        "a0438b723648727b3f2d185fcd9569e022a4478eb25fdfa538eac59d817c311c",
    ];

    #[test]
    fn cmr_display_unit() {
        types::Context::with_context(|ctx| {
            let c = Arc::<ConstructNode>::unit(&ctx);
            let want = "c40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7";
            assert_eq!(c.cmr().to_string(), want);
            assert_eq!(format!("{:.8}", c.cmr()), "c40a1026");
            assert_eq!(Cmr::from_str(want), Ok(c.cmr()));
        });
    }

    #[test]
    fn fixed_const_word_cmr() {
        assert_eq!(
            Cmr::const_word(&Word::u1(0)),
            Cmr::from_str("a51cfd799d0bc368f48208032fc3881953f35aa7fd2b985cb237cbad143e30d2")
                .unwrap(),
        );
    }

    #[test]
    fn bit_cmr() {
        types::Context::with_context(|ctx| {
            let unit = Arc::<ConstructNode>::unit(&ctx);
            assert_eq!(
                Arc::<ConstructNode>::injl(&unit).cmr().to_string(),
                BIT_HEX[0]
            );
            assert_eq!(
                Arc::<ConstructNode>::injr(&unit).cmr().to_string(),
                BIT_HEX[1]
            );
        });
    }

    #[test]
    fn ivs() {
        super::super::check_ivs(
            "Commitment\x1f",
            &[
                (roots::CMR_UNIT_IV, "unit"),
                (roots::CMR_IDEN_IV, "iden"),
                (roots::CMR_INJL_IV, "injl"),
                (roots::CMR_INJR_IV, "injr"),
                (roots::CMR_TAKE_IV, "take"),
                (roots::CMR_DROP_IV, "drop"),
                (roots::CMR_COMP_IV, "comp"),
                (roots::CMR_CASE_IV, "case"),
                (roots::CMR_PAIR_IV, "pair"),
                (roots::CMR_DISCONNECT_IV, "disconnect"),
                (roots::CMR_WITNESS_IV, "witness"),
                (roots::CMR_FAIL_IV, "fail"),
            ],
        );
        super::super::check_ivs("", &[(roots::IDENTITY_IV, "Identity")]);
    }

    #[test]
    fn const_bits() {
        types::Context::with_context(|ctx| {
            let unit = Arc::<ConstructNode>::unit(&ctx);
            for (index, node) in [
                Arc::<ConstructNode>::injl(&unit),
                Arc::<ConstructNode>::injr(&unit),
            ]
            .into_iter()
            .enumerate()
            {
                assert_eq!(
                    Cmr::from_str(BIT_HEX[index]).unwrap(),
                    node.cmr(),
                    "mismatch on CMR for bit {index}"
                );
            }
        });
    }
}
