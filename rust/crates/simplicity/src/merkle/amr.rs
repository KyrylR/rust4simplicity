// SPDX-License-Identifier: MIT OR Apache-2.0

use simplicity_core::merkle as roots;

use super::{FailEntropy, compact_value, impl_mr_type};
use crate::{
    Cmr, Tmr, Value, Word,
    jet::Jet,
    types::{Final, FinalArrow},
};

impl_mr_type! {
    /// The annotated Merkle root identifies the typed program at redemption.
    ///
    /// Each node commits to its combinator, source and target types, witness data and child roots.
    pub struct Amr([u8; 32]) from [Cmr, Tmr];
}

macro_rules! amr_ops {
    (ty: $($name:ident => $hash:ident),*) => {$(
        pub fn $name(ty: &FinalArrow) -> Self {
            Self(roots::$hash(&tmr(&ty.source)))
        }
    )*};
    (sum: $($name:ident => $hash:ident),*) => {$(
        pub fn $name(ty: &FinalArrow, child: Self) -> Self {
            let (b, c) = ty.target.as_sum().expect("injection target is a sum");
            Self(roots::$hash(&tmr(&ty.source), &tmr(b), &tmr(c), &child.0))
        }
    )*};
    (prod: $($name:ident => $hash:ident),*) => {$(
        pub fn $name(ty: &FinalArrow, child: Self) -> Self {
            let (a, b) = ty.source.as_product().expect("projection source is a product");
            Self(roots::$hash(&tmr(a), &tmr(b), &tmr(&ty.target), &child.0))
        }
    )*};
    (case: $($name:ident => $hash:ident),*) => {$(
        pub fn $name(ty: &FinalArrow, left: Self, right: Self) -> Self {
            let (sum, c) = ty.source.as_product().expect("case source is a product");
            let (a, b) = sum.as_sum().expect("case selector is a sum");
            Self(roots::$hash(&tmr(a), &tmr(b), &tmr(c), &tmr(&ty.target), &left.0, &right.0))
        }
    )*};
}

impl Amr {
    amr_ops!(ty: iden => amr_iden, unit => amr_unit);
    amr_ops!(sum: injl => amr_injl, injr => amr_injr);
    amr_ops!(prod: take => amr_take, drop => amr_drop);
    amr_ops!(case: case => amr_case, assertl => amr_assertl, assertr => amr_assertr);

    pub fn comp(ty: &FinalArrow, left_arrow: &FinalArrow, left: Amr, right: Amr) -> Self {
        Self(roots::amr_comp(
            &tmr(&ty.source),
            &tmr(&left_arrow.target),
            &tmr(&ty.target),
            &left.0,
            &right.0,
        ))
    }

    pub fn pair(
        ty: &FinalArrow,
        left_arrow: &FinalArrow,
        right_arrow: &FinalArrow,
        left: Amr,
        right: Amr,
    ) -> Self {
        Self(roots::amr_pair(
            &tmr(&ty.source),
            &tmr(&left_arrow.target),
            &tmr(&right_arrow.target),
            &left.0,
            &right.0,
        ))
    }

    pub fn disconnect(ty: &FinalArrow, right_arrow: &FinalArrow, left: Amr, right: Amr) -> Self {
        let (b, d) = ty
            .target
            .as_product()
            .expect("disconnect target is a product");

        Self(roots::amr_disconnect(
            &tmr(&ty.source),
            &tmr(b),
            &tmr(&right_arrow.source),
            &tmr(d),
            &left.0,
            &right.0,
        ))
    }

    pub fn witness(ty: &FinalArrow, value: &Value) -> Self {
        Self(roots::amr_witness(
            &tmr(&ty.source),
            &tmr(&ty.target),
            &compact_value(value),
        ))
    }

    pub fn fail(entropy: FailEntropy) -> Self {
        let (a, b) = entropy.halves();
        Self(roots::amr_fail(a, b))
    }

    pub fn jet(jet: &dyn Jet) -> Self {
        Cmr::jet(jet).into()
    }

    pub fn const_word(word: &Word) -> Self {
        Cmr::const_word(word).into()
    }
}

fn tmr(ty: &Final) -> [u8; 32] {
    ty.tmr().to_byte_array()
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::{
        jet::Core,
        node::{ConstructNode, CoreConstructible as _},
        types,
    };

    #[test]
    fn fixed_amr_and_ivs() {
        types::Context::with_context(|ctx| {
            let node = Arc::<ConstructNode>::jet(&ctx, &Core::Verify)
                .finalize_types_non_program()
                .unwrap();

            assert_eq!(
                &node.amr().unwrap().to_string(),
                "cdca2a05e52cefa59dc7a5b0dae22098fb896e3913bfdd446b594e1f9250783e"
            );
        });

        super::super::check_ivs(
            "Annotated\x1f",
            &[
                (roots::AMR_IDEN_IV, "iden"),
                (roots::AMR_UNIT_IV, "unit"),
                (roots::AMR_INJL_IV, "injl"),
                (roots::AMR_INJR_IV, "injr"),
                (roots::AMR_TAKE_IV, "take"),
                (roots::AMR_DROP_IV, "drop"),
                (roots::AMR_COMP_IV, "comp"),
                (roots::AMR_CASE_IV, "case"),
                (roots::AMR_ASSERTL_IV, "assertl"),
                (roots::AMR_ASSERTR_IV, "assertr"),
                (roots::AMR_PAIR_IV, "pair"),
                (roots::AMR_DISCONNECT_IV, "disconnect"),
                (roots::AMR_WITNESS_IV, "witness"),
                (roots::AMR_FAIL_IV, "fail"),
            ],
        );
    }
}
