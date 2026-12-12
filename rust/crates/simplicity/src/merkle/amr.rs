// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::jet::Jet;
use crate::merkle::compact_value;
use crate::types::{Final, FinalArrow};
use crate::value::Word;
use crate::{Cmr, Tmr, Value};
use simplicity_core::merkle as roots;

use super::{FailEntropy, impl_mr_type};

impl_mr_type! {
    /// Annotated Merkle root
    ///
    /// A Merkle root that commits to a node's combinator, its source and target type,
    /// its witness data (if present), and recursively its children.
    ///
    /// Uniquely identifies a program's structure in terms of types at redemption time.
    pub struct Amr([u8; 32]) from [Cmr, Tmr];
}

type Hash4 = fn(&[u8; 32], &[u8; 32], &[u8; 32], &[u8; 32]) -> [u8; 32];
type Hash6 = fn(&[u8; 32], &[u8; 32], &[u8; 32], &[u8; 32], &[u8; 32], &[u8; 32]) -> [u8; 32];

fn tmr(ty: &Final) -> [u8; 32] {
    ty.tmr().to_byte_array()
}

fn unary_sum(ty: &FinalArrow, child: Amr, f: Hash4) -> Amr {
    let (b, c) = ty.target.as_sum().unwrap();
    Amr(f(&tmr(&ty.source), &tmr(b), &tmr(c), &child.0))
}

fn unary_prod(ty: &FinalArrow, child: Amr, f: Hash4) -> Amr {
    let (a, b) = ty.source.as_product().unwrap();
    Amr(f(&tmr(a), &tmr(b), &tmr(&ty.target), &child.0))
}

fn case_like(ty: &FinalArrow, left: Amr, right: Amr, f: Hash6) -> Amr {
    let (sum, c) = ty.source.as_product().unwrap();
    let (a, b) = sum.as_sum().unwrap();
    Amr(f(
        &tmr(a),
        &tmr(b),
        &tmr(c),
        &tmr(&ty.target),
        &left.0,
        &right.0,
    ))
}

macro_rules! amr_ops {
    (ty: $($f:ident => $r:ident),*) => {
        $(pub fn $f(ty: &FinalArrow) -> Self { Self(roots::$r(&tmr(&ty.source))) })*
    };
    (sum: $($f:ident => $r:ident),*) => {
        $(pub fn $f(ty: &FinalArrow, child: Self) -> Self { unary_sum(ty, child, roots::$r) })*
    };
    (prod: $($f:ident => $r:ident),*) => {
        $(pub fn $f(ty: &FinalArrow, child: Self) -> Self { unary_prod(ty, child, roots::$r) })*
    };
    (case: $($f:ident => $r:ident),*) => {
        $(pub fn $f(ty: &FinalArrow, left: Self, right: Self) -> Self { case_like(ty, left, right, roots::$r) })*
    };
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
        let (b, d) = ty.target.as_product().unwrap();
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

#[cfg(test)]
mod tests {
    use super::roots;
    use crate::jet::Core;
    use crate::node::{ConstructNode, CoreConstructible as _};
    use crate::types;
    use std::sync::Arc;

    #[test]
    fn fixed_amr() {
        types::Context::with_context(|ctx| {
            let node = Arc::<ConstructNode>::jet(&ctx, &Core::Verify)
                .finalize_types_non_program()
                .unwrap();
            assert_eq!(
                &node.amr().unwrap().to_string(),
                "cdca2a05e52cefa59dc7a5b0dae22098fb896e3913bfdd446b594e1f9250783e"
            );
        });
    }

    #[test]
    fn ivs() {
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
