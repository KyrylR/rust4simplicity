// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::types::FinalArrow;
use crate::value::Word;
use crate::{Cmr, Tmr, Value};
use simplicity_core::merkle as roots;

use super::{compact_value, impl_cmr_common, impl_mr_ops, impl_mr_type};

impl_mr_type! {
    /// Identity Merkle Root
    ///
    /// A Merkle root that commits to a node's combinator, its witness data (if present),
    /// and recursively its children. Used as input to the [`Ihr`] type which is probably
    /// actually what you want.
    pub struct Imr([u8; 32]) from [Cmr];
}

impl_mr_type! {
    /// Identity Hash Root
    ///
    /// A Merkle root that commits to a node's [`Imr`] (which recursively commits to its
    /// childrens' [`Imr`]s) as well as its source and target types.
    ///
    /// Uniquely identifies a program's structure in terms of combinators at redemption time.
    pub struct Ihr([u8; 32]) from [Cmr, Tmr];
}

impl_cmr_common!(Imr);

impl Imr {
    impl_mr_ops!(bin: disconnect => imr_disconnect);

    pub fn witness(ty: &FinalArrow, value: &Value) -> Self {
        Self(roots::imr_witness(
            &compact_value(value),
            ty.target.tmr().as_byte_array(),
        ))
    }
    pub fn const_word(word: &Word) -> Self {
        Cmr::const_word(word).into()
    }
}

impl Ihr {
    pub fn from_imr(imr: Imr, ty: &FinalArrow) -> Self {
        Self(roots::ihr_finalize(
            &imr.0,
            ty.source.tmr().as_byte_array(),
            ty.target.tmr().as_byte_array(),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::roots;

    #[test]
    fn ivs() {
        super::super::check_ivs(
            "Commitment\x1f",
            &[
                (roots::CMR_IDEN_IV, "iden"),
                (roots::CMR_UNIT_IV, "unit"),
                (roots::CMR_INJL_IV, "injl"),
                (roots::CMR_INJR_IV, "injr"),
                (roots::CMR_TAKE_IV, "take"),
                (roots::CMR_DROP_IV, "drop"),
                (roots::CMR_COMP_IV, "comp"),
                (roots::CMR_CASE_IV, "case"),
                (roots::CMR_PAIR_IV, "pair"),
                (roots::CMR_FAIL_IV, "fail"),
            ],
        );
        super::super::check_ivs(
            "Identity\x1f",
            &[
                (roots::IMR_DISCONNECT_IV, "disconnect"),
                (roots::IMR_WITNESS_IV, "witness"),
            ],
        );
    }
}
