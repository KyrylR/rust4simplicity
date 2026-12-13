// SPDX-License-Identifier: MIT OR Apache-2.0

use simplicity_core::merkle as roots;

use super::{compact_value, impl_cmr_common, impl_mr_ops, impl_mr_type};
use crate::{Cmr, Tmr, Value, Word, types::FinalArrow};

impl_mr_type! {
    /// The identity Merkle root commits to a node's combinator, witness data and child roots.
    ///
    /// Use [`Ihr::from_imr`] to bind this root to the node's types.
    pub struct Imr([u8; 32]) from [Cmr];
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

impl_mr_type! {
    /// The identity hash root binds the [`Imr`] to the source and target types.
    ///
    /// It identifies the program at redemption time.
    pub struct Ihr([u8; 32]) from [Cmr, Tmr];
}

impl Ihr {
    /// Finalize the identity hash with both ends of the node's arrow.
    pub fn from_imr(imr: Imr, ty: &FinalArrow) -> Self {
        Self(roots::ihr_finalize(
            imr.as_byte_array(),
            ty.source.tmr().as_byte_array(),
            ty.target.tmr().as_byte_array(),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ivs() {
        super::super::check_ivs(
            "Identity\x1f",
            &[
                (roots::IMR_DISCONNECT_IV, "disconnect"),
                (roots::IMR_WITNESS_IV, "witness"),
            ],
        );
    }
}
