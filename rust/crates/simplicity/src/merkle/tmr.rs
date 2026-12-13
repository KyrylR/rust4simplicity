// SPDX-License-Identifier: MIT OR Apache-2.0

use simplicity_core::merkle as roots;

use super::{impl_mr_ops, impl_mr_type};

impl_mr_type! {
    /// The type Merkle root identifies a type by its tree of units, sums and products.
    pub struct Tmr([u8; 32]);
}

include!(concat!(env!("OUT_DIR"), "/type_roots.rs"));

impl Tmr {
    impl_mr_ops!(iv: unit => TMR_UNIT_IV);
    impl_mr_ops!(bin: sum => tmr_sum, product => tmr_prod);

    /// Compute a sum type root in a constant expression.
    pub const fn sum_unoptimized(left: Self, right: Self) -> Self {
        Self::combine(roots::TMR_SUM_IV, left, right)
    }

    /// Compute a product type root in a constant expression.
    pub const fn product_unoptimized(left: Self, right: Self) -> Self {
        Self::combine(roots::TMR_PROD_IV, left, right)
    }

    /// Return the root of the sum of unit and this type.
    pub fn successor(self) -> Self {
        Self::sum(Self::unit(), self)
    }

    const fn combine(iv: [u32; 8], left: Tmr, right: Tmr) -> Self {
        let state = hashes::sha256::Midstate::new(super::iv(iv), 64)
            .update_2x32_unoptimized(&left.0, &right.0);
        Self(state.to_parts().0)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::jet::Jet;
    use crate::types::{self, Final};

    #[test]
    fn tmr_vectors_and_tables() {
        super::super::check_ivs(
            "Type\x1f",
            &[
                (roots::TMR_UNIT_IV, "unit"),
                (roots::TMR_SUM_IV, "sum"),
                (roots::TMR_PROD_IV, "prod"),
            ],
        );

        const BIT: Tmr = Tmr::sum_unoptimized(Tmr::unit(), Tmr::unit());
        const PAIR: Tmr = Tmr::product_unoptimized(BIT, BIT);
        let bit = Tmr::sum(Tmr::unit(), Tmr::unit());
        let pair = Tmr::product(bit, bit);

        assert_eq!((bit, pair), (BIT, PAIR));
        assert_eq!([bit, pair], Tmr::TWO_TWO_N[..2]);

        types::Context::with_context(|ctx| {
            let tmrs: Vec<_> = types::Type::powers_of_two(&ctx, Tmr::TWO_TWO_N.len())
                .iter()
                .filter_map(types::Type::tmr)
                .collect();
            assert_eq!(tmrs, Tmr::TWO_TWO_N);
        });

        let mut fin = Final::two_two_n_fixed::<3>().successor();
        let mut tmr = Tmr::TWO_TWO_N[3].successor();
        assert_eq!(Tmr::BUFFER8_TWO_N_PLUS_ONE.len(), 16);

        for (n, expected) in Tmr::BUFFER8_TWO_N_PLUS_ONE.into_iter().enumerate() {
            if n > 0 {
                tmr = Tmr::product(Tmr::TWO_TWO_N[n + 3].successor(), tmr);
                fin = Final::product(Final::two_two_n(n + 3).unwrap().successor(), fin);
            }

            assert_eq!(fin.tmr(), tmr);
            assert_eq!(fin, Final::buffer8_two_n_plus_one(n).unwrap());
            assert_eq!(tmr, expected);

            if n == 5 {
                let ctx = Final::product(
                    Arc::clone(&fin),
                    Final::product(Final::two_two_n_fixed::<6>(), Final::two_two_n_fixed::<8>()),
                );
                assert_eq!(ctx, crate::jet::Core::Sha256Ctx8Init.target_ty().to_final());
                assert_eq!(ctx, Final::ctx8());
                assert_eq!(ctx.tmr(), Tmr::CTX8);
            }
        }
    }
}
