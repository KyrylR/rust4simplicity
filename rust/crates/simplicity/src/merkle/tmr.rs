// SPDX-License-Identifier: MIT OR Apache-2.0

use super::{impl_mr_ops, impl_mr_type};

impl_mr_type! {
    /// Type Merkle root
    ///
    /// A Merkle root that commits to a type's primitive (unit, sum, product)
    /// and recursively its sub-types.
    ///
    /// Uniquely identifies a type.
    pub struct Tmr([u8; 32]);
}

include!(concat!(env!("OUT_DIR"), "/type_roots.rs"));

impl Tmr {
    impl_mr_ops!(iv: unit => TMR_UNIT_IV);
    impl_mr_ops!(bin: sum => tmr_sum, product => tmr_prod);

    /// Compute a sum type root in a constant expression.
    pub const fn sum_unoptimized(tmr1: Tmr, tmr2: Tmr) -> Tmr {
        Self::combine(simplicity_core::merkle::TMR_SUM_IV, tmr1, tmr2)
    }

    /// Compute a product type root in a constant expression.
    pub const fn product_unoptimized(tmr1: Tmr, tmr2: Tmr) -> Tmr {
        Self::combine(simplicity_core::merkle::TMR_PROD_IV, tmr1, tmr2)
    }

    const fn combine(iv: [u32; 8], left: Tmr, right: Tmr) -> Self {
        let state = hashes::sha256::Midstate::new(super::iv(iv), 64)
            .update_2x32_unoptimized(&left.0, &right.0);
        Self(state.to_parts().0)
    }

    pub fn successor(self) -> Self {
        Self::sum(Self::unit(), self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jet::Jet;
    use crate::types::{self, Final};
    use simplicity_core::merkle as roots;
    use std::sync::Arc;

    #[test]
    fn ivs() {
        super::super::check_ivs(
            "Type\x1f",
            &[
                (roots::TMR_UNIT_IV, "unit"),
                (roots::TMR_SUM_IV, "sum"),
                (roots::TMR_PROD_IV, "prod"),
            ],
        );
    }

    #[test]
    fn const_powers_of_2() {
        let n = Tmr::TWO_TWO_N.len();
        types::Context::with_context(|ctx| {
            let tmrs: Vec<Tmr> = types::Type::powers_of_two(&ctx, n)
                .iter()
                .filter_map(types::Type::tmr)
                .collect();
            assert_eq!(tmrs, Tmr::TWO_TWO_N);
        });
    }

    #[test]
    fn direct_constructors() {
        const BIT: Tmr = Tmr::sum_unoptimized(Tmr::unit(), Tmr::unit());
        const PAIR: Tmr = Tmr::product_unoptimized(BIT, BIT);
        let unit = Tmr::unit();
        let bit = Tmr::sum(unit, unit);
        assert_eq!(bit, BIT);
        assert_eq!(bit, Tmr::TWO_TWO_N[0]);

        let dbit = Tmr::product(bit, bit);
        assert_eq!(dbit, PAIR);
        assert_eq!(dbit, Tmr::TWO_TWO_N[1]);
    }

    #[test]
    fn const_buffer8() {
        let two_8 = Final::two_two_n_fixed::<3>();
        let mut fin = Arc::clone(&two_8).successor();
        let mut tmr = Tmr::TWO_TWO_N[3].successor();

        assert_eq!(fin, Final::buffer8_two_n_plus_one(0).unwrap());
        assert_eq!(two_8.tmr(), Tmr::TWO_TWO_N[3]);
        assert_eq!(fin.tmr(), tmr);
        assert_eq!(tmr, Tmr::BUFFER8_TWO_N_PLUS_ONE[0]);

        assert_eq!(Tmr::BUFFER8_TWO_N_PLUS_ONE.len(), 16);
        for n in 1..Tmr::BUFFER8_TWO_N_PLUS_ONE.len() {
            tmr = Tmr::product(Tmr::TWO_TWO_N[n + 3].successor(), tmr);
            fin = Final::product(Final::two_two_n(n + 3).unwrap().successor(), fin);
            assert_eq!(fin.tmr(), tmr);
            assert_eq!(fin, Final::buffer8_two_n_plus_one(n).unwrap());
            assert_eq!(tmr, Tmr::BUFFER8_TWO_N_PLUS_ONE[n]);

            if n == 5 {
                let extra =
                    Final::product(Final::two_two_n_fixed::<6>(), Final::two_two_n_fixed::<8>());
                let ctx = Final::product(Arc::clone(&fin), extra);
                assert_eq!(ctx, crate::jet::Core::Sha256Ctx8Init.target_ty().to_final());
                assert_eq!(ctx, Final::ctx8());
                assert_eq!(ctx.tmr(), Tmr::CTX8);
            }
        }
    }
}
