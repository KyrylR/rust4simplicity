// SPDX-License-Identifier: MIT OR Apache-2.0

//! # Manual type specification

use crate::Tmr;
use crate::types::{self, Final, Type};
use std::sync::Arc;

/// Byte-based specification of a Simplicity type in Polish (prefix) notation:
/// `+` = sum, `*` = product, `1` = unit, `2`/`c`/`s`/`i`/`l`/`h` = 1/8/16/32/64/256-bit words.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TypeName(pub &'static [u8]);

impl PartialEq<Final> for TypeName {
    fn eq(&self, other: &Final) -> bool {
        self.tmr() == other.tmr()
    }
}

impl PartialEq<TypeName> for Final {
    fn eq(&self, other: &TypeName) -> bool {
        self.tmr() == other.tmr()
    }
}

impl TypeName {
    fn eval<T>(
        &self,
        unit: impl Fn() -> T,
        word: impl Fn(usize) -> T,
        sum: impl Fn(T, T) -> T,
        prod: impl Fn(T, T) -> T,
    ) -> T {
        let mut stack = Vec::with_capacity(16);
        for &c in self.0.iter().rev() {
            let val = match c {
                b'1' => unit(),
                b'2' => word(0),
                b'c' => word(3),
                b's' => word(4),
                b'i' => word(5),
                b'l' => word(6),
                b'h' => word(8),
                b'+' | b'*' => {
                    let l = stack.pop().expect("Illegal type name syntax!");
                    let r = stack.pop().expect("Illegal type name syntax!");
                    if c == b'+' { sum(l, r) } else { prod(l, r) }
                }
                _ => panic!("Illegal type name syntax!"),
            };
            stack.push(val);
        }
        assert_eq!(stack.len(), 1, "Illegal type name syntax!");
        stack.pop().unwrap()
    }

    /// Convert the type name into a type.
    pub fn to_type<'brand>(&self, ctx: &types::Context<'brand>) -> Type<'brand> {
        Type::complete(ctx, self.to_final())
    }

    /// Convert the type name into a finalized type.
    pub fn to_final(&self) -> Arc<Final> {
        self.eval(
            Final::unit,
            |n| Final::two_two_n(n).unwrap(),
            Final::sum,
            Final::product,
        )
    }

    /// Compute the TMR of the type name.
    pub fn tmr(&self) -> Tmr {
        self.eval(Tmr::unit, |n| Tmr::TWO_TWO_N[n], Tmr::sum, Tmr::product)
    }

    /// Convert the type name into a type's bitwidth.
    pub fn to_bit_width(&self) -> usize {
        self.eval(|| 0, |n| 1 << n, |l, r| 1 + l.max(r), |l, r| l + r)
    }
}

#[cfg(test)]
mod tests {
    use crate::jet::{Core, Jet};

    #[test]
    fn all_jet_tmrs() {
        for jet in &Core::ALL {
            let source_final = jet.source_ty().to_final();
            let target_final = jet.target_ty().to_final();

            assert_eq!(*source_final, jet.source_ty());
            assert_eq!(jet.source_ty(), *source_final);
            assert_eq!(source_final.tmr(), jet.source_ty().tmr());
            assert_eq!(source_final.bit_width(), jet.source_ty().to_bit_width());

            assert_eq!(*target_final, jet.target_ty());
            assert_eq!(jet.target_ty(), *target_final);
            assert_eq!(target_final.tmr(), jet.target_ty().tmr());
            assert_eq!(target_final.bit_width(), jet.target_ty().to_bit_width());
        }
    }
}
