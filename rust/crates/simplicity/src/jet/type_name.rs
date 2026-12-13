// SPDX-License-Identifier: MIT OR Apache-2.0

//! Prefix notation for jet source and target types.

use std::sync::Arc;

use crate::Tmr;
use crate::types::{self, Final, Type};

/// A Simplicity type in prefix notation.
///
/// `+` denotes a sum, `*` a product and `1` the unit type.
/// `2`, `c`, `s`, `i`, `l` and `h` denote words of 1, 8, 16, 32, 64 and 256 bits respectively.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TypeName(pub &'static [u8]);

impl TypeName {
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

    /// Compute the bit width without constructing a type tree.
    pub fn to_bit_width(&self) -> usize {
        self.eval(|| 0, |n| 1 << n, |l, r| 1 + l.max(r), |l, r| l + r)
    }

    fn eval<T>(
        &self,
        unit: impl Fn() -> T,
        word: impl Fn(usize) -> T,
        sum: impl Fn(T, T) -> T,
        prod: impl Fn(T, T) -> T,
    ) -> T {
        const INVALID: &str = "Illegal type name syntax!";

        fn combine<T>(stack: &mut Vec<T>, op: &impl Fn(T, T) -> T) -> T {
            let left = stack.pop().expect(INVALID);
            let right = stack.pop().expect(INVALID);
            op(left, right)
        }

        // Reading prefix notation backwards puts the left operand on top of the stack.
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
                b'+' => combine(&mut stack, &sum),
                b'*' => combine(&mut stack, &prod),
                _ => panic!("{INVALID}"),
            };
            stack.push(val);
        }

        assert_eq!(stack.len(), 1, "{INVALID}");
        stack.pop().unwrap()
    }
}

impl PartialEq<Final> for TypeName {
    fn eq(&self, other: &Final) -> bool {
        self.tmr() == other.tmr()
    }
}

impl PartialEq<TypeName> for Final {
    fn eq(&self, other: &TypeName) -> bool {
        other == self
    }
}

#[cfg(test)]
mod tests {
    use crate::jet::{Core, Jet};

    #[test]
    fn all_jet_tmrs() {
        for jet in &Core::ALL {
            for tn in [jet.source_ty(), jet.target_ty()] {
                let fin = tn.to_final();

                assert_eq!(*fin, tn);
                assert_eq!(tn, *fin);
                assert_eq!((fin.tmr(), fin.bit_width()), (tn.tmr(), tn.to_bit_width()));
            }
        }
    }
}
