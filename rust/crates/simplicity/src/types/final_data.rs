// SPDX-License-Identifier: MIT OR Apache-2.0

//! Immutable types with cached Merkle roots and bit widths.

use std::sync::{Arc, OnceLock};
use std::{cmp, fmt};

use super::{TypeKind, fmt_type_dag};
use crate::Tmr;
use crate::dag::{Dag, drain_arc};

/// A finalized type tree that can be read without locking the inference context.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum CompleteBound {
    /// The unit type.
    Unit,
    /// A sum of two types.
    Sum(Arc<Final>, Arc<Final>),
    /// A product of two types.
    Product(Arc<Final>, Arc<Final>),
}

/// A complete Simplicity type produced by [`super::Type::finalize`].
#[derive(Clone)]
pub struct Final {
    bound: CompleteBound,
    bit_width: usize,
    has_padding: bool,
    // Skip products with one empty side until a sum or two nonempty factors remain.
    type_skip: Option<Arc<Self>>,
    tmr: Tmr,
}

macro_rules! final_words {
    ($($name:ident => $n:expr, $doc:literal;)*) => {$(
        #[doc = concat!("Return the precomputed type of ", $doc, " words.")]
        #[inline]
        pub fn $name() -> Arc<Self> {
            Self::nth_power_of_2($n)
        }
    )*};
}

impl Final {
    /// Create the unit type.
    pub fn unit() -> Arc<Self> {
        Arc::new(Final {
            bound: CompleteBound::Unit,
            type_skip: None,
            bit_width: 0,
            has_padding: false,
            tmr: Tmr::unit(),
        })
    }

    /// Computes the successor of the type (`1 + X`).
    pub fn successor(self: Arc<Self>) -> Arc<Self> {
        Self::sum(Self::unit(), self)
    }

    /// Create the type `2^(2^n)` for the given `n`.
    #[inline]
    pub fn two_two_n(n: usize) -> Result<Arc<Self>, TypeTooLargeError> {
        static TABLE: OnceLock<[Arc<Final>; Tmr::TWO_TWO_N.len()]> = OnceLock::new();
        precomputed_entry(
            &TABLE,
            || {
                let mut p = Final::sum(Final::unit(), Final::unit());
                core::array::from_fn(|i| {
                    if i > 0 {
                        p = Final::product(Arc::clone(&p), Arc::clone(&p));
                    }
                    Arc::clone(&p)
                })
            },
            "2^(2^n)",
            n,
        )
    }

    /// Create the type `2^(2^N)` for the compile-time constant `N` (`N < 32`).
    #[inline]
    pub fn two_two_n_fixed<const N: usize>() -> Arc<Self> {
        const { assert!(N < Tmr::TWO_TWO_N.len()) };
        Self::nth_power_of_2(N)
    }

    /// Create the type `(TWO^8)^<2^(n+1)` for the given `n`.
    #[inline]
    pub fn buffer8_two_n_plus_one(n: usize) -> Result<Arc<Self>, TypeTooLargeError> {
        static TABLE: OnceLock<[Arc<Final>; Tmr::BUFFER8_TWO_N_PLUS_ONE.len()]> = OnceLock::new();
        precomputed_entry(
            &TABLE,
            || {
                let mut b = Self::nth_power_of_2(3).successor();
                core::array::from_fn(|i| {
                    if i > 0 {
                        b = Final::product(Self::nth_power_of_2(i + 3).successor(), Arc::clone(&b));
                    }
                    Arc::clone(&b)
                })
            },
            "(TWO^8)^<2^(n+1)",
            n,
        )
    }

    /// Create the `Ctx8` type used by the SHA256 jets.
    pub fn ctx8() -> Arc<Self> {
        static CTX8: OnceLock<Arc<Final>> = OnceLock::new();
        Arc::clone(CTX8.get_or_init(|| {
            Final::product(
                Self::buffer8_two_n_plus_one(5).unwrap(),
                Final::product(Self::two_two_n_fixed::<6>(), Self::two_two_n_fixed::<8>()),
            )
        }))
    }

    final_words! {
        u1 => 0, "1-bit"; u2 => 1, "2-bit"; u4 => 2, "4-bit"; u8 => 3, "8-bit";
        u16 => 4, "16-bit"; u32 => 5, "32-bit"; u64 => 6, "64-bit"; u128 => 7, "128-bit";
        u256 => 8, "256-bit"; u512 => 9, "512-bit";
    }

    /// Create the sum of the given `left` and `right` types.
    pub fn sum(left: Arc<Self>, right: Arc<Self>) -> Arc<Self> {
        Arc::new(Final {
            tmr: Tmr::sum(left.tmr, right.tmr),
            bit_width: cmp::max(left.bit_width, right.bit_width).saturating_add(1),
            has_padding: left.has_padding || right.has_padding || left.bit_width != right.bit_width,
            bound: CompleteBound::Sum(left, right),
            type_skip: None,
        })
    }

    /// Create the product of the given `left` and `right` types.
    pub fn product(left: Arc<Self>, right: Arc<Self>) -> Arc<Self> {
        Arc::new(Final {
            tmr: Tmr::product(left.tmr, right.tmr),
            bit_width: left.bit_width.saturating_add(right.bit_width),
            has_padding: left.has_padding || right.has_padding,
            type_skip: match (left.is_empty(), right.is_empty()) {
                (true, false) => Some(Arc::clone(right.type_skip().unwrap_or(&right))),
                (false, true) => Some(Arc::clone(left.type_skip().unwrap_or(&left))),
                _ => None,
            },
            bound: CompleteBound::Product(left, right),
        })
    }

    /// Return the type Merkle root.
    pub fn tmr(&self) -> Tmr {
        self.tmr
    }

    /// Return the number of cells the Bit Machine reserves for this type.
    pub fn bit_width(&self) -> usize {
        self.bit_width
    }

    /// Whether the type's bit representation has any padding.
    pub fn has_padding(&self) -> bool {
        self.has_padding
    }

    /// Check if the type is a nested product of units.
    pub fn is_empty(&self) -> bool {
        self.bit_width == 0
    }

    /// Return the outermost type constructor and its children.
    pub fn bound(&self) -> &CompleteBound {
        &self.bound
    }

    /// Check if the type is a unit.
    pub fn is_unit(&self) -> bool {
        matches!(self.bound, CompleteBound::Unit)
    }

    /// Access the inner types of a sum type.
    pub fn as_sum(&self) -> Option<(&Arc<Self>, &Arc<Self>)> {
        match &self.bound {
            CompleteBound::Sum(l, r) => Some((l, r)),
            _ => None,
        }
    }

    /// Access the inner types of a product type.
    pub fn as_product(&self) -> Option<(&Arc<Self>, &Arc<Self>)> {
        match &self.bound {
            CompleteBound::Product(l, r) => Some((l, r)),
            _ => None,
        }
    }

    /// If the type is of the form `TWO^(2^n)`, then return `n` (`0 ≤ n < 32`).
    pub fn as_word(&self) -> Option<u8> {
        // The width identifies the only possible word type, and the root confirms its shape.
        let n = self.bit_width.checked_ilog2()? as usize;
        (Tmr::TWO_TWO_N.get(n)? == &self.tmr).then_some(n as u8)
    }

    /// Compute the padding of left values of the sum type `Self + Other`.
    pub fn pad_left(&self, other: &Self) -> usize {
        other.bit_width.saturating_sub(self.bit_width)
    }

    /// Compute the padding of right values of the sum type `Self + Other`.
    pub fn pad_right(&self, other: &Self) -> usize {
        self.bit_width.saturating_sub(other.bit_width)
    }

    pub(crate) fn type_skip(&self) -> Option<&Arc<Self>> {
        self.type_skip.as_ref()
    }

    pub(super) fn nth_power_of_2(n: usize) -> Arc<Self> {
        Self::two_two_n(n).expect("power of two out of range")
    }
}

impl Drop for Final {
    fn drop(&mut self) {
        drain_arc(self, |t| {
            t.type_skip = None;
            match std::mem::replace(&mut t.bound, CompleteBound::Unit) {
                CompleteBound::Sum(l, r) | CompleteBound::Product(l, r) => Dag::Binary(l, r),
                CompleteBound::Unit => Dag::Nullary,
            }
        });
    }
}

impl_ord_by!(Final, |a, b| eq: a.tmr == b.tmr, cmp: a.tmr.cmp(&b.tmr), hash: |s, h| s.tmr.hash(h));

impl fmt::Debug for Final {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "{{ tmr: {}, bit_width: {}, bound: {} }}",
            self.tmr, self.bit_width, self
        )
    }
}

impl fmt::Display for Final {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt_type_dag(DisplayType(self), false, f, |DisplayType(ty), f| {
            match (ty.as_word(), ty.bound()) {
                (Some(0), _) => f.write_str("2")?,
                (Some(n), _) => write!(f, "2^{}", 1u64 << n)?,
                (None, CompleteBound::Unit) => f.write_str("1")?,
                (None, CompleteBound::Sum(left, _)) if left.is_unit() => {
                    return Ok(TypeKind::Optional);
                }
                (None, CompleteBound::Sum(..)) => return Ok(TypeKind::Sum),
                (None, CompleteBound::Product(..)) => return Ok(TypeKind::Product),
            }
            Ok(TypeKind::Leaf)
        })
    }
}

impl_dag_like!(impl [] &'_ Final => Final {
    self => self;
    match &self.bound {
        CompleteBound::Unit => Dag::Nullary,
        CompleteBound::Sum(l, r) | CompleteBound::Product(l, r) => Dag::Binary(l, r),
    }
});

/// The requested word or buffer exceeds the precomputed size limit.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TypeTooLargeError {
    ty: &'static str,
    n: usize,
    maximum: usize,
}

impl fmt::Display for TypeTooLargeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "maximum n for {} is {}; got {}",
            self.ty, self.maximum, self.n
        )
    }
}

impl std::error::Error for TypeTooLargeError {}

// Treat words as leaves so the formatter never expands a large word into individual bits.
#[derive(Clone, Copy)]
struct DisplayType<'a>(&'a Final);

impl_dag_like!(impl ['a] DisplayType<'a> => Final {
    self => self.0;
    match self.0.as_word() {
        Some(_) => Dag::Nullary,
        None => self.0.as_dag_node().map(DisplayType),
    }
});

fn precomputed_entry<const N: usize>(
    cell: &'static OnceLock<[Arc<Final>; N]>,
    init: fn() -> [Arc<Final>; N],
    ty: &'static str,
    n: usize,
) -> Result<Arc<Final>, TypeTooLargeError> {
    if n >= N {
        return Err(TypeTooLargeError { ty, n, maximum: N });
    }
    Ok(Arc::clone(&cell.get_or_init(init)[n]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deep_drop_words_and_display() {
        assert_eq!(Final::unit().as_word(), None);
        assert_eq!(Final::product(Final::u1(), Final::unit()).as_word(), None);

        let bit = Final::u1();
        let mut ty = Arc::clone(&bit);
        for _ in 0..20_000 {
            ty = Final::product(Final::unit(), ty);
        }
        assert_eq!(ty.type_skip(), Some(&bit));
        drop(ty);

        for (i, fixed) in [
            Final::two_two_n_fixed::<0>(),
            Final::two_two_n_fixed::<1>(),
            Final::two_two_n_fixed::<2>(),
            Final::two_two_n_fixed::<3>(),
            Final::two_two_n_fixed::<4>(),
            Final::two_two_n_fixed::<5>(),
            Final::two_two_n_fixed::<6>(),
            Final::two_two_n_fixed::<7>(),
        ]
        .into_iter()
        .enumerate()
        {
            assert_eq!(fixed, Final::two_two_n(i).unwrap());
        }

        for (ty, expected) in [
            (Final::two_two_n_fixed::<31>(), "2^2147483648"),
            (Final::two_two_n_fixed::<10>(), "2^1024"),
            (
                Final::sum(Final::two_two_n_fixed::<5>(), Final::two_two_n(10).unwrap()),
                "2^32 + 2^1024",
            ),
            (
                Final::product(
                    Final::two_two_n_fixed::<5>(),
                    Final::two_two_n_fixed::<10>(),
                ),
                "2^32 × 2^1024",
            ),
            (Final::two_two_n_fixed::<0>(), "2"),
            (
                Final::sum(Final::unit(), Final::two_two_n_fixed::<2>()),
                "2^4?",
            ),
        ] {
            assert_eq!(ty.to_string(), expected);
        }
    }
}
