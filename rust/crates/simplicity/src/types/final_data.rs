// SPDX-License-Identifier: MIT OR Apache-2.0

//! Finalized (Complete) Type Data

use crate::Tmr;
use crate::dag::{Dag, DagLike, NoSharing};

use std::sync::{Arc, OnceLock};
use std::{cmp, fmt, hash};

/// A finalized type bound, whose tree is accessible without any mutex locking
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum CompleteBound {
    /// The unit type
    Unit,
    /// A sum of two other types
    Sum(Arc<Final>, Arc<Final>),
    /// A product of two other types
    Product(Arc<Final>, Arc<Final>),
}

/// Data related to a finalized type, which can be extracted from a [`super::Type`]
/// if (and only if) it is finalized.
#[derive(Clone)]
pub struct Final {
    bound: CompleteBound,
    bit_width: usize,
    has_padding: bool,
    // First productive fork or sum below products with one empty side.
    type_skip: Option<Arc<Self>>,
    tmr: Tmr,
}

impl Drop for Final {
    fn drop(&mut self) {
        fn detach(t: &mut Final, stack: &mut Vec<Arc<Final>>) {
            // The shortcut is still owned through the bound.
            t.type_skip = None;
            if let CompleteBound::Sum(l, r) | CompleteBound::Product(l, r) =
                std::mem::replace(&mut t.bound, CompleteBound::Unit)
            {
                stack.extend([l, r]);
            }
        }
        let mut stack = Vec::new();
        detach(self, &mut stack);
        while let Some(child) = stack.pop() {
            if let Some(mut t) = Arc::into_inner(child) {
                detach(&mut t, &mut stack);
            }
        }
    }
}

impl PartialEq for Final {
    fn eq(&self, other: &Self) -> bool {
        self.tmr == other.tmr
    }
}
impl Eq for Final {}
impl PartialOrd for Final {
    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Final {
    fn cmp(&self, other: &Self) -> cmp::Ordering {
        self.tmr.cmp(&other.tmr)
    }
}
impl hash::Hash for Final {
    fn hash<H: hash::Hasher>(&self, hasher: &mut H) {
        self.tmr.hash(hasher)
    }
}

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
        let mut skipping = None;
        for data in self.verbose_pre_order_iter::<NoSharing>(None) {
            if let Some(skip) = skipping {
                if data.is_complete && data.node.tmr == skip {
                    skipping = None;
                }
                continue;
            }
            if let Some(n) = data.node.as_word() {
                if n == 0 {
                    f.write_str("2")?;
                } else {
                    write!(f, "2^{}", 1u64 << n)?;
                }
                skipping = Some(data.node.tmr);
                continue;
            }
            match (&data.node.bound, data.n_children_yielded) {
                (CompleteBound::Unit, _) => f.write_str("1")?,
                (CompleteBound::Sum(l, _), 0) if l.is_unit() => skipping = Some(Tmr::unit()),
                (CompleteBound::Sum(l, _), 1) if l.is_unit() => {}
                (CompleteBound::Sum(l, _), 2) if l.is_unit() => f.write_str("?")?,
                (CompleteBound::Sum(..) | CompleteBound::Product(..), 0) if data.index > 0 => {
                    f.write_str("(")?;
                }
                (CompleteBound::Sum(..) | CompleteBound::Product(..), 2) if data.index > 0 => {
                    f.write_str(")")?;
                }
                (CompleteBound::Sum(..), 1) => f.write_str(" + ")?,
                (CompleteBound::Product(..), 1) => f.write_str(" × ")?,
                _ => {}
            }
        }
        Ok(())
    }
}

impl DagLike for &'_ Final {
    type Node = Final;
    fn data(&self) -> &Final {
        self
    }
    fn as_dag_node(&self) -> Dag<Self> {
        match &self.bound {
            CompleteBound::Unit => Dag::Nullary,
            CompleteBound::Sum(l, r) | CompleteBound::Product(l, r) => Dag::Binary(l, r),
        }
    }
}

macro_rules! final_words {
    ($($name:ident => $n:expr, $doc:literal;)*) => {$(
        #[doc = concat!("Create the type of ", $doc, " words.\n\nThe type is precomputed and fast to access.")]
        #[inline]
        pub fn $name() -> Arc<Self> { Self::nth_power_of_2($n) }
    )*};
}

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

impl Final {
    pub(super) fn nth_power_of_2(n: usize) -> Arc<Self> {
        Self::two_two_n(n).expect("power of two out of range")
    }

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

    pub(crate) fn type_skip(&self) -> Option<&Arc<Self>> {
        self.type_skip.as_ref()
    }

    /// Accessor for the TMR
    pub fn tmr(&self) -> Tmr {
        self.tmr
    }
    /// Accessor for the Bit Machine bit-width of the type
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
    /// Accessor for the type bound
    pub fn bound(&self) -> &CompleteBound {
        &self.bound
    }
    /// Check if the type is a unit.
    pub fn is_unit(&self) -> bool {
        self.bound == CompleteBound::Unit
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
        Tmr::TWO_TWO_N
            .iter()
            .position(|&tmr| self.tmr == tmr)
            .map(|n| n as u8)
    }
    /// Compute the padding of left values of the sum type `Self + Other`.
    pub fn pad_left(&self, other: &Self) -> usize {
        other.bit_width.saturating_sub(self.bit_width)
    }
    /// Compute the padding of right values of the sum type `Self + Other`.
    pub fn pad_right(&self, other: &Self) -> usize {
        self.bit_width.saturating_sub(other.bit_width)
    }
}

/// Attempted to produce a `(TWO^8)^(2^(n+1))` type exceeding the maximum size.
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deep_product_drop() {
        let bit = Final::u1();
        let mut ty = Arc::clone(&bit);
        for _ in 0..20_000 {
            ty = Final::product(Final::unit(), ty);
        }
        assert_eq!(ty.type_skip(), Some(&bit));
        drop(ty);
    }

    #[test]
    fn two_two_n_consistent() {
        // This test probably does not need to be exhaustive.
        assert_eq!(Final::two_two_n_fixed::<0>(), Final::two_two_n(0).unwrap());
        assert_eq!(Final::two_two_n_fixed::<1>(), Final::two_two_n(1).unwrap());
        assert_eq!(Final::two_two_n_fixed::<2>(), Final::two_two_n(2).unwrap());
        assert_eq!(Final::two_two_n_fixed::<3>(), Final::two_two_n(3).unwrap());
        assert_eq!(Final::two_two_n_fixed::<4>(), Final::two_two_n(4).unwrap());
        assert_eq!(Final::two_two_n_fixed::<5>(), Final::two_two_n(5).unwrap());
        assert_eq!(Final::two_two_n_fixed::<6>(), Final::two_two_n(6).unwrap());
        assert_eq!(Final::two_two_n_fixed::<7>(), Final::two_two_n(7).unwrap());
    }

    #[test]
    fn final_stringify() {
        let ty1 = Final::two_two_n_fixed::<10>();
        assert_eq!(ty1.to_string(), "2^1024");

        let sum = Final::sum(Final::two_two_n_fixed::<5>(), Final::two_two_n(10).unwrap());
        assert_eq!(sum.to_string(), "2^32 + 2^1024");

        let prod = Final::product(
            Final::two_two_n_fixed::<5>(),
            Final::two_two_n_fixed::<10>(),
        );
        assert_eq!(prod.to_string(), "2^32 × 2^1024");

        let ty1 = Final::two_two_n_fixed::<0>();
        assert_eq!(ty1.to_string(), "2");

        let ty1 = Final::sum(Final::unit(), Final::two_two_n_fixed::<2>());
        assert_eq!(ty1.to_string(), "2^4?");
    }
}
