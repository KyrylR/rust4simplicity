//! Zero-allocation arena of finalized Simplicity types, matching `Final` in
//! `rust-simplicity/src/types/final_data.rs` (bit width and TMR).
//!
//! A type arena is a caller-owned pair of slices `tys` and `tmrs` plus a
//! length `len`: entry `i < len` is a node whose children are earlier entries,
//! so the arena is a topologically ordered DAG, and `tmrs[i]` is its TMR. The
//! `ty_push_*` functions append one node; on error they leave `len` and the
//! live prefix `[0, len)` unchanged.
//!
//! Bit widths are those of the Bit Machine ([`MAX_CELLS`] bounds every
//! width): `|1| = 0`, `|A + B| = 1 + max(|A|, |B|)`, and `|A × B| = |A| + |B|`.
//!
//! Every function is written for Hax/Charon/Aeneas extraction and binary-level
//! verification: every slice index is guarded immediately before access, and
//! there are no iterators, closures, recursion, `?`, `unwrap`, or heap
//! allocation.

#![forbid(unsafe_code)]
#![allow(
    clippy::question_mark,
    reason = "explicit `match` keeps extraction free of `Try`/`FromResidual` calls"
)]

use crate::merkle::{tmr_prod, tmr_sum, tmr_unit};

/// [`TyEntry::tag`] of the unit type `1`.
pub const TY_UNIT: u32 = 0;
/// [`TyEntry::tag`] of a sum type `A + B`.
pub const TY_SUM: u32 = 1;
/// [`TyEntry::tag`] of a product type `A × B`.
pub const TY_PROD: u32 = 2;

/// Maximum Bit Machine cell count, and so the maximum bit width of any type:
/// `2 * 1024 * 1024 * 1024 - 1`, `MAX_CELLS` in
/// `rust-simplicity/src/bit_machine/limits.rs`.
pub const MAX_CELLS: u32 = 0x7fff_ffff;

/// One node of a type arena.
// `Debug` formats through `dyn Debug`, which Aeneas cannot translate, so it is
// left out of extraction (`cargo hax` builds with `--cfg hax`).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(hax), derive(Debug))]
#[repr(C)]
pub struct TyEntry {
    /// [`TY_UNIT`], [`TY_SUM`], or [`TY_PROD`].
    pub tag: u32,
    /// Arena index of `A` in `A + B` or `A × B`; `0` for `1`.
    pub left: u32,
    /// Arena index of `B` in `A + B` or `A × B`; `0` for `1`.
    pub right: u32,
    /// Bit Machine width of the type, at most [`MAX_CELLS`].
    pub bit_width: u32,
}

/// Type arena errors.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(hax), derive(Debug))]
#[repr(u8)]
pub enum TyError {
    /// `len` exceeds the arena slice, or a queried index is not below `len`.
    OutOfBounds = 1,
    /// A queried entry has a tag other than [`TY_UNIT`], [`TY_SUM`], [`TY_PROD`].
    InvalidTag = 2,
    /// A child index is not below `len`.
    InvalidChild = 3,
    /// A bit width would exceed [`MAX_CELLS`].
    BitWidthOverflow = 4,
    /// A padding query names an entry that is not a sum.
    NotSum = 5,
    /// `tys` or `tmrs` has no free slot at `len`, or `len` does not fit a `u32`.
    CapacityExceeded = 6,
}

/// The larger of `a` and `b`.
fn max(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}

/// `tys[idx]` if `idx < len <= tys.len()`; `OutOfBounds` if `len > tys.len()`,
/// otherwise `err` if `idx >= len`.
fn get(tys: &[TyEntry], len: usize, idx: u32, err: TyError) -> Result<TyEntry, TyError> {
    let i = idx as usize;
    if len > tys.len() {
        return Err(TyError::OutOfBounds);
    }
    if i >= len {
        return Err(err);
    }
    if i >= tys.len() {
        return Err(TyError::OutOfBounds);
    }
    Ok(tys[i])
}

/// Bit widths of children `left` and `right` of a new node over `tys[..len]`.
fn child_widths(tys: &[TyEntry], len: usize, left: u32, right: u32) -> Result<(u32, u32), TyError> {
    let l = match get(tys, len, left, TyError::InvalidChild) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    let r = match get(tys, len, right, TyError::InvalidChild) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    Ok((l.bit_width, r.bit_width))
}

/// Stores `entry` and `tmr` at slot `*len` and returns its index.
fn store(
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    entry: TyEntry,
    tmr: [u8; 32],
) -> Result<u32, TyError> {
    let i = *len;
    if i >= tys.len() || i >= tmrs.len() || i > u32::MAX as usize {
        return Err(TyError::CapacityExceeded);
    }
    tys[i] = entry;
    tmrs[i] = tmr;
    *len = i + 1;
    Ok(i as u32)
}

/// Entry of the unit type `1`.
#[must_use]
pub fn ty_unit_entry() -> TyEntry {
    TyEntry {
        tag: TY_UNIT,
        left: 0,
        right: 0,
        bit_width: 0,
    }
}

/// Entry of the sum `tys[left] + tys[right]`, over the arena `tys[..len]`.
pub fn ty_sum_entry(
    tys: &[TyEntry],
    len: usize,
    left: u32,
    right: u32,
) -> Result<TyEntry, TyError> {
    let (lw, rw) = match child_widths(tys, len, left, right) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let bit_width = match max(lw, rw).checked_add(1) {
        Some(w) => w,
        None => return Err(TyError::BitWidthOverflow),
    };
    if bit_width > MAX_CELLS {
        return Err(TyError::BitWidthOverflow);
    }
    Ok(TyEntry {
        tag: TY_SUM,
        left,
        right,
        bit_width,
    })
}

/// Entry of the product `tys[left] × tys[right]`, over the arena `tys[..len]`.
pub fn ty_prod_entry(
    tys: &[TyEntry],
    len: usize,
    left: u32,
    right: u32,
) -> Result<TyEntry, TyError> {
    let (lw, rw) = match child_widths(tys, len, left, right) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let bit_width = match lw.checked_add(rw) {
        Some(w) => w,
        None => return Err(TyError::BitWidthOverflow),
    };
    if bit_width > MAX_CELLS {
        return Err(TyError::BitWidthOverflow);
    }
    Ok(TyEntry {
        tag: TY_PROD,
        left,
        right,
        bit_width,
    })
}

/// Appends `1` and returns its index.
pub fn ty_push_unit(
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
) -> Result<u32, TyError> {
    store(tys, tmrs, len, ty_unit_entry(), tmr_unit())
}

/// Appends a validated sum or product `entry` with the TMR of its children.
fn push_node(
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    entry: TyEntry,
) -> Result<u32, TyError> {
    let l = entry.left as usize;
    let r = entry.right as usize;
    if l >= tmrs.len() || r >= tmrs.len() {
        return Err(TyError::CapacityExceeded);
    }
    let tmr = if entry.tag == TY_SUM {
        tmr_sum(&tmrs[l], &tmrs[r])
    } else {
        tmr_prod(&tmrs[l], &tmrs[r])
    };
    store(tys, tmrs, len, entry, tmr)
}

/// Appends `tys[left] + tys[right]` and returns its index.
pub fn ty_push_sum(
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    left: u32,
    right: u32,
) -> Result<u32, TyError> {
    match ty_sum_entry(tys, *len, left, right) {
        Ok(e) => push_node(tys, tmrs, len, e),
        Err(e) => Err(e),
    }
}

/// Appends `tys[left] × tys[right]` and returns its index.
pub fn ty_push_prod(
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    left: u32,
    right: u32,
) -> Result<u32, TyError> {
    match ty_prod_entry(tys, *len, left, right) {
        Ok(e) => push_node(tys, tmrs, len, e),
        Err(e) => Err(e),
    }
}

/// Bit width of `tys[idx]`.
pub fn ty_bit_width(tys: &[TyEntry], len: usize, idx: u32) -> Result<u32, TyError> {
    match get(tys, len, idx, TyError::OutOfBounds) {
        Ok(e) if e.tag > TY_PROD => Err(TyError::InvalidTag),
        Ok(e) => Ok(e.bit_width),
        Err(e) => Err(e),
    }
}

/// Bit widths `(|A|, |B|)` of the sum `tys[sum_idx] = A + B`.
fn sum_widths(tys: &[TyEntry], len: usize, sum_idx: u32) -> Result<(u32, u32), TyError> {
    let e = match get(tys, len, sum_idx, TyError::OutOfBounds) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    if e.tag > TY_PROD {
        return Err(TyError::InvalidTag);
    }
    if e.tag != TY_SUM {
        return Err(TyError::NotSum);
    }
    child_widths(tys, len, e.left, e.right)
}

/// Padding before a left injection into `tys[sum_idx] = A + B`:
/// `max(|A|, |B|) - |A|`.
pub fn ty_pad_left(tys: &[TyEntry], len: usize, sum_idx: u32) -> Result<u32, TyError> {
    match sum_widths(tys, len, sum_idx) {
        Ok((lw, rw)) => Ok(max(lw, rw) - lw),
        Err(e) => Err(e),
    }
}

/// Padding before a right injection into `tys[sum_idx] = A + B`:
/// `max(|A|, |B|) - |B|`.
pub fn ty_pad_right(tys: &[TyEntry], len: usize, sum_idx: u32) -> Result<u32, TyError> {
    match sum_widths(tys, len, sum_idx) {
        Ok((lw, rw)) => Ok(max(lw, rw) - rw),
        Err(e) => Err(e),
    }
}

/// Appends the word type `2^(2^n)` (`TWO_TWO_N[n]` in `rust-simplicity`) as
/// `n + 2` new entries and returns the index of the last one.
pub fn ty_push_word(
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    n: u32,
) -> Result<u32, TyError> {
    let start = *len;
    let unit = match ty_push_unit(tys, tmrs, len) {
        Ok(i) => i,
        Err(e) => return Err(e),
    };
    let mut cur = match ty_push_sum(tys, tmrs, len, unit, unit) {
        Ok(i) => i,
        Err(e) => {
            *len = start;
            return Err(e);
        }
    };
    let mut i = 0;
    while i < n {
        cur = match ty_push_prod(tys, tmrs, len, cur, cur) {
            Ok(c) => c,
            Err(e) => {
                *len = start;
                return Err(e);
            }
        };
        i += 1;
    }
    Ok(cur)
}

#[cfg(test)]
mod tests {
    use super::*;

    const CAP: usize = 256;

    struct Arena {
        tys: [TyEntry; CAP],
        tmrs: [[u8; 32]; CAP],
        len: usize,
    }

    impl Arena {
        fn new() -> Self {
            Arena {
                tys: [ty_unit_entry(); CAP],
                tmrs: [[0; 32]; CAP],
                len: 0,
            }
        }
        fn unit(&mut self) -> u32 {
            ty_push_unit(&mut self.tys, &mut self.tmrs, &mut self.len).unwrap()
        }
        fn sum(&mut self, l: u32, r: u32) -> u32 {
            ty_push_sum(&mut self.tys, &mut self.tmrs, &mut self.len, l, r).unwrap()
        }
        fn prod(&mut self, l: u32, r: u32) -> u32 {
            ty_push_prod(&mut self.tys, &mut self.tmrs, &mut self.len, l, r).unwrap()
        }
        fn word(&mut self, n: u32) -> u32 {
            ty_push_word(&mut self.tys, &mut self.tmrs, &mut self.len, n).unwrap()
        }
        fn width(&self, i: u32) -> u32 {
            ty_bit_width(&self.tys, self.len, i).unwrap()
        }
        fn tmr(&self, i: u32) -> [u8; 32] {
            self.tmrs[i as usize]
        }
    }

    fn hex32(s: &str) -> [u8; 32] {
        assert_eq!(s.len(), 64);
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
        }
        out
    }

    /// `Tmr::TWO_TWO_N` in `rust-simplicity`.
    const TWO_TWO_N: [&str; 9] = [
        "885a22de3edb3f40db0609c24023303fec6787be4d4921e45ee9d983acb5d89d",
        "5522ba1c92894df25723cfeb5af259f4c55a5cfc8200d59bad0964997f9b2b04",
        "fa28ba9f0f07b4fae4dd8623614112ff3bafabe29c415d2e0c1ed3c4135128e0",
        "d343e4d5faa4cea44bb711ef4b1b96b7e0fb26cfa85a960439ba8458c0b6c5c3",
        "628c361f09cb2e5baad9c6b726a9fa95d1da67797ee24ccf01410c9793399500",
        "b1a9f9687833dc44bc8f17d3cbc255b7aa499a78fec85cc98a0c335c86ed26e9",
        "fd75bcd8cb55a5e424e09288ac8eb42942534ec1099b72bece0ea2c5479bf3e7",
        "e394d2a0516d738d6e0459b91bb0dd471d0daa779671a5313b62140ec70a226e",
        "e4c4728d876749bebe4d6297dfadd42ce26844500d96c5e9146157508eb9098f",
    ];

    #[test]
    fn word_widths_and_tmrs() {
        let mut a = Arena::new();
        let unit = a.unit();
        assert_eq!((unit, a.width(unit)), (0, 0));
        assert_eq!(a.tmr(unit), tmr_unit());
        for (n, want) in (0u32..).zip(TWO_TWO_N) {
            let start = a.len;
            let w = a.word(n);
            assert_eq!(a.len, start + n as usize + 2, "2^(2^{n}) entry count");
            assert_eq!(w as usize, a.len - 1);
            assert_eq!(a.width(w), 1 << n, "2^(2^{n}) bit width");
            assert_eq!(a.tmr(w), hex32(want), "2^(2^{n}) TMR");
        }
    }

    /// `Tmr::CTX8`: `(2^8)^<64 × (2^64 × 2^256)`, where
    /// `(2^8)^<64 = S(2^256) × (S(2^128) × ... × S(2^8))` and `S X = 1 + X`.
    #[test]
    fn ctx8_tmr() {
        let mut a = Arena::new();
        let unit = a.unit();
        let mut buf = a.word(3);
        buf = a.sum(unit, buf);
        for n in 4..=8 {
            let w = a.word(n);
            let s = a.sum(unit, w);
            buf = a.prod(s, buf);
        }
        let w6 = a.word(6);
        let w8 = a.word(8);
        let tail = a.prod(w6, w8);
        let ctx8 = a.prod(buf, tail);
        assert_eq!(
            a.tmr(ctx8),
            hex32("8d5ce5f6ebfc7061e79116bdf66fb4e4c6ca32a01cda48f6edc10aeefd310e8c")
        );
        assert_eq!(a.width(ctx8), 9 + 17 + 33 + 65 + 129 + 257 + 64 + 256);
    }

    #[test]
    fn padding_laws() {
        let mut a = Arena::new();
        let unit = a.unit();
        let w0 = a.word(0);
        let w3 = a.word(3);
        let w5 = a.word(5);
        let sums = [
            a.sum(unit, unit),
            a.sum(unit, w3),
            a.sum(w5, w0),
            a.sum(w3, w3),
        ];
        let want = [(1, 0, 0), (9, 8, 0), (33, 0, 31), (9, 0, 0)];
        for (s, (sum_w, pad_l, pad_r)) in sums.into_iter().zip(want) {
            let e = a.tys[s as usize];
            let (lw, rw) = (a.width(e.left), a.width(e.right));
            let pl = ty_pad_left(&a.tys, a.len, s).unwrap();
            let pr = ty_pad_right(&a.tys, a.len, s).unwrap();
            assert_eq!((a.width(s), pl, pr), (sum_w, pad_l, pad_r));
            assert_eq!(1 + pl + lw, sum_w);
            assert_eq!(1 + pr + rw, sum_w);
        }
    }

    #[test]
    fn error_paths() {
        assert_eq!(core::mem::size_of::<TyEntry>(), 16);
        assert_eq!(core::mem::align_of::<TyEntry>(), 4);
        // `rust-simplicity/src/bit_machine/limits.rs`.
        assert_eq!(MAX_CELLS as usize, 2 * 1024 * 1024 * 1024 - 1);

        let mut a = Arena::new();
        let unit = a.unit();
        let w0 = a.word(0);
        let prod = a.prod(w0, w0);
        let len = a.len;

        // OutOfBounds: index not below `len`, or `len` past the slice.
        assert_eq!(
            ty_bit_width(&a.tys, len, len as u32),
            Err(TyError::OutOfBounds)
        );
        assert_eq!(
            ty_bit_width(&a.tys[..2], len, unit),
            Err(TyError::OutOfBounds)
        );
        assert_eq!(
            ty_sum_entry(&a.tys[..2], len, 0, 0),
            Err(TyError::OutOfBounds)
        );
        assert_eq!(
            ty_pad_left(&a.tys, len, u32::MAX),
            Err(TyError::OutOfBounds)
        );

        // InvalidChild: child index not below `len`; nothing is pushed.
        let bad = len as u32;
        let mut l = len;
        assert_eq!(
            ty_push_sum(&mut a.tys, &mut a.tmrs, &mut l, unit, bad),
            Err(TyError::InvalidChild)
        );
        assert_eq!(
            ty_push_prod(&mut a.tys, &mut a.tmrs, &mut l, bad, unit),
            Err(TyError::InvalidChild)
        );
        assert_eq!(
            ty_prod_entry(&a.tys, len, u32::MAX, unit),
            Err(TyError::InvalidChild)
        );
        assert_eq!(l, len);

        // NotSum and InvalidTag.
        assert_eq!(ty_pad_left(&a.tys, len, unit), Err(TyError::NotSum));
        assert_eq!(ty_pad_right(&a.tys, len, prod), Err(TyError::NotSum));
        a.tys[len] = TyEntry {
            tag: 3,
            ..ty_unit_entry()
        };
        assert_eq!(
            ty_bit_width(&a.tys, len + 1, len as u32),
            Err(TyError::InvalidTag)
        );
        assert_eq!(
            ty_pad_right(&a.tys, len + 1, len as u32),
            Err(TyError::InvalidTag)
        );

        // CapacityExceeded: a full `tys` or `tmrs`.
        let mut l = len;
        assert_eq!(
            ty_push_unit(&mut a.tys[..len], &mut a.tmrs, &mut l),
            Err(TyError::CapacityExceeded)
        );
        assert_eq!(
            ty_push_sum(&mut a.tys, &mut a.tmrs[..len], &mut l, unit, unit),
            Err(TyError::CapacityExceeded)
        );
        assert_eq!(
            ty_push_word(&mut a.tys[..len + 3], &mut a.tmrs, &mut l, 2),
            Err(TyError::CapacityExceeded)
        );
        assert_eq!(l, len);

        // BitWidthOverflow: `2^(2^31)` exceeds `MAX_CELLS` but `2^(2^30)` does not.
        let mut l = len;
        assert_eq!(
            ty_push_word(&mut a.tys, &mut a.tmrs, &mut l, 31),
            Err(TyError::BitWidthOverflow)
        );
        assert_eq!(l, len);
        let w30 = a.word(30);
        assert_eq!(a.width(w30), 1 << 30);
        let mut l = a.len;
        assert_eq!(
            ty_push_prod(&mut a.tys, &mut a.tmrs, &mut l, w30, w30),
            Err(TyError::BitWidthOverflow)
        );
        let next = l as u32;
        assert_eq!(
            ty_push_sum(&mut a.tys, &mut a.tmrs, &mut l, w30, unit),
            Ok(next)
        );
        assert_eq!(ty_bit_width(&a.tys, l, next), Ok((1 << 30) + 1));
        // `checked_add` overflow on corrupted widths.
        let huge = TyEntry {
            bit_width: u32::MAX,
            ..ty_unit_entry()
        };
        let tys = [huge, ty_unit_entry()];
        assert_eq!(ty_sum_entry(&tys, 2, 0, 1), Err(TyError::BitWidthOverflow));
        assert_eq!(ty_prod_entry(&tys, 2, 0, 0), Err(TyError::BitWidthOverflow));
        let big = TyEntry {
            bit_width: MAX_CELLS,
            ..ty_unit_entry()
        };
        assert_eq!(
            ty_sum_entry(&[big], 1, 0, 0),
            Err(TyError::BitWidthOverflow)
        );
    }
}
