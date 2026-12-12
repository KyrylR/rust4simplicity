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
//! Every function is written for Hax/Charon/Aeneas extraction (guarded slice
//! indices, no iterators, closures, recursion, `?`, `unwrap`, or allocation).
//! Track B also proves linked machine code for [`ty_bit_width`],
//! [`ty_pad_left`], and [`ty_pad_right`]; arena pushes are proved in Track A.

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
    use crate::test_arena::{Arena, hex32};

    fn width(a: &Arena, i: u32) -> u32 {
        ty_bit_width(&a.tys, a.ty_len, i).unwrap()
    }

    #[test]
    fn widths_tmrs_and_padding() {
        let mut a = Arena::new();
        assert_eq!((a.one, width(&a, a.one), a.tmrs[0]), (0, 0, tmr_unit()));
        for (n, want) in (0u32..).zip([
            "885a22de3edb3f40db0609c24023303fec6787be4d4921e45ee9d983acb5d89d",
            "5522ba1c92894df25723cfeb5af259f4c55a5cfc8200d59bad0964997f9b2b04",
            "fa28ba9f0f07b4fae4dd8623614112ff3bafabe29c415d2e0c1ed3c4135128e0",
            "d343e4d5faa4cea44bb711ef4b1b96b7e0fb26cfa85a960439ba8458c0b6c5c3",
            "628c361f09cb2e5baad9c6b726a9fa95d1da67797ee24ccf01410c9793399500",
            "b1a9f9687833dc44bc8f17d3cbc255b7aa499a78fec85cc98a0c335c86ed26e9",
            "fd75bcd8cb55a5e424e09288ac8eb42942534ec1099b72bece0ea2c5479bf3e7",
            "e394d2a0516d738d6e0459b91bb0dd471d0daa779671a5313b62140ec70a226e",
            "e4c4728d876749bebe4d6297dfadd42ce26844500d96c5e9146157508eb9098f",
        ]) {
            let start = a.ty_len;
            let w = a.word(n);
            assert_eq!(
                (a.ty_len, w as usize, width(&a, w)),
                (start + n as usize + 2, a.ty_len - 1, 1 << n)
            );
            assert_eq!(a.tmrs[w as usize], hex32(want));
        }

        // `Tmr::CTX8`
        let unit = a.one;
        let mut buf = a.word(3);
        buf = a.sum(unit, buf);
        for n in 4..=8 {
            let w = a.word(n);
            let s = a.sum(unit, w);
            buf = a.prod(s, buf);
        }
        let (w6, w8) = (a.word(6), a.word(8));
        let tail = a.prod(w6, w8);
        let ctx8 = a.prod(buf, tail);
        assert_eq!(
            a.tmrs[ctx8 as usize],
            hex32("8d5ce5f6ebfc7061e79116bdf66fb4e4c6ca32a01cda48f6edc10aeefd310e8c")
        );
        assert_eq!(width(&a, ctx8), 9 + 17 + 33 + 65 + 129 + 257 + 64 + 256);

        // Padding laws
        let (w0, w3, w5) = (a.word(0), a.word(3), a.word(5));
        for (s, sum_w, pad_l, pad_r) in [
            (a.sum(unit, unit), 1, 0, 0),
            (a.sum(unit, w3), 9, 8, 0),
            (a.sum(w5, w0), 33, 0, 31),
            (a.sum(w3, w3), 9, 0, 0),
        ] {
            let e = a.tys[s as usize];
            let pl = ty_pad_left(&a.tys, a.ty_len, s).unwrap();
            let pr = ty_pad_right(&a.tys, a.ty_len, s).unwrap();
            assert_eq!((width(&a, s), pl, pr), (sum_w, pad_l, pad_r));
            assert_eq!(
                (1 + pl + width(&a, e.left), 1 + pr + width(&a, e.right)),
                (sum_w, sum_w)
            );
        }
    }

    #[test]
    fn error_paths() {
        use TyError::*;
        assert_eq!(
            (
                core::mem::size_of::<TyEntry>(),
                core::mem::align_of::<TyEntry>(),
                MAX_CELLS as usize
            ),
            (16, 4, (2 << 30) - 1)
        );
        let mut a = Arena::new();
        let (unit, w0) = (a.one, a.word(0));
        let prod = a.prod(w0, w0);
        let len = a.ty_len;

        assert_eq!(ty_bit_width(&a.tys, len, len as u32), Err(OutOfBounds));
        assert_eq!(ty_bit_width(&a.tys[..2], len, unit), Err(OutOfBounds));
        assert_eq!(ty_sum_entry(&a.tys[..2], len, 0, 0), Err(OutOfBounds));
        assert_eq!(ty_pad_left(&a.tys, len, u32::MAX), Err(OutOfBounds));

        let (bad, mut l) = (len as u32, len);
        assert_eq!(
            ty_push_sum(&mut a.tys, &mut a.tmrs, &mut l, unit, bad),
            Err(InvalidChild)
        );
        assert_eq!(
            ty_push_prod(&mut a.tys, &mut a.tmrs, &mut l, bad, unit),
            Err(InvalidChild)
        );
        assert_eq!(
            ty_prod_entry(&a.tys, len, u32::MAX, unit),
            Err(InvalidChild)
        );
        assert_eq!(l, len);

        assert_eq!(
            (
                ty_pad_left(&a.tys, len, unit),
                ty_pad_right(&a.tys, len, prod)
            ),
            (Err(NotSum), Err(NotSum))
        );
        a.tys[len] = TyEntry {
            tag: 3,
            ..ty_unit_entry()
        };
        assert_eq!(ty_bit_width(&a.tys, len + 1, len as u32), Err(InvalidTag));
        assert_eq!(ty_pad_right(&a.tys, len + 1, len as u32), Err(InvalidTag));

        assert_eq!(
            ty_push_unit(&mut a.tys[..len], &mut a.tmrs, &mut l),
            Err(CapacityExceeded)
        );
        assert_eq!(
            ty_push_sum(&mut a.tys, &mut a.tmrs[..len], &mut l, unit, unit),
            Err(CapacityExceeded)
        );
        assert_eq!(
            ty_push_word(&mut a.tys[..len + 3], &mut a.tmrs, &mut l, 2),
            Err(CapacityExceeded)
        );
        assert_eq!(l, len);

        assert_eq!(
            ty_push_word(&mut a.tys, &mut a.tmrs, &mut l, 31),
            Err(BitWidthOverflow)
        );
        assert_eq!(l, len);
        let w30 = a.word(30);
        assert_eq!(width(&a, w30), 1 << 30);
        let mut l = a.ty_len;
        assert_eq!(
            ty_push_prod(&mut a.tys, &mut a.tmrs, &mut l, w30, w30),
            Err(BitWidthOverflow)
        );
        let next = l as u32;
        assert_eq!(
            ty_push_sum(&mut a.tys, &mut a.tmrs, &mut l, w30, unit),
            Ok(next)
        );
        assert_eq!(ty_bit_width(&a.tys, l, next), Ok((1 << 30) + 1));
        let tys = [
            TyEntry {
                bit_width: u32::MAX,
                ..ty_unit_entry()
            },
            ty_unit_entry(),
        ];
        assert_eq!(
            (ty_sum_entry(&tys, 2, 0, 1), ty_prod_entry(&tys, 2, 0, 0)),
            (Err(BitWidthOverflow), Err(BitWidthOverflow))
        );
        assert_eq!(
            ty_sum_entry(
                &[TyEntry {
                    bit_width: MAX_CELLS,
                    ..ty_unit_entry()
                }],
                1,
                0,
                0
            ),
            Err(BitWidthOverflow)
        );
    }
}
