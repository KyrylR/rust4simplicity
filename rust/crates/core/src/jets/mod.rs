//! Zero-allocation Simplicity jets over the Bit Machine cell array.
//!
//! A jet `A ⊢ B` reads its input from the cells `[r_cursor, r_cursor + |A|)`
//! and writes its output to the cells `[w_cursor, w_cursor + |B|)` of the
//! cell array of [`crate::bit_machine`]: cell `pos` is bit `7 - pos % 8` of
//! byte `pos / 8` (MSB-first). A value of `A × B` stores `A` before `B`, and
//! a word `2^n` stores its most significant bit first, as `Value` does in
//! `rust-simplicity` and `frame.h` does in the C implementation. So a `u32`
//! occupies 32 cells in big-endian order, and `[u32; 8]` and `[u8; 64]`
//! occupy 256 and 512 cells, first element first.
//!
//! The cell I/O helpers below check their whole range before reading or
//! writing a cell, so on error nothing is written. [`core`], [`bitcoin`], and
//! [`elements`] implement the Core, Bitcoin, and Elements jet catalogs on top.
//!
//! Jet modules use [`crate::sha256`], [`crate::types`], and [`crate::node`];
//! [`crate::bit_machine`] dispatches into them, never the other way around.
//!
//! Extracted functions follow the Hax/Charon/Aeneas subset (guarded slice
//! indices, no iterators, closures, recursion, generics, `?`, `unwrap`, or
//! allocation); `#[cfg(not(hax))]` helpers may use traits/generics for Track B,
//! which verifies selected Core and secp256k1 functions in linked machine code.

#![forbid(unsafe_code)]
#![allow(
    clippy::question_mark,
    reason = "explicit `match` keeps extraction free of `Try`/`FromResidual` calls"
)]

pub mod bitcoin;
pub mod catalog;
pub mod core;
mod ctx8;
pub mod elements;
mod secp256k1_arith;
mod secp256k1_curve;
pub mod tx;
mod window;
pub mod word;

/// Jet errors.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(u8)]
pub enum JetError {
    /// A cell range overflows `u32` or does not fit in the cell array.
    OutOfBounds = 1,
    /// The jet rejected its input, as `verify` rejects `0`.
    Failed = 2,
    /// The jet identifier is not a supported jet.
    Unsupported = 3,
}

/// Whether the cells `[0, end)` fit in `len` bytes.
pub(crate) fn bits_fit(len: usize, end: u32) -> bool {
    if end == 0 {
        return true;
    }
    (((end - 1) / 8) as usize) < len
}

/// Whether the cells `[pos, pos + n)` fit in `len` bytes, with `pos + n`
/// at most `u32::MAX`.
fn range_fits(len: usize, pos: u32, n: u32) -> bool {
    match pos.checked_add(n) {
        Some(end) => bits_fit(len, end),
        None => false,
    }
}

/// Cell `pos` of `cells`, as `0` or `1`.
pub fn read_bit(cells: &[u8], pos: u32) -> Result<u8, JetError> {
    let byte = (pos / 8) as usize;
    if byte >= cells.len() {
        return Err(JetError::OutOfBounds);
    }
    Ok((cells[byte] >> (7 - pos % 8)) & 1)
}

/// Sets cell `pos` of `cells` to the low bit of `bit`.
pub fn write_bit(cells: &mut [u8], pos: u32, bit: u8) -> Result<(), JetError> {
    let byte = (pos / 8) as usize;
    if byte >= cells.len() {
        return Err(JetError::OutOfBounds);
    }
    let shift = 7 - pos % 8;
    let mask = 1u8 << shift;
    cells[byte] = (cells[byte] & !mask) | ((bit & 1) << shift);
    Ok(())
}

/// The cells `[pos, pos + n)` as a big-endian integer: cell `pos + k` is
/// bit `n - 1 - k`. For `n > 32` only the last 32 cells are kept.
fn read_be(cells: &[u8], pos: u32, n: u32) -> Result<u32, JetError> {
    let end = match pos.checked_add(n) {
        Some(e) => e,
        None => return Err(JetError::OutOfBounds),
    };
    if !bits_fit(cells.len(), end) {
        return Err(JetError::OutOfBounds);
    }
    let mut res = Ok(());
    let mut acc = 0u32;
    let mut p = pos;
    while p < end {
        match read_bit(cells, p) {
            Ok(bit) => acc = (acc << 1u32) | (bit as u32),
            Err(e) => {
                res = Err(e);
                break;
            }
        }
        p += 1;
    }
    match res {
        Ok(()) => Ok(acc),
        Err(e) => Err(e),
    }
}

/// The 32 cells at `pos` as a big-endian `u32`.
pub fn read_u32(cells: &[u8], pos: u32) -> Result<u32, JetError> {
    read_be(cells, pos, 32)
}

/// Writes `val` big-endian to the 32 cells at `pos`. On error nothing is
/// written.
pub fn write_u32(cells: &mut [u8], pos: u32, val: u32) -> Result<(), JetError> {
    let end = match pos.checked_add(32) {
        Some(e) => e,
        None => return Err(JetError::OutOfBounds),
    };
    if !bits_fit(cells.len(), end) {
        return Err(JetError::OutOfBounds);
    }
    // Cell `p` gets bit 31 of `v = val << (p - pos)`.
    let mut res = Ok(());
    let mut p = pos;
    let mut v = val;
    while p < end {
        if let Err(e) = write_bit(cells, p, (v >> 31u32) as u8) {
            res = Err(e);
            break;
        }
        v <<= 1u32;
        p += 1;
    }
    res
}

/// The 256 cells at `pos` as eight big-endian `u32`s.
pub fn read_u32s_8(cells: &[u8], pos: u32) -> Result<[u32; 8], JetError> {
    if !range_fits(cells.len(), pos, 256) {
        return Err(JetError::OutOfBounds);
    }
    // `p == pos + 32 * i` throughout, which the range check keeps below
    // `u32::MAX`, so the wrapping addition never wraps.
    let mut res = Ok(());
    let mut out = [0u32; 8];
    let mut i = 0;
    let mut p = pos;
    while i < 8 {
        match read_u32(cells, p) {
            Ok(w) => out[i] = w,
            Err(e) => {
                res = Err(e);
                break;
            }
        }
        p = p.wrapping_add(32);
        i += 1;
    }
    match res {
        Ok(()) => Ok(out),
        Err(e) => Err(e),
    }
}

/// Writes `words` big-endian to the 256 cells at `pos`. On error nothing is
/// written.
pub fn write_u32s_8(cells: &mut [u8], pos: u32, words: [u32; 8]) -> Result<(), JetError> {
    if !range_fits(cells.len(), pos, 256) {
        return Err(JetError::OutOfBounds);
    }
    // `p == pos + 32 * i` throughout, as in `read_u32s_8`.
    let mut res = Ok(());
    let mut i = 0;
    let mut p = pos;
    while i < 8 {
        if let Err(e) = write_u32(cells, p, words[i]) {
            res = Err(e);
            break;
        }
        p = p.wrapping_add(32);
        i += 1;
    }
    res
}

/// The 512 cells at `pos` as 64 bytes, each MSB-first.
pub fn read_bytes_64(cells: &[u8], pos: u32) -> Result<[u8; 64], JetError> {
    if !range_fits(cells.len(), pos, 512) {
        return Err(JetError::OutOfBounds);
    }
    // `p == pos + 8 * i` throughout, which the range check keeps below
    // `u32::MAX`, so the wrapping addition never wraps.
    let mut res = Ok(());
    let mut out = [0u8; 64];
    let mut i = 0;
    let mut p = pos;
    while i < 64 {
        match read_be(cells, p, 8) {
            Ok(b) => out[i] = b as u8,
            Err(e) => {
                res = Err(e);
                break;
            }
        }
        p = p.wrapping_add(8);
        i += 1;
    }
    match res {
        Ok(()) => Ok(out),
        Err(e) => Err(e),
    }
}

/// Little-endian limb operations for the binary ABI. These function items
/// expose the kernel directly without changing its visibility in extraction.
#[cfg(not(hax))]
pub mod secp256k1 {
    use super::secp256k1_arith::{self, U};

    pub use super::secp256k1_curve::abi::*;

    // Addressable operands for the linked multipliers. The jet constants are
    // private to the arithmetic module and have no stable address in the ELF.
    pub static BETA: U = [
        0x719501ee, 0xc1396c28, 0x12f58995, 0x9cf04975, 0xac3434e9, 0x6e64479e, 0x657c0710,
        0x7ae96a2b,
    ];
    pub static LAMBDA: U = [
        0x1b23bd72, 0xdf02967c, 0x20816678, 0x122e22ea, 0x8812645a, 0xa5261c02, 0xc05c30e0,
        0x5363ad4c,
    ];

    pub const FE_NORMALIZE: fn(U) -> U = secp256k1_arith::fe_normalize;
    pub const FE_NEGATE: fn(U) -> U = secp256k1_arith::fe_negate;
    pub const FE_ADD: fn(U, U) -> U = secp256k1_arith::fe_add;
    pub const FE_MULTIPLY: fn(U, U) -> U = secp256k1_arith::fe_multiply;
    pub const FE_SQUARE: fn(U) -> U = secp256k1_arith::fe_square;
    pub const FE_IS_ZERO: fn(U) -> bool = secp256k1_arith::fe_is_zero;
    pub const FE_IS_ODD: fn(U) -> bool = secp256k1_arith::fe_is_odd;
    pub const SCALAR_NORMALIZE: fn(U) -> U = secp256k1_arith::scalar_normalize;
    pub const SCALAR_NEGATE: fn(U) -> U = secp256k1_arith::scalar_negate;
    pub const SCALAR_ADD: fn(U, U) -> U = secp256k1_arith::scalar_add;
    pub const SCALAR_MULTIPLY: fn(U, U) -> U = secp256k1_arith::scalar_multiply;
    pub const SCALAR_IS_ZERO: fn(U) -> bool = secp256k1_arith::scalar_is_zero;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_arena::{bits, bits_of, cells_of};

    const OOB: JetError = JetError::OutOfBounds;

    #[test]
    fn layout_ranges_and_cells() {
        use JetError::*;
        assert_eq!(::core::mem::size_of::<JetError>(), 1);
        assert_eq!(
            (OutOfBounds as u8, Failed as u8, Unsupported as u8),
            (1, 2, 3)
        );
        for (len, n, ok) in [
            (0, 0, true),
            (0, 1, false),
            (1, 8, true),
            (1, 9, false),
            (usize::MAX, u32::MAX, true),
        ] {
            assert_eq!(bits_fit(len, n), ok);
        }
        for (len, off, n, ok) in [
            (2, 3, 13, true),
            (2, 3, 14, false),
            (0, 0, 0, true),
            (1, 8, 0, true),
            (1, 9, 0, false),
            (usize::MAX, u32::MAX - 1, 1, true),
            (usize::MAX, u32::MAX, 1, false),
            (usize::MAX, 1, u32::MAX, false),
        ] {
            assert_eq!(range_fits(len, off, n), ok);
        }

        let mut c = [0b1010_0000u8, 0x0f];
        assert_eq!(
            (0..16)
                .map(|p| read_bit(&c, p).unwrap())
                .collect::<Vec<_>>(),
            bits(&c)
        );
        assert_eq!(read_bit(&c, 16), Err(OOB));
        assert_eq!(read_bit(&c, u32::MAX), Err(OOB));
        assert_eq!(read_bit(&[], 0), Err(OOB));
        for (p, v, want) in [
            (1, 1, [0b1110_0000, 0x0f]),
            (0, 2, [0b0110_0000, 0x0f]),
            (15, 0xfe, [0b0110_0000, 0x0e]),
            (8, 0xff, [0b0110_0000, 0x8e]),
        ] {
            assert_eq!(write_bit(&mut c, p, v), Ok(()));
            assert_eq!(c, want);
        }
        assert_eq!(write_bit(&mut c, 16, 1), Err(OOB));
        assert_eq!(write_bit(&mut [], 0, 1), Err(OOB));
        assert_eq!(c, [0b0110_0000, 0x8e]);
    }

    #[test]
    fn words_arrays_and_bytes() {
        for off in 0..16u32 {
            let (v, mut c) = (0x8123_45f7u32.rotate_left(off), [0xa5u8; 7]);
            let before = c;
            assert_eq!(write_u32(&mut c, off, v), Ok(()));
            assert_eq!(cells_of(&c, off, off + 32), bits_of(v.into(), 32));
            assert_eq!(cells_of(&c, 0, off), cells_of(&before, 0, off));
            assert_eq!(cells_of(&c, off + 32, 56), cells_of(&before, off + 32, 56));
            assert_eq!(read_u32(&c, off), Ok(v));
        }
        let c4 = [0x12, 0x34, 0x56, 0x78];
        assert_eq!(read_u32(&c4, 0), Ok(0x1234_5678));
        assert_eq!(read_be(&c4, 4, 8), Ok(0x23));
        assert_eq!(read_be(&c4, 0, 0), Ok(0));
        assert_eq!(read_be(&[0xff; 5], 0, 40), Ok(u32::MAX));

        let mut c = [0x5au8; 5];
        assert_eq!(read_u32(&c, 8), Ok(0x5a5a_5a5a));
        for off in [9, u32::MAX - 31, u32::MAX - 30, u32::MAX] {
            assert_eq!(read_u32(&c, off), Err(OOB));
        }
        assert_eq!(read_u32(&[0; 3], 0), Err(OOB));
        for off in [9, u32::MAX - 30, u32::MAX] {
            assert_eq!(write_u32(&mut c, off, 0), Err(OOB));
        }
        assert_eq!(c, [0x5a; 5]);
        assert_eq!(write_u32(&mut c, 8, 0), Ok(()));
        assert_eq!(c, [0x5a, 0, 0, 0, 0]);

        let words: [u32; 8] = [
            0x0123_4567,
            0x89ab_cdef,
            0xfedc_ba98,
            0x7654_3210,
            0xdead_beef,
            1,
            0x8000_0000,
            0xffff_ffff,
        ];
        let be: Vec<u8> = words.iter().flat_map(|w| w.to_be_bytes()).collect();
        for off in [0u32, 3, 8, 13] {
            let mut c = [0xc3u8; 35];
            let before = c;
            assert_eq!(write_u32s_8(&mut c, off, words), Ok(()));
            assert_eq!(cells_of(&c, off, off + 256), bits(&be));
            assert_eq!(cells_of(&c, 0, off), cells_of(&before, 0, off));
            assert_eq!(
                cells_of(&c, off + 256, 280),
                cells_of(&before, off + 256, 280)
            );
            assert_eq!(read_u32s_8(&c, off), Ok(words));
        }
        let block: [u8; 64] = ::core::array::from_fn(|i| (i as u8).wrapping_mul(37) ^ 0x5c);
        let mut c = [0u8; 66];
        for off in [0u32, 5, 8, 15] {
            c.fill(0x99);
            for (k, &b) in bits(&block).iter().enumerate() {
                write_bit(&mut c, off + k as u32, b).unwrap();
            }
            assert_eq!(read_bytes_64(&c, off), Ok(block));
        }
        let mut c = [0x3cu8; 32];
        assert_eq!(read_u32s_8(&c, 0), Ok([0x3c3c_3c3c; 8]));
        for off in [1, u32::MAX - 255, u32::MAX - 254] {
            assert_eq!(read_u32s_8(&c, off), Err(OOB));
        }
        for off in [1, u32::MAX - 200] {
            assert_eq!(write_u32s_8(&mut c, off, words), Err(OOB));
        }
        assert_eq!(c, [0x3c; 32]);
        assert_eq!(read_bytes_64(&[0; 64], 0), Ok([0; 64]));
        assert_eq!(read_bytes_64(&[0; 64], 1), Err(OOB));
        assert_eq!(read_bytes_64(&[0; 63], 0), Err(OOB));
        assert_eq!(read_bytes_64(&[0; 64], u32::MAX - 500), Err(OOB));
    }
}
