//! Bit windows, variable shifts and 256-bit equality. The dispatcher checks
//! both cursor ranges before entry, including all additions below.

#![forbid(unsafe_code)]

use super::catalog::{ShiftOp, WindowOp};
use super::word::{read_uint, width_mask, write_uint};
use super::{JetError, read_be, read_bit, read_u32s_8, write_bit};

fn copy(src: &[u8], r: u32, dst: &mut [u8], w: u32, n: u32) -> Result<(), JetError> {
    let mut i = 0;
    while i < n {
        let bit = match read_bit(src, r.wrapping_add(i)) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        if let Err(e) = write_bit(dst, w.wrapping_add(i), bit) {
            return Err(e);
        }
        i += 1;
    }
    Ok(())
}

/// Full shifts only regroup the same cells. For a slice, offset the read
/// from the snapshot. For padding, offset the write into a prefilled snapshot.
fn layout(
    op: WindowOp,
    input: u32,
    output: u32,
    cells: &[u8],
    r: u32,
) -> Result<(u32, u32, u8), JetError> {
    use WindowOp::*;
    let pad = output.wrapping_sub(input);
    Ok(match op {
        Prefix | RightLow => (0, 0, 0),
        Suffix => (0, input.wrapping_sub(output), 0),
        LeftLow => (pad, 0, 0),
        LeftHigh => (pad, 0, 0xff),
        RightHigh => (0, 0, 0xff),
        LeftExtend | RightExtend => {
            let left = matches!(op, LeftExtend);
            let edge = if left { 0 } else { input.wrapping_sub(1) };
            let bit = match read_bit(cells, r.wrapping_add(edge)) {
                Ok(b) => b,
                Err(e) => return Err(e),
            };
            (
                if left { pad } else { 0 },
                0,
                if bit == 1 { 0xff } else { 0 },
            )
        }
    })
}

pub(super) fn exec_window(
    op: WindowOp,
    input: u32,
    output: u32,
    cells: &mut [u8],
    r: u32,
    w: u32,
) -> Result<(), JetError> {
    let (start, skip, fill) = match layout(op, input, output, cells, r) {
        Ok(params) => params,
        Err(e) => return Err(e),
    };
    let mut buf = [fill; 12];
    if let Err(e) = copy(cells, r, &mut buf, start, input) {
        return Err(e);
    }
    copy(&buf, skip, cells, w, output)
}

/// Only the low `width` bits are written. Complementing within that width
/// before and after a zero-filling shift implements a one-filling shift.
fn shift(op: ShiftOp, width: u32, count: u32, x: u64, fill: bool) -> u64 {
    use ShiftOp::*;
    if width == 0 || width > 64 {
        return 0;
    }
    if matches!(op, RotateLeft | RotateRight) {
        let k = count % width;
        if k == 0 {
            return x;
        }
        // The complement is in 1..64. Make the machine shift bound explicit.
        let other = (width - k) % 64;
        return if matches!(op, RotateLeft) {
            (x << k) | (x >> other)
        } else {
            (x >> k) | (x << other)
        };
    }
    let mask = if fill { width_mask(width) } else { 0 };
    if count >= width {
        return mask;
    }
    let v = x ^ mask;
    let shifted = if matches!(op, Left | LeftWith) {
        v << count
    } else {
        v >> count
    };
    shifted ^ mask
}

pub(super) fn exec_shift(
    op: ShiftOp,
    width: u32,
    cells: &mut [u8],
    r: u32,
    w: u32,
) -> Result<(), JetError> {
    // shift_with takes the fill bit first, then the count and the word.
    let (fill, pos) = if matches!(op, ShiftOp::LeftWith | ShiftOp::RightWith) {
        match read_bit(cells, r) {
            Ok(b) => (b == 1, r.wrapping_add(1)),
            Err(e) => return Err(e),
        }
    } else {
        (false, r)
    };
    let bits = if width <= 16 { 4 } else { 8 };
    let count = match read_be(cells, pos, bits) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    let x = match read_uint(cells, pos.wrapping_add(bits), width) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    write_uint(cells, w, width, shift(op, width, count, x, fill))
}

pub(super) fn exec_eq_256(cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let x = match read_u32s_8(cells, r) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let y = match read_u32s_8(cells, r.wrapping_add(256)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mut diff = 0;
    let mut i = 0;
    while i < 8 {
        diff |= x[i] ^ y[i];
        i += 1;
    }
    write_bit(cells, w, if diff == 0 { 1 } else { 0 })
}

#[cfg(test)]
mod tests {
    use crate::jets::core::*;
    use crate::jets::write_bit;
    use crate::test_arena::{bits, bits_of};

    /// Check every encodable count, including zero, multiples of the width
    /// and overshifts. The reference moves individual cells in a vector.
    #[test]
    fn shift_and_rotate_counts() {
        for (i, n) in [8usize, 16, 32, 64].into_iter().enumerate() {
            let word = bits_of(0x8045_176e_5293_b64d, n as u32);
            let k = if n <= 16 { 4 } else { 8 };
            for count in 0..1 << k {
                let mut input = bits_of(count as u64, k);
                input.extend(&word);
                for (base, fill, left, rotate) in [
                    (JET_LEFT_SHIFT_8, None, true, false),
                    (JET_RIGHT_SHIFT_8, None, false, false),
                    (JET_LEFT_SHIFT_WITH_8, Some(0), true, false),
                    (JET_LEFT_SHIFT_WITH_8, Some(1), true, false),
                    (JET_RIGHT_SHIFT_WITH_8, Some(0), false, false),
                    (JET_RIGHT_SHIFT_WITH_8, Some(1), false, false),
                    (JET_LEFT_ROTATE_8, None, true, true),
                    (JET_RIGHT_ROTATE_8, None, false, true),
                ] {
                    let id = base + i as u32;
                    let mut cells = [0xa5; 12];
                    for (p, bit) in fill.into_iter().chain(input.iter().copied()).enumerate() {
                        write_bit(&mut cells, 3 + p as u32, bit).unwrap();
                    }
                    let mut want = bits(&cells);
                    let out = &mut want[5..5 + n];
                    out.copy_from_slice(&word);
                    if left {
                        out.rotate_left(count % n);
                    } else {
                        out.rotate_right(count % n);
                    }
                    if !rotate {
                        let len = count.min(n);
                        let start = if left { n - len } else { 0 };
                        out[start..start + len].fill(fill.unwrap_or(0));
                    }
                    assert_eq!(exec_core_jet(id, &mut cells, 3, 5), Ok(n as u32));
                    assert_eq!(bits(&cells), want, "jet {id}, count {count}, fill {fill:?}");
                }
            }
        }
    }
}
