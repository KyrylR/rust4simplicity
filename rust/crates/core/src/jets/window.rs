//! Bit windows, variable shifts and 256-bit equality.
//! The dispatcher checks both cursor ranges and all offsets within them.

#![forbid(unsafe_code)]

use super::catalog::{ShiftOp, WindowOp};
use super::word::{read_uint, width_mask, write_uint};
use super::{JetError, read_be, read_bit, read_u32s_8, write_bit};

fn copy(src: &[u8], r: u32, dst: &mut [u8], w: u32, n: u32) -> Result<(), JetError> {
    let mut i = 0;
    while i < n {
        let bit = checked!(b: read_bit(src, r.wrapping_add(i)));
        checked!(write_bit(dst, w.wrapping_add(i), bit));
        i += 1;
    }

    Ok(())
}

/// Return the write offset, read offset and fill byte for the temporary buffer.
/// Full shifts regroup cells, slices skip input cells and padding offsets the write.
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
            let bit = checked!(b: read_bit(cells, r.wrapping_add(edge)));

            let start = if left { pad } else { 0 };
            let fill = if bit == 1 { 0xff } else { 0 };
            (start, 0, fill)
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
    let (start, skip, fill) = checked!(params: layout(op, input, output, cells, r));

    // The widest window holds a 64-bit word and a 32-bit shift.
    let mut buf = [fill; 12];
    checked!(copy(cells, r, &mut buf, start, input));

    copy(&buf, skip, cells, w, output)
}

/// Only the low `width` bits reach the output.
/// Complementing those bits before and after a zero-fill shift gives a one-fill shift.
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

        // The complementary count is in `1..64`, with an explicit machine shift bound.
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
    // Only `shift_with` prefixes the count and word with a fill bit.
    use ShiftOp::*;

    let (fill, pos) = if matches!(op, LeftWith | RightWith) {
        (checked!(b: read_bit(cells, r)) == 1, r.wrapping_add(1))
    } else {
        (false, r)
    };
    let bits = if width <= 16 { 4 } else { 8 };
    let count = checked!(k: read_be(cells, pos, bits));
    let x = checked!(v: read_uint(cells, pos.wrapping_add(bits), width));

    write_uint(cells, w, width, shift(op, width, count, x, fill))
}

pub(super) fn exec_eq_256(cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let x = checked!(v: read_u32s_8(cells, r));
    let y = checked!(v: read_u32s_8(cells, r.wrapping_add(256)));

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
    use crate::jets::tests::{cat, put_bits, run};
    use crate::test_arena::{bits, bits_of};

    #[test]
    fn window_slices_and_padding_allow_overlap() {
        for id in JET_FULL_LEFT_SHIFT_8_1..=JET_RIGHT_EXTEND_32_64 {
            let n = core_jet_in_bits(id).unwrap() as usize;
            let m = core_jet_out_bits(id).unwrap() as usize;

            for p in [0x86, 0x79] {
                let inp = bits(&[p, p ^ 0x36, 0xda, p, 1, 2, 3, 4, 5, 6, 7, 8]);
                let x = &inp[..n];
                let pad = |b| vec![b; m - n];
                let want = match id {
                    JET_FULL_LEFT_SHIFT_8_1..=JET_FULL_RIGHT_SHIFT_64_32 => x.to_vec(),
                    JET_LEFTMOST_8_1..=JET_LEFTMOST_64_32 => x[..m].to_vec(),
                    JET_RIGHTMOST_8_1..=JET_RIGHTMOST_64_32 => x[n - m..].to_vec(),
                    JET_LEFT_PAD_LOW_1_8..=JET_LEFT_PAD_LOW_32_64 => cat(&pad(0), x),
                    JET_LEFT_PAD_HIGH_1_8..=JET_LEFT_PAD_HIGH_32_64 => cat(&pad(1), x),
                    JET_RIGHT_PAD_LOW_1_8..=JET_RIGHT_PAD_LOW_32_64 => cat(x, &pad(0)),
                    JET_RIGHT_PAD_HIGH_1_8..=JET_RIGHT_PAD_HIGH_32_64 => cat(x, &pad(1)),
                    JET_LEFT_EXTEND_1_8..=JET_LEFT_EXTEND_32_64 => cat(&pad(x[0]), x),
                    JET_RIGHT_EXTEND_8_16..=JET_RIGHT_EXTEND_32_64 => cat(x, &pad(x[n - 1])),
                    _ => unreachable!(),
                };

                for (r, w) in [(0, 0), (3, 5), (11, 3), (5, 5), (9, 120)] {
                    assert_eq!(run(id, x, r, w).unwrap(), want);
                }
            }
        }
    }

    #[test]
    fn equality_reads_both_operands_before_writing() {
        let mut eq_in = bits(&[0x5a; 64]);

        for i in 0..512 {
            let w = 3 + i as u32;
            assert_eq!(run(JET_EQ_256, &eq_in, 3, w), Ok(vec![1]));

            eq_in[i] ^= 1;
            assert_eq!(run(JET_EQ_256, &eq_in, 3, w), Ok(vec![0]));
            eq_in[i] ^= 1;
        }
    }

    #[test]
    fn shift_and_rotate_counts() {
        for (i, n) in [8usize, 16, 32, 64].into_iter().enumerate() {
            let word = bits_of(0x8045_176e_5293_b64d, n as u32);
            let k = if n <= 16 { 4 } else { 8 };

            for count in 0..1 << k {
                let mut input = bits_of(count as u64, k);
                input.extend(&word);

                for (base, fill) in [
                    (JET_LEFT_SHIFT_8, None),
                    (JET_RIGHT_SHIFT_8, None),
                    (JET_LEFT_SHIFT_WITH_8, Some(0)),
                    (JET_LEFT_SHIFT_WITH_8, Some(1)),
                    (JET_RIGHT_SHIFT_WITH_8, Some(0)),
                    (JET_RIGHT_SHIFT_WITH_8, Some(1)),
                    (JET_LEFT_ROTATE_8, None),
                    (JET_RIGHT_ROTATE_8, None),
                ] {
                    let (id, mut cells) = (base + i as u32, [0xa5; 12]);
                    put_bits(&mut cells, 3, fill.into_iter().chain(input.iter().copied()));
                    let mut want = bits(&cells);
                    let out = &mut want[5..5 + n];
                    out.copy_from_slice(&word);
                    let len = count.min(n);
                    match base {
                        JET_LEFT_ROTATE_8 => out.rotate_left(count % n),
                        JET_RIGHT_ROTATE_8 => out.rotate_right(count % n),
                        JET_LEFT_SHIFT_8 | JET_LEFT_SHIFT_WITH_8 => {
                            out.copy_within(len.., 0);
                            out[n - len..].fill(fill.unwrap_or(0));
                        }
                        JET_RIGHT_SHIFT_8 | JET_RIGHT_SHIFT_WITH_8 => {
                            out.copy_within(..n - len, len);
                            out[..len].fill(fill.unwrap_or(0));
                        }
                        _ => unreachable!(),
                    }

                    assert_eq!(exec_core_jet(id, &mut cells, 3, 5), Ok(n as u32));
                    assert_eq!(bits(&cells), want, "jet {id}, count {count}, fill {fill:?}");
                }
            }
        }
    }
}
