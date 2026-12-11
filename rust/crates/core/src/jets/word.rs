//! Scalar Core jets. Inputs are decoded completely before any output is written.

#![forbid(unsafe_code)]

use super::catalog::WordOp;
use super::{JetError, range_fits, read_be, read_bit, read_u32, write_bit, write_u32};

fn valid_width(width: u32) -> bool {
    matches!(width, 1 | 8 | 16 | 32 | 64)
}

/// Read one big-endian scalar at an arbitrary cell offset.
pub fn read_uint(cells: &[u8], pos: u32, width: u32) -> Result<u64, JetError> {
    if !valid_width(width) {
        return Err(JetError::Unsupported);
    }
    if width == 64 {
        let hi = match read_u32(cells, pos) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        // A successful read checked pos + 32.
        return match read_u32(cells, pos.wrapping_add(32)) {
            Ok(lo) => Ok(((hi as u64) << 32u32) | lo as u64),
            Err(e) => Err(e),
        };
    }
    match read_be(cells, pos, width) {
        Ok(x) => Ok(x as u64),
        Err(e) => Err(e),
    }
}

/// Write the low `width` bits big-endian. Check the entire range before writing.
pub fn write_uint(cells: &mut [u8], pos: u32, width: u32, val: u64) -> Result<(), JetError> {
    if !valid_width(width) {
        return Err(JetError::Unsupported);
    }
    if width == 32 {
        return write_u32(cells, pos, val as u32);
    }
    if !range_fits(cells.len(), pos, width) {
        return Err(JetError::OutOfBounds);
    }
    let mut left = width;
    let mut v = val;
    let mut res = Ok(());
    while left > 0 {
        left -= 1;
        if let Err(e) = write_bit(cells, pos.wrapping_add(left), v as u8) {
            res = Err(e);
            break;
        }
        v >>= 1u32;
    }
    res
}

pub(super) fn width_mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width).wrapping_sub(1)
    }
}

/// High and low limbs of the exact product. Each partial product fits one limb.
/// Accumulate the two cross products separately to retain the middle carry.
fn mul_u64_wide(x: u64, y: u64) -> (u64, u64) {
    let mask = 0xffff_ffffu64;
    let (a, b) = (x >> 32u32, x & mask);
    let (c, d) = (y >> 32u32, y & mask);
    let bd = b.wrapping_mul(d);
    let ad = a.wrapping_mul(d).wrapping_add(bd >> 32u32);
    let bc = b.wrapping_mul(c).wrapping_add(ad & mask);
    let hi = a
        .wrapping_mul(c)
        .wrapping_add(ad >> 32u32)
        .wrapping_add(bc >> 32u32);
    (hi, (bc << 32u32) | (bd & mask))
}

/// Restoring division. The partial remainder stays below d. A bit shifted
/// out of it is the 65th bit, so in that case subtraction is mandatory.
fn div_mod_128_64(hi: u64, lo: u64, d: u64) -> (u64, u64) {
    if d < 0x8000_0000_0000_0000 {
        return (u64::MAX, u64::MAX);
    }
    if hi >= d {
        return (u64::MAX, u64::MAX);
    }
    let mut r = hi;
    let mut q = lo;
    let mut left = 64u32;
    while left > 0 {
        let carry = r >> 63u32 != 0;
        r = (r << 1u32) | (q >> 63u32);
        q <<= 1u32;
        if carry || r >= d {
            r = r.wrapping_sub(d);
            q |= 1;
        }
        left -= 1;
    }
    (q, r)
}

#[allow(
    clippy::manual_checked_ops,
    reason = "one guard for both division and remainder in extraction"
)]
fn div_mod(x: u64, y: u64) -> (u64, u64) {
    if y == 0 { (0, x) } else { (x / y, x % y) }
}

fn min(x: u64, y: u64) -> u64 {
    if x < y { x } else { y }
}

fn max(x: u64, y: u64) -> u64 {
    if x < y { y } else { x }
}

// Word and tagged payloads are truncated by write_uint.
enum Output {
    Bit(bool),
    Word(u64),
    Tagged(bool, u64),
    Pair(u64, u64),
    Sequence(bool, u64),
    Disabled,
}

// Keep comparisons returning bool across short-circuit branches in extraction.
fn less(x: u64, y: u64) -> bool {
    x < y
}

fn add(mask: u64, x: u64, y: u64, carry: bool) -> Output {
    let s = x.wrapping_add(y);
    let overflow = mask.wrapping_sub(y) < x;
    let c = if carry { 1 } else { 0 };
    Output::Tagged(overflow || less(mask.wrapping_sub(c), s), s.wrapping_add(c))
}

fn subtract(x: u64, y: u64, borrow: bool) -> Output {
    let s = x.wrapping_sub(y);
    let underflow = x < y;
    let b = if borrow { 1 } else { 0 };
    Output::Tagged(underflow || less(s, b), s.wrapping_sub(b))
}

fn multiply(width: u32, x: u64, y: u64, z: u64, t: u64) -> Output {
    if width >= 64 {
        let (hi, lo) = mul_u64_wide(x, y);
        let s = lo.wrapping_add(z);
        let r = s.wrapping_add(t);
        let c1 = if s < lo { 1 } else { 0 };
        let c2 = if r < s { 1 } else { 0 };
        Output::Pair(hi.wrapping_add(c1).wrapping_add(c2), r)
    } else {
        let p = x.wrapping_mul(y).wrapping_add(z).wrapping_add(t);
        Output::Pair(p >> width, p)
    }
}

fn eval(op: WordOp, width: u32, carry: bool, words: (u64, u64, u64, u64)) -> Output {
    use Output::*;
    use WordOp::*;
    let (x, y, z, t) = words;
    let mask = width_mask(width);
    match op {
        Add | FullAdd => add(mask, x, y, carry),
        Subtract | FullSubtract => subtract(x, y, carry),
        Increment => add(mask, x, 1, false),
        FullIncrement => add(mask, x, 0, carry),
        Decrement => subtract(x, 1, false),
        FullDecrement => subtract(x, 0, carry),
        Negate => subtract(0, x, false),
        Multiply | FullMultiply => multiply(width, x, y, z, t),
        DivMod => {
            let (q, r) = div_mod(x, y);
            Pair(q, r)
        }
        DivMod128 => {
            let (q, r) = div_mod_128_64(x, y, z);
            Pair(q, r)
        }
        Divide => Word(div_mod(x, y).0),
        Modulo => Word(div_mod(x, y).1),
        Divides => Bit(div_mod(y, x).1 == 0),
        One => Word(1),
        IsZero => Bit(x == 0),
        IsOne => Bit(x == 1),
        Le => Bit(x <= y),
        Lt => Bit(less(x, y)),
        Eq => Bit(x == y),
        Min => Word(min(x, y)),
        Max => Word(max(x, y)),
        Median => Word(max(min(x, y), min(max(x, y), z))),
        And => Word(x & y),
        Or => Word(x | y),
        Xor => Word(x ^ y),
        XorXor => Word(x ^ y ^ z),
        Ch => Word((x & y) ^ (!x & z)),
        Maj => Word((x & y) ^ (x & z) ^ (y & z)),
        Complement => Word(!x),
        Low => Word(0),
        High => Word(mask),
        All => Bit(x == mask),
        Some => Bit(x != 0),
        ParseLock => Tagged(x >= 500_000_000, x),
        ParseSequence => {
            if x >= 0x8000_0000 {
                Disabled
            } else {
                Sequence(x & 0x0040_0000 != 0, x)
            }
        }
    }
}

/// The input length determines the arity after stripping any leading carry.
/// Zero-fill absent operands, including the addends of plain multiplication.
fn read_words(
    cells: &[u8],
    r: u32,
    width: u32,
    bits: u32,
) -> Result<(u64, u64, u64, u64), JetError> {
    if bits == 0 {
        return Ok((0, 0, 0, 0));
    }
    let x = match read_uint(cells, r, width) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if bits == width {
        return Ok((x, 0, 0, 0));
    }
    let r1 = r.wrapping_add(width);
    let y = match read_uint(cells, r1, width) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let pair = width.wrapping_add(width);
    if bits == pair {
        return Ok((x, y, 0, 0));
    }
    let r2 = r1.wrapping_add(width);
    let z = match read_uint(cells, r2, width) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if bits == pair.wrapping_add(width) {
        return Ok((x, y, z, 0));
    }
    match read_uint(cells, r2.wrapping_add(width), width) {
        Ok(t) => Ok((x, y, z, t)),
        Err(e) => Err(e),
    }
}

fn bit_of(b: bool) -> u8 {
    if b { 1 } else { 0 }
}

fn write_tagged(cells: &mut [u8], w: u32, width: u32, tag: bool, val: u64) -> Result<(), JetError> {
    if let Err(e) = write_bit(cells, w, bit_of(tag)) {
        return Err(e);
    }
    write_uint(cells, w.wrapping_add(1), width, val)
}

fn write_output(cells: &mut [u8], w: u32, width: u32, output: Output) -> Result<(), JetError> {
    match output {
        Output::Bit(b) => write_bit(cells, w, bit_of(b)),
        Output::Word(x) => write_uint(cells, w, width, x),
        Output::Tagged(b, x) => write_tagged(cells, w, width, b, x),
        Output::Pair(x, y) => {
            if let Err(e) = write_uint(cells, w, width, x) {
                return Err(e);
            }
            write_uint(cells, w.wrapping_add(width), width, y)
        }
        Output::Sequence(b, x) => {
            if let Err(e) = write_bit(cells, w, 1) {
                return Err(e);
            }
            write_tagged(cells, w.wrapping_add(1), 16, b, x)
        }
        // The other 17 cells are padding, including when the ranges overlap.
        Output::Disabled => write_bit(cells, w, 0),
    }
}

fn has_carry(op: WordOp) -> bool {
    use WordOp::*;
    matches!(op, FullAdd | FullSubtract | FullIncrement | FullDecrement)
}

/// The caller has checked both ranges, including all cursor additions.
pub(super) fn exec_word_jet(
    op: WordOp,
    width: u32,
    bits: u32,
    cells: &mut [u8],
    r: u32,
    w: u32,
) -> Result<(), JetError> {
    let (carry, start, n) = if has_carry(op) {
        match read_bit(cells, r) {
            Ok(b) => (b == 1, r.wrapping_add(1), bits.wrapping_sub(1)),
            Err(e) => return Err(e),
        }
    } else {
        (false, r, bits)
    };
    let words = match read_words(cells, start, width, n) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    write_output(cells, w, width, eval(op, width, carry, words))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_arena::{bits_of, cells_of};

    #[test]
    fn unaligned_scalars_and_rejected_ranges() {
        for width in [1, 8, 16, 32, 64] {
            let mask = u64::MAX >> (64 - width);
            assert_eq!(width_mask(width), mask);
            for pos in 0..8 {
                for x in [0, 1, mask, 0x807f_01fe_0102_0304] {
                    let mut buf = [0xa5; 9];
                    let mut want = cells_of(&buf, 0, 72);
                    want[pos as usize..(pos + width) as usize].copy_from_slice(&bits_of(x, width));
                    assert_eq!(write_uint(&mut buf, pos, width, x), Ok(()));
                    assert_eq!(cells_of(&buf, 0, 72), want);
                    assert_eq!(read_uint(&buf, pos, width), Ok(x & mask));
                }
            }
            for pos in [73 - width, u32::MAX - width + 1] {
                let mut buf = [0xa5; 9];
                assert_eq!(read_uint(&buf, pos, width), Err(JetError::OutOfBounds));
                assert_eq!(
                    write_uint(&mut buf, pos, width, 0),
                    Err(JetError::OutOfBounds)
                );
                assert_eq!(buf, [0xa5; 9]);
            }
        }
        for width in [0, 2, 31, 63, 65, u32::MAX] {
            let mut buf = [0; 9];
            assert_eq!(read_uint(&buf, 0, width), Err(JetError::Unsupported));
            assert_eq!(
                write_uint(&mut buf, 0, width, 1),
                Err(JetError::Unsupported)
            );
            assert_eq!(buf, [0; 9]);
        }
    }

    #[test]
    fn two_limb_boundaries() {
        let m = u64::MAX;
        let top = 1u64 << 63;
        assert_eq!(mul_u64_wide(m, m), (m - 1, 1));
        assert_eq!(mul_u64_wide(top, 2), (1, 0));
        assert_eq!(mul_u64_wide(1 << 32, 1 << 32), (1, 0));
        assert_eq!(div_mod_128_64(0, m, top - 1), (m, m));
        assert_eq!(div_mod_128_64(top, 0, top), (m, m));
        assert_eq!(div_mod_128_64(m, m, 0), (m, m));
        assert_eq!(div_mod_128_64(top - 1, m, top), (m, top - 1));
        assert_eq!(div_mod_128_64(m - 1, m, m), (m, m - 1));
        for d in [top, top + 1, 0xaaaa_aaaa_5555_5555, m] {
            for q in [0, 1, 2, top - 1, top, m - 1, m] {
                let (hi, lo) = mul_u64_wide(q, d);
                assert_eq!(div_mod_128_64(hi, lo, d), (q, 0));
            }
        }
    }
}
