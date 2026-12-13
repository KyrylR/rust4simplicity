//! Scalar Core jets decode every operand before writing to a possibly overlapping output.

#![forbid(unsafe_code)]

use super::catalog::WordOp;
use super::{JetError, range_fits, read_be, read_bit, read_u32, write_bit, write_u32};

// `write_uint` truncates word and tagged payloads to the output width.
enum Output {
    Bit(bool),
    Word(u64),
    Tagged(bool, u64),
    Pair(u64, u64),
    Sequence(bool, u64),
    Disabled,
}

fn valid_width(width: u32) -> bool {
    matches!(width, 1 | 8 | 16 | 32 | 64)
}

/// Read one big-endian scalar at an arbitrary cell offset.
pub fn read_uint(cells: &[u8], pos: u32, width: u32) -> Result<u64, JetError> {
    if !valid_width(width) {
        return Err(JetError::Unsupported);
    }

    if width == 64 {
        let hi = checked!(x: read_u32(cells, pos));
        // The high-word read already checked that `pos + 32` fits.
        let lo = checked!(lo: read_u32(cells, pos.wrapping_add(32)));
        return Ok(((hi as u64) << 32u32) | lo as u64);
    }

    Ok(checked!(x: read_be(cells, pos, width)) as u64)
}

/// Write the low `width` bits in big-endian order after checking the entire range.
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

/// Return the high and low limbs of the exact product using 32-bit factors.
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

/// Restoring division requires a normalized divisor and a quotient that fits in one limb.
/// The partial remainder stays below `d`, so a carry into bit 65 always requires subtraction.
fn div_mod_128_64(hi: u64, lo: u64, d: u64) -> (u64, u64) {
    if d < 0x8000_0000_0000_0000 || hi >= d {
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

// Division by zero leaves the dividend as the remainder.
// Keep one guard for both operations in extraction.
#[allow(unknown_lints, reason = "Clippy 1.88 lacks manual_checked_ops")]
#[allow(clippy::manual_checked_ops)]
fn div_mod(x: u64, y: u64) -> (u64, u64) {
    if y == 0 { (0, x) } else { (x / y, x % y) }
}

fn min(x: u64, y: u64) -> u64 {
    if x < y { x } else { y }
}

fn max(x: u64, y: u64) -> u64 {
    if x < y { y } else { x }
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

    let x = checked!(v: read_uint(cells, r, width));
    if bits == width {
        return Ok((x, 0, 0, 0));
    }

    let r1 = r.wrapping_add(width);
    let y = checked!(v: read_uint(cells, r1, width));
    let pair = width.wrapping_add(width);
    if bits == pair {
        return Ok((x, y, 0, 0));
    }

    let r2 = r1.wrapping_add(width);
    let z = checked!(v: read_uint(cells, r2, width));
    if bits == pair.wrapping_add(width) {
        return Ok((x, y, z, 0));
    }

    let t = checked!(t: read_uint(cells, r2.wrapping_add(width), width));
    Ok((x, y, z, t))
}

fn bit_of(b: bool) -> u8 {
    if b { 1 } else { 0 }
}

fn write_tagged(cells: &mut [u8], w: u32, width: u32, tag: bool, val: u64) -> Result<(), JetError> {
    checked!(write_bit(cells, w, bit_of(tag)));
    write_uint(cells, w.wrapping_add(1), width, val)
}

fn write_output(cells: &mut [u8], w: u32, width: u32, output: Output) -> Result<(), JetError> {
    use Output::*;

    match output {
        Bit(b) => write_bit(cells, w, bit_of(b)),
        Word(x) => write_uint(cells, w, width, x),
        Tagged(b, x) => write_tagged(cells, w, width, b, x),
        Pair(x, y) => {
            checked!(write_uint(cells, w, width, x));
            write_uint(cells, w.wrapping_add(width), width, y)
        }
        Sequence(b, x) => {
            checked!(write_bit(cells, w, 1));
            write_tagged(cells, w.wrapping_add(1), 16, b, x)
        }
        // The other 17 cells are padding, including when the ranges overlap.
        Disabled => write_bit(cells, w, 0),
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
        let b = checked!(b: read_bit(cells, r));
        (b == 1, r.wrapping_add(1), bits.wrapping_sub(1))
    } else {
        (false, r, bits)
    };

    let words = checked!(v: read_words(cells, start, width, n));

    write_output(cells, w, width, eval(op, width, carry, words))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jets::core::*;
    use crate::jets::tests::{cat, run};
    use crate::test_arena::{bits, bits_of};

    fn word_jets() -> impl Iterator<Item = (u32, WordOp, u32)> {
        IDS.into_iter().zip(DESCS).filter_map(|(id, desc)| {
            let Op::Word(op) = desc.op else { return None };
            Some((id, op, desc.width))
        })
    }

    #[test]
    fn all_ones_inputs_exercise_carries_and_width_masks() {
        use WordOp::*;

        for (id, op, width) in word_jets() {
            let m = u64::MAX >> (64 - width);
            let word = |x| bits_of(x, width);
            let tag = |b, x| cat(&[b], &word(x));
            let pair = |x, y| cat(&word(x), &word(y));
            let max_want = match op {
                Add => tag(1, m - 1),
                FullAdd | FullSubtract | ParseLock => tag(1, m),
                Subtract => tag(0, 0),
                Multiply => pair(m - 1, 1),
                FullMultiply | DivMod128 => pair(m, m),
                DivMod => pair(1, 0),
                Divide | One => word(1),
                Modulo | Xor | Complement | Low => word(0),
                Divides | Le | Eq | All | Some => vec![1],
                Negate => tag(1, 1),
                Increment | FullIncrement => tag(1, 0),
                Decrement | FullDecrement => tag(0, m - 1),
                IsZero | IsOne | Lt => vec![0],
                ParseSequence => cat(&[0], &[1; 17]),
                _ => word(m),
            };
            let input = vec![1; CORE_JET_IN_BITS[id as usize] as usize];

            assert_eq!(run(id, &input, 3, 5), Ok(max_want), "jet {id}");
        }
    }

    #[test]
    fn arithmetic_and_logic_with_unequal_operands() {
        use WordOp::*;

        for (id, op, width) in word_jets() {
            let m = u64::MAX >> (64 - width);
            let word = |x| bits_of(x, width);
            let tag = |b, x| cat(&[b], &word(x));
            let pair = |x, y| cat(&word(x), &word(y));
            let (input, want) = match op {
                FullSubtract => (cat(&[1], &pair(0, m)), tag(1, 0)),
                FullIncrement | FullDecrement => (tag(0, m), tag(0, m)),
                Decrement => (word(0), tag(1, m)),
                FullMultiply => (cat(&pair(m, 3), &pair(2, 5)), pair(3, 4)),
                DivMod => (pair(43, 7), pair(6, 1)),
                DivMod128 => (cat(&pair(1, 5), &word(1 << 63)), pair(2, 5)),
                Min => (pair(17, 3), word(3)),
                Max => (pair(17, 3), word(17)),
                Median => (cat(&word(17), &pair(3, 9)), word(9)),
                Ch | XorXor => (cat(&word(0), &pair(0, m)), word(m)),
                Maj => (cat(&word(0), &pair(0, m)), word(0)),
                _ => continue,
            };

            assert_eq!(run(id, &input, 7, 1), Ok(want), "jet {id}");
        }
    }

    #[test]
    fn division_by_zero_keeps_the_dividend_as_the_remainder() {
        use WordOp::*;

        for (id, op, width) in word_jets() {
            let zero = bits_of(0, width);

            for x in [0, 1, 42, u64::MAX] {
                let n = bits_of(x, width);
                let (input, want) = match op {
                    DivMod => (cat(&n, &zero), cat(&zero, &n)),
                    Divide => (cat(&n, &zero), zero.clone()),
                    Modulo => (cat(&n, &zero), n),
                    Divides => (cat(&zero, &n), vec![u8::from(x == 0)]),
                    _ => break,
                };

                assert_eq!(run(id, &input, 3, 7), Ok(want), "jet {id}");
            }
        }
    }

    #[test]
    fn parse_lock_and_sequence_boundaries() {
        for x in [0, 499_999_999, 500_000_000, u32::MAX as u64] {
            let inp = bits_of(x, 32);

            assert_eq!(
                run(JET_PARSE_LOCK, &inp, 5, 5),
                Ok(cat(&[(x >= 500_000_000) as u8], &inp))
            );
        }

        for x in [
            0,
            0x003f_abcd,
            0x0040_0000,
            0x7fff_ffff,
            0x8000_0000,
            u32::MAX as u64,
        ] {
            let inp = bits_of(x, 32);
            let want = if x >> 31 == 1 {
                cat(&[0], &inp[1..18])
            } else {
                cat(&[1, inp[9]], &inp[16..])
            };

            assert_eq!(run(JET_PARSE_SEQUENCE, &inp, 5, 5), Ok(want));
        }
    }

    #[test]
    fn scalar_io_checks_the_whole_range_and_preserves_neighbors() {
        use JetError::*;

        for w in [1, 8, 16, 32, 64] {
            let mask = u64::MAX >> (64 - w);
            assert_eq!(width_mask(w), mask);

            for p in 0..8 {
                for x in [0, 1, mask, 0x807f_01fe_0102_0304] {
                    let mut buf = [0xa5; 9];
                    let mut want = bits(&buf);
                    want[p as usize..(p + w) as usize].copy_from_slice(&bits_of(x, w));

                    assert_eq!(write_uint(&mut buf, p, w, x), Ok(()));
                    assert_eq!(read_uint(&buf, p, w), Ok(x & mask));
                    assert_eq!(bits(&buf), want);
                }
            }

            for p in [73 - w, u32::MAX - w + 1] {
                let mut buf = [0xa5; 9];

                assert_eq!(read_uint(&buf, p, w), Err(OutOfBounds));
                assert_eq!(write_uint(&mut buf, p, w, 0), Err(OutOfBounds));
                assert_eq!(buf, [0xa5; 9]);
            }
        }

        for w in [0, 2, 31, 63, 65, u32::MAX] {
            let mut buf = [0; 9];

            assert_eq!(read_uint(&buf, 0, w), Err(Unsupported));
            assert_eq!(write_uint(&mut buf, 0, w, 1), Err(Unsupported));
            assert_eq!(buf, [0; 9]);
        }
    }

    #[test]
    fn wide_arithmetic_handles_carries_and_quotient_overflow() {
        let (m, top) = (u64::MAX, 1u64 << 63);

        assert_eq!(mul_u64_wide(m, m), (m - 1, 1));
        assert_eq!(mul_u64_wide(top, 2), (1, 0));
        assert_eq!(mul_u64_wide(1 << 32, 1 << 32), (1, 0));

        for (hi, lo, d, want) in [
            (0, m, top - 1, (m, m)),
            (top, 0, top, (m, m)),
            (m, m, 0, (m, m)),
            (top - 1, m, top, (m, top - 1)),
            (m - 1, m, m, (m, m - 1)),
        ] {
            assert_eq!(div_mod_128_64(hi, lo, d), want);
        }

        for d in [top, top + 1, 0xaaaa_aaaa_5555_5555, m] {
            for q in [0, 1, 2, top - 1, top, m - 1, m] {
                let product = u128::from(q) * u128::from(d);

                let (hi, lo) = mul_u64_wide(q, d);

                assert_eq!((hi, lo), ((product >> 64) as u64, product as u64));
                assert_eq!(div_mod_128_64(hi, lo, d), (q, 0));
            }
        }
    }
}
