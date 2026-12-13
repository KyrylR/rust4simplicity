//! Field and scalar arithmetic uses little-endian limbs and reverses their order at the frame boundary.
//! Jets accept any 256-bit input and return a canonical residue, a predicate or an optional canonical root.

#![forbid(unsafe_code)]

use super::catalog::SecpOp;
use super::{JetError, read_u32s_8, write_bit, write_u32s_8};

pub(crate) type U = [u32; 8];
type Wide = [u32; 16];

pub(super) const ZERO: U = [0; 8];
pub(super) const ONE: U = [1, 0, 0, 0, 0, 0, 0, 0];
pub(crate) const P: U = [
    0xfffffc2f, 0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
];
pub(crate) const N: U = [
    0xd0364141, 0xbfd25e8c, 0xaf48a03b, 0xbaaedce6, 0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff,
];

// The complements of the field prime and group order fit in two and five limbs respectively.
const CP: U = [977, 1, 0, 0, 0, 0, 0, 0];
const CN: U = [0x2fc9bebf, 0x402da173, 0x50b75fc4, 0x45512319, 1, 0, 0, 0];

pub(super) const BETA: U = [
    0x719501ee, 0xc1396c28, 0x12f58995, 0x9cf04975, 0xac3434e9, 0x6e64479e, 0x657c0710, 0x7ae96a2b,
];
pub(super) const LAMBDA: U = [
    0x1b23bd72, 0xdf02967c, 0x20816678, 0x122e22ea, 0x8812645a, 0xa5261c02, 0xc05c30e0, 0x5363ad4c,
];

const P_MINUS_TWO: U = [
    0xfffffc2d, 0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
];
const N_MINUS_TWO: U = [
    0xd036413f, 0xbfd25e8c, 0xaf48a03b, 0xbaaedce6, 0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff,
];
const SQRT_EXP: U = [
    0xbfffff0c, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0x3fffffff,
];

#[cfg_attr(target_os = "none", inline(always))]
fn pick(bit: u32, x: U, y: U) -> U {
    let mask = 0u32.wrapping_sub(bit);
    let mut out = ZERO;
    let mut i = 0;
    while i < 8 {
        out[i] = (x[i] & mask) | (y[i] & !mask);
        i += 1;
    }

    out
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn equal(x: U, y: U) -> bool {
    let mut diff = 0;
    let mut i = 0;
    while i < 8 {
        diff |= x[i] ^ y[i];
        i += 1;
    }

    diff == 0
}

#[cfg_attr(target_os = "none", inline(always))]
fn add(x: U, y: U) -> (U, u32) {
    let mut out = ZERO;
    let mut carry = 0u32;
    let mut i = 0;
    while i < 8 {
        let v = x[i] as u64 + y[i] as u64 + carry as u64;
        out[i] = v as u32;
        carry = (v >> 32u32) as u32;
        i += 1;
    }

    (out, carry)
}

// For canonical x and y, add m back exactly when the subtraction borrowed.
// Each signed difference is in [-2^32, 2^32), so bit 63 is the borrow.
#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn sub(x: U, y: U, m: U) -> U {
    let mut out = ZERO;
    let mut borrow = 0u32;
    let mut i = 0;
    while i < 8 {
        let v = (x[i] as u64).wrapping_sub(y[i] as u64 + borrow as u64);
        out[i] = v as u32;
        borrow = (v >> 63u32) as u32;
        i += 1;
    }

    pick(borrow, add(out, m).0, out)
}

// With `R = 2^256` and `c = R - m`, one subtraction suffices for `top * R + x < 2m`.
// The 257th bit still forces a subtraction when `x + c` does not carry.
#[cfg_attr(target_os = "none", inline(always))]
fn reduce(x: U, top: u32, c: U) -> U {
    let (t, carry) = add(x, c);
    pick(top | carry, t, x)
}

#[cfg_attr(target_os = "none", inline(always))]
fn add_mod(x: U, y: U, c: U) -> U {
    let (sum, top) = add(reduce(x, 0, c), reduce(y, 0, c));
    reduce(sum, top, c)
}

#[cfg_attr(target_os = "none", inline(always))]
fn lo(t: Wide) -> U {
    [t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7]]
}

#[cfg_attr(target_os = "none", inline(always))]
fn hi(t: Wide) -> U {
    [t[8], t[9], t[10], t[11], t[12], t[13], t[14], t[15]]
}

// Compute `seed + a * (b mod B^rows)` with `B = 2^32` and at most eight rows.
// A column fits in a `u64` because `(B - 1)^2 + 2(B - 1) = B^2 - 1`.
#[cfg_attr(target_os = "none", inline(always))]
fn mac(seed: U, a: U, b: U, rows: usize) -> Wide {
    let mut t = [0; 16];
    let mut k = 0;
    while k < 8 {
        t[k] = seed[k];
        k += 1;
    }

    let mut i = 0;
    while i < 8 && i < rows {
        let mut carry = 0u32;
        let mut j = 0;
        while j < 8 {
            let v = a[j] as u64 * b[i] as u64 + t[i + j] as u64 + carry as u64;
            t[i + j] = v as u32;
            carry = (v >> 32u32) as u32;
            j += 1;
        }
        t[i + 8] = carry;
        i += 1;
    }

    t
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn mul_wide(x: U, y: U) -> Wide {
    mac(ZERO, x, y, 8)
}

// Each fold replaces `L + R * H` with `L + c * H`.
// The first leaves `H <= c` and the second brings the value below `R + c^2 < 3R`.
// One row then suffices for the final fold, giving less than `R + 2c < 2m` for either modulus.
#[cfg_attr(target_os = "none", inline(always))]
fn mul_mod(x: U, y: U, c: U, rows: usize) -> U {
    let t = mul_wide(x, y);
    let u = mac(lo(t), hi(t), c, rows);
    let v = mac(lo(u), hi(u), c, rows);
    let w = mac(lo(v), c, hi(v), 1);

    reduce(lo(w), w[8], c)
}

// Always square and multiply for all 256 bits, including leading zeroes.
fn pow_mod(x: U, exp: U, c: U, rows: usize) -> U {
    let mut r = ONE;
    let mut i = 256usize;
    while i > 0 {
        i -= 1;
        let sq = mul_mod(r, r, c, rows);
        let prod = mul_mod(sq, x, c, rows);
        r = pick((exp[i / 32] >> (i % 32)) & 1, prod, sq);
    }

    r
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn fe_normalize(x: U) -> U {
    reduce(x, 0, CP)
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn fe_negate(x: U) -> U {
    sub(ZERO, fe_normalize(x), P)
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn fe_add(x: U, y: U) -> U {
    add_mod(x, y, CP)
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn fe_multiply(x: U, y: U) -> U {
    mul_mod(x, y, CP, 2)
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn fe_square(x: U) -> U {
    fe_multiply(x, x)
}

pub(crate) fn fe_multiply_beta(x: U) -> U {
    fe_multiply(x, BETA)
}

pub(crate) fn fe_invert(x: U) -> U {
    pow_mod(x, P_MINUS_TWO, CP, 2)
}

pub(super) fn root_power(x: U) -> U {
    pow_mod(x, SQRT_EXP, CP, 2)
}

// The even exponent `(p + 1) / 4` selects the root that is itself a square, as in C.
// The square check also accepts zero.
pub(crate) fn fe_square_root(x: U) -> Option<U> {
    let r = root_power(x);

    if equal(fe_square(r), fe_normalize(x)) {
        Some(r)
    } else {
        None
    }
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn fe_is_zero(x: U) -> bool {
    equal(fe_normalize(x), ZERO)
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn fe_is_odd(x: U) -> bool {
    fe_normalize(x)[0] & 1 != 0
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn scalar_normalize(x: U) -> U {
    reduce(x, 0, CN)
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn scalar_negate(x: U) -> U {
    sub(ZERO, scalar_normalize(x), N)
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn scalar_add(x: U, y: U) -> U {
    add_mod(x, y, CN)
}

pub(crate) fn scalar_multiply(x: U, y: U) -> U {
    mul_mod(x, y, CN, 5)
}

pub(crate) fn scalar_square(x: U) -> U {
    scalar_multiply(x, x)
}

pub(crate) fn scalar_multiply_lambda(x: U) -> U {
    scalar_multiply(x, LAMBDA)
}

pub(crate) fn scalar_invert(x: U) -> U {
    pow_mod(x, N_MINUS_TWO, CN, 5)
}

#[cfg_attr(target_os = "none", inline(always))]
pub(crate) fn scalar_is_zero(x: U) -> bool {
    equal(scalar_normalize(x), ZERO)
}

pub(crate) fn reverse_words(x: U) -> U {
    [x[7], x[6], x[5], x[4], x[3], x[2], x[1], x[0]]
}

// The dispatcher checks both ranges, including the 256 unused cells of an absent root.
// Read both operands before writing a tag that might overlap them.
pub(super) fn exec_secp(
    op: SecpOp,
    bits: u32,
    cells: &mut [u8],
    r: u32,
    w: u32,
) -> Result<(), JetError> {
    let x = reverse_words(checked!(a: read_u32s_8(cells, r)));
    let y = if bits == 512 {
        reverse_words(checked!(b: read_u32s_8(cells, r.wrapping_add(256))))
    } else {
        ZERO
    };

    write_result(op, x, y, cells, w)
}

fn write_result(op: SecpOp, x: U, y: U, cells: &mut [u8], w: u32) -> Result<(), JetError> {
    use SecpOp::*;

    let out = match op {
        FeNormalize => fe_normalize(x),
        FeNegate => fe_negate(x),
        FeAdd => fe_add(x, y),
        FeSquare => fe_square(x),
        FeMultiply => fe_multiply(x, y),
        FeMultiplyBeta => fe_multiply_beta(x),
        FeInvert => fe_invert(x),
        FeSquareRoot => {
            let Some(root) = fe_square_root(x) else {
                return write_bit(cells, w, 0);
            };

            checked!(write_bit(cells, w, 1));
            return write_u32s_8(cells, w.wrapping_add(1), reverse_words(root));
        }
        FeIsZero => return write_bit(cells, w, fe_is_zero(x) as u8),
        FeIsOdd => return write_bit(cells, w, fe_is_odd(x) as u8),
        ScalarNormalize => scalar_normalize(x),
        ScalarNegate => scalar_negate(x),
        ScalarAdd => scalar_add(x, y),
        ScalarSquare => scalar_square(x),
        ScalarMultiply => scalar_multiply(x, y),
        ScalarMultiplyLambda => scalar_multiply_lambda(x),
        ScalarInvert => scalar_invert(x),
        ScalarIsZero => return write_bit(cells, w, scalar_is_zero(x) as u8),
    };

    write_u32s_8(cells, w, reverse_words(out))
}

#[cfg(test)]
mod tests {
    use crate::jets::core::*;
    use crate::jets::tests::{FIELD, ORDER, cat, offset, run, small};
    use crate::test_arena::{bits, hex32};

    #[test]
    fn field_and_scalar_jets_reduce_at_their_own_modulus() {
        let (zero, one, two, max) = (small(0), small(1), small(2), bits(&[0xff; 32]));
        let cases = [
            (
                FIELD,
                [
                    JET_FE_NORMALIZE,
                    JET_FE_NEGATE,
                    JET_FE_ADD,
                    JET_FE_SQUARE,
                    JET_FE_MULTIPLY,
                    JET_FE_MULTIPLY_BETA,
                    JET_FE_INVERT,
                    JET_FE_IS_ZERO,
                ],
                "00000000000000000000000000000000000000000000000000000001000003d0",
                "000000000000000000000000000000000000000000000001000007a0000e8900",
                "7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee",
                "7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffe18",
            ),
            (
                ORDER,
                [
                    JET_SCALAR_NORMALIZE,
                    JET_SCALAR_NEGATE,
                    JET_SCALAR_ADD,
                    JET_SCALAR_SQUARE,
                    JET_SCALAR_MULTIPLY,
                    JET_SCALAR_MULTIPLY_LAMBDA,
                    JET_SCALAR_INVERT,
                    JET_SCALAR_IS_ZERO,
                ],
                "000000000000000000000000000000014551231950b75fc4402da1732fc9bebe",
                "9d671cd581c69bc5e697f5e45bcd07c3e972508f6d0e38f00911af2e084453c3",
                "5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72",
                "7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a1",
            ),
        ];
        for (modulus, ops, residue, square, factor, half) in cases {
            let [norm, neg, add, sq, mul, scale, inv, is_zero] = ops;
            let m = hex32(modulus);
            let minus_one = offset(m, -1);
            let minus_two = offset(m, -2);
            let above = offset(m, 1);
            let [residue, square, factor, half] =
                [residue, square, factor, half].map(|h| bits(&hex32(h)));

            for (r, w) in [(0, 0), (7, 3), (3, 11), (5, 261), (7, 529)] {
                let jet = |id, input: &[u8]| run(id, input, r, w).unwrap();

                for x in [&zero, &bits(&m)] {
                    for id in [norm, neg, inv] {
                        assert_eq!(jet(id, x), zero, "jet {id}");
                    }
                    assert_eq!(jet(is_zero, x), [1]);
                }

                assert_eq!(jet(is_zero, &above), [0]);
                assert_eq!(jet(norm, &above), one);
                assert_eq!(jet(norm, &max), residue);
                assert_eq!(jet(neg, &above), minus_one);
                assert_eq!(jet(add, &cat(&minus_one, &minus_one)), minus_two);
                assert_eq!(jet(add, &cat(&minus_one, &above)), zero);
                assert_eq!(jet(sq, &max), square);
                assert_eq!(jet(mul, &cat(&max, &max)), square);
                assert_eq!(jet(mul, &cat(&minus_one, &minus_one)), one);
                assert_eq!(jet(mul, &cat(&two, &minus_one)), minus_two);
                assert_eq!(jet(inv, &two), half);

                // Both endomorphism factors are nontrivial cube roots of unity.
                let scaled = jet(scale, &above);
                assert_eq!(scaled, factor);
                assert_eq!(jet(scale, &jet(scale, &scaled)), one);
            }
        }
    }

    #[test]
    fn square_roots_and_parity_use_reduced_inputs() {
        let max = bits(&[0xff; 32]);
        let p = hex32(FIELD);

        for (x, y) in [
            (small(0), small(0)),
            (bits(&p), small(0)),
            (small(1), small(1)),
            (offset(p, 1), small(1)),
            (small(4), small(2)),
            (small(9), offset(p, -3)),
        ] {
            for (r, w) in [(1, 1), (5, 3), (3, 7)] {
                assert_eq!(run(JET_FE_SQUARE_ROOT, &x, r, w), Ok(cat(&[1], &y)));
            }
        }

        for x in [small(3), small(7), offset(p, -1)] {
            assert_eq!(run(JET_FE_SQUARE_ROOT, &x, 6, 5), Ok(cat(&[0], &x)));
        }

        for (x, odd) in [(bits(&p), 0), (offset(p, 1), 1), (max, 0)] {
            assert_eq!(run(JET_FE_IS_ODD, &x, 7, 7), Ok(vec![odd]));
        }
    }
}
