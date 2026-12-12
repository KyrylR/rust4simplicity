//! Field and scalar arithmetic in ordinary little-endian limbs. Frame words
//! have the opposite order. Each field or scalar jet accepts any 256-bit input
//! and returns a canonical residue, predicate or optional canonical root.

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
const CP: U = [977, 1, 0, 0, 0, 0, 0, 0];
const CN: U = [0x2fc9bebf, 0x402da173, 0x50b75fc4, 0x45512319, 1, 0, 0, 0];
const BETA: U = [
    0x719501ee, 0xc1396c28, 0x12f58995, 0x9cf04975, 0xac3434e9, 0x6e64479e, 0x657c0710, 0x7ae96a2b,
];
const LAMBDA: U = [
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
// R = 2^256, c = R - m. Subtract m once from top*R + x < 2m if
// necessary. The 257th bit matters even when x + c does not carry.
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
// seed + a * (b mod B^rows), where B = 2^32 and rows <= 8. A column
// fits in u64 since (B-1)^2 + (B-1) + (B-1) = B^2-1.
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
// Replace L + R*H by L + c*H. After one fold H <= c and after two
// the value is below R + c^2 < 3R. Hence one row suffices for the
// last fold, whose result is below R + 2c < 2m for both moduli.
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

// (p+1)/4 is even. C selects the root which is itself a square,
// with no parity adjustment. Zero also passes the square check.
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

// The dispatcher has checked both complete ranges, including the 256
// skipped cells of a left sum. Read both operands before writing any tag.
pub(super) fn exec_secp(
    op: SecpOp,
    bits: u32,
    cells: &mut [u8],
    r: u32,
    w: u32,
) -> Result<(), JetError> {
    let x = match read_u32s_8(cells, r) {
        Ok(a) => reverse_words(a),
        Err(e) => return Err(e),
    };
    let y = if bits == 512 {
        match read_u32s_8(cells, r.wrapping_add(256)) {
            Ok(b) => reverse_words(b),
            Err(e) => return Err(e),
        }
    } else {
        ZERO
    };
    write_result(op, x, y, cells, w)
}

fn write_result(op: SecpOp, x: U, y: U, cells: &mut [u8], w: u32) -> Result<(), JetError> {
    let out = match op {
        SecpOp::FeNormalize => fe_normalize(x),
        SecpOp::FeNegate => fe_negate(x),
        SecpOp::FeAdd => fe_add(x, y),
        SecpOp::FeSquare => fe_square(x),
        SecpOp::FeMultiply => fe_multiply(x, y),
        SecpOp::FeMultiplyBeta => fe_multiply_beta(x),
        SecpOp::FeInvert => fe_invert(x),
        SecpOp::FeSquareRoot => match fe_square_root(x) {
            None => return write_bit(cells, w, 0),
            Some(root) => {
                if let Err(e) = write_bit(cells, w, 1) {
                    return Err(e);
                }
                return write_u32s_8(cells, w.wrapping_add(1), reverse_words(root));
            }
        },
        SecpOp::FeIsZero => return write_bit(cells, w, fe_is_zero(x) as u8),
        SecpOp::FeIsOdd => return write_bit(cells, w, fe_is_odd(x) as u8),
        SecpOp::ScalarNormalize => scalar_normalize(x),
        SecpOp::ScalarNegate => scalar_negate(x),
        SecpOp::ScalarAdd => scalar_add(x, y),
        SecpOp::ScalarSquare => scalar_square(x),
        SecpOp::ScalarMultiply => scalar_multiply(x, y),
        SecpOp::ScalarMultiplyLambda => scalar_multiply_lambda(x),
        SecpOp::ScalarInvert => scalar_invert(x),
        SecpOp::ScalarIsZero => return write_bit(cells, w, scalar_is_zero(x) as u8),
    };
    write_u32s_8(cells, w, reverse_words(out))
}
