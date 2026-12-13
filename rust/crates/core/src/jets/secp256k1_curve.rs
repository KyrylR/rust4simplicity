//! secp256k1 jets operate on public inputs.
//! The wire format exposes every Jacobian coordinate, including the denominator chosen by Strauss multiplication.

#![forbid(unsafe_code)]

use super::catalog::CurveOp;
use super::secp256k1_arith::{
    N, ONE, P, U, ZERO, equal, fe_add as add, fe_invert, fe_is_odd, fe_multiply as mul,
    fe_multiply_beta, fe_negate as neg, fe_normalize, fe_square as sq, fe_square_root, mul_wide,
    reverse_words, root_power, scalar_add, scalar_multiply, scalar_multiply_lambda, scalar_negate,
    scalar_normalize, sub,
};
use super::{JetError, read_bit, read_bytes_64, read_u32s_8, write_bit, write_u32s_8};
use crate::sha256;

type Affine = (U, U);
// Each signed digit pairs its magnitude with a negative flag.
type Digit = (u16, bool);
type Table = [Affine; 8];

#[derive(Clone, Copy)]
struct Jacobian(Affine, U);

const INFINITY: Jacobian = Jacobian((ZERO, ZERO), ZERO);
const SEVEN: U = [7, 0, 0, 0, 0, 0, 0, 0];

fn cube(x: U) -> U {
    mul(sq(x), x)
}

fn on_curve(Jacobian((x, y), z): Jacobian) -> bool {
    formula::on_curve!(x, y, mul(SEVEN, sq(cube(z))), sq, cube, add, equal)
}

fn decompress(odd: bool, x: U) -> Option<Affine> {
    let Some(y) = fe_square_root(add(cube(x), SEVEN)) else {
        return None;
    };

    Some((x, if fe_is_odd(y) == odd { y } else { neg(y) }))
}

fn negate((x, y): Affine) -> Affine {
    formula::negate!(x, y, neg)
}

fn scale_xy((x, y): Affine, c: U) -> Affine {
    // Mixed additions already have the first operand at the required scale.
    if equal(c, ONE) {
        return (x, y);
    }

    // Scale the two numerators by the square and cube, respectively.
    formula::scale!(x, y, c, sq, mul)
}

fn normalize(Jacobian(xy, z): Jacobian) -> Option<Affine> {
    if equal(z, ZERO) {
        None
    } else {
        Some(scale_xy(xy, fe_invert(z)))
    }
}

fn double(Jacobian((x, y), z): Jacobian) -> Jacobian {
    if equal(z, ZERO) {
        return INFINITY;
    }

    // The integer `(p + 3) / 2` represents `3 / 2` in the field and avoids division in the tangent formula.
    const THREE_HALVES: U = formula::three_halves!();

    // Finite inputs with `y = 0` retain the computed X and Y coordinates.
    formula::double! {
        (x, y, z), THREE_HALVES;
        (mul, sq, add, neg);
        (add, neg, mul, Jacobian)
    }
}

// Return the Z ratio first, as in `gej_ge_add_ex`.
// The order of the infinity checks matters when both Z coordinates vanish but the numerators differ.
fn add_ex(a: Jacobian, b: Jacobian) -> (U, Jacobian) {
    let Jacobian(left, z1) = a;
    let Jacobian(right, z2) = b;

    formula::add_ex! {
        // Cross-scaling gives both points the denominator `z1 * z2` without an inversion.
        z1, z2;
        scale_xy(left, z2),
        scale_xy(right, z1);
        (equal, sub, sq, mul, add);

        // Preserve the other point verbatim, including noncanonical representations of infinity.
        (ZERO, b),
        (ONE, a);

        // For equal scaled X coordinates, doubling keeps the left scale and cancellation clears every coordinate.
        (left.1, double(a)),
        (ZERO, INFINITY);

        // Separate final operations let the ABI write coordinates in place and reuse X for Y and the ratio for Z.
        (sub, sub, mul, mul);
        Jacobian
    }
}

fn mixed_add(a: Jacobian, b: Affine) -> Jacobian {
    add_ex(a, Jacobian(b, ONE)).1
}

fn equiv(Jacobian(xy, z): Jacobian, b: Jacobian) -> bool {
    let neg = Jacobian(negate(xy), z);
    formula::equiv!(neg, b, add_ex, (_, Jacobian(_, sum_z)), sum_z, equal)
}

// Round k*g / 2^384 to the nearest integer, including the carry at bit 383.
fn rounded_product(k: U, g: U) -> U {
    let t = mul_wide(k, g);
    scalar_add(
        [t[12], t[13], t[14], t[15], 0, 0, 0, 0],
        [t[11] >> 31u32, 0, 0, 0, 0, 0, 0, 0],
    )
}

// The signed representatives of both GLV components fit in 128 bits.
fn split_lambda(k: U) -> (U, U) {
    const G1: U = [
        0x45dbb031, 0xe893209a, 0x71e8ca7f, 0x3daa8a14, 0x9284eb15, 0xe86c90e4, 0xa7d46bcd,
        0x3086d221,
    ];
    const G2: U = [
        0x8ac47f71, 0x1571b4ae, 0x9df506c6, 0x221208ac, 0x0abfe4c4, 0x6f547fa9, 0x010e8828,
        0xe4437ed6,
    ];
    const MINUS_B1: U = [0x0abfe4c3, 0x6f547fa9, 0x010e8828, 0xe4437ed6, 0, 0, 0, 0];
    const MINUS_B2: U = [
        0x3db1562c, 0xd765cda8, 0x0774346d, 0x8a280ac5, 0xfffffffe, 0xffffffff, 0xffffffff,
        0xffffffff,
    ];

    let w = scalar_add(
        scalar_multiply(rounded_product(k, G1), MINUS_B1),
        scalar_multiply(rounded_product(k, G2), MINUS_B2),
    );
    (sub(k, scalar_multiply_lambda(w), N), w)
}

// Use width 5 for the variable point and 15 for each generator half.
// Each nonzero digit consumes a whole window and position 128 absorbs the last carry.
fn wnaf(k: U, generator: bool) -> [Digit; 129] {
    let negative = k[7] >> 31u32 != 0;
    let s = if negative { scalar_negate(k) } else { k };
    let radix = if generator { 32768u32 } else { 32u32 };

    let mut out = [(0, false); 129];
    let mut carry = 0u32;
    let mut i = 0usize;
    while i < 129 {
        let j = i / 32;
        let pair = s[j] as u64 | ((s[j + 1] as u64) << 32u32);
        let bits = (pair >> (i % 32)) as u32;
        if bits & 1 == carry {
            i += 1;
        } else {
            let word = (bits & (radix - 1)).wrapping_add(carry);
            let high = word >= radix / 2;
            carry = high as u32;
            let mag = if high { radix.wrapping_sub(word) } else { word };
            out[i] = (mag as u16, negative != high);
            i += if generator { 15 } else { 5 };
        }
    }

    out
}

// Build a,3a,...,15a on the isomorphic curve where 2a has Z = 1.
// Suffix products of the addition ratios bring every entry to the last Z.
fn odd_multiples(a: Jacobian) -> (Table, U) {
    let Jacobian(d, c) = double(a);
    let mut q = Jacobian(scale_xy(a.0, c), a.1);
    let mut table = [q.0; 8];
    let mut ratios = [ZERO; 8];

    let mut i = 1;
    while i < 8 {
        let (ratio, next) = add_ex(q, Jacobian(d, ONE));
        q = next;
        ratios[i] = ratio;
        table[i] = q.0;
        i += 1;
    }

    let mut suffix = ONE;
    let mut j = 7;
    while j > 0 {
        suffix = mul(suffix, ratios[j]);
        j -= 1;
        table[j] = scale_xy(table[j], suffix);
    }

    (table, mul(q.1, c))
}

fn add_digit(r: Jacobian, (mag, negative): Digit, table: &Table, lambda: bool) -> Jacobian {
    let index = (mag / 2) as usize;
    if mag == 0 || index >= 8 {
        return r;
    }

    let (x, y) = table[index];
    mixed_add(
        r,
        (
            if lambda { fe_multiply_beta(x) } else { x },
            if negative { neg(y) } else { y },
        ),
    )
}

// Reconstruct a single affine entry on demand to avoid two 8192-entry generator tables.
// Only the normalized point enters Strauss multiplication.
fn add_generator(r: Jacobian, (mag, negative): Digit, base: Affine, z: U) -> Jacobian {
    if mag == 0 {
        return r;
    }

    let mut q = INFINITY;
    let mut i = 14u32;
    while i > 0 {
        i -= 1;
        q = double(q);
        if (mag >> i) & 1 != 0 {
            q = mixed_add(q, base);
        }
    }

    let xy = scale_xy(q.0, mul(fe_invert(q.1), z));
    mixed_add(r, if negative { negate(xy) } else { xy })
}

// Compute `k * a + g * G` in single-point Strauss order using `H = 2^128 * G` for the high half.
fn ecmult(k: U, a: Jacobian, g: U) -> Jacobian {
    const G: Affine = (
        [
            0x16f81798, 0x59f2815b, 0x2dce28d9, 0x029bfcdb, 0xce870b07, 0x55a06295, 0xf9dcbbac,
            0x79be667e,
        ],
        [
            0xfb10d4b8, 0x9c47d08f, 0xa6855419, 0xfd17b448, 0x0e1108a8, 0x5da4fbfc, 0x26a3c465,
            0x483ada77,
        ],
    );
    const H: Affine = (
        [
            0x9ec4c0da, 0x1b7b444c, 0x723ea335, 0xe88c5678, 0x981f162e, 0x9239c1ad, 0xf63b5f33,
            0x8f68b9d2,
        ],
        [
            0x501fff82, 0xf23cbf79, 0x95510bfd, 0xbbea2cfe, 0xb6be215d, 0xde1d90c2, 0xba063986,
            0x662a9f2d,
        ],
    );

    let k = scalar_normalize(k);
    let g = scalar_normalize(g);
    let ((table, z), (v, w)) = if equal(k, ZERO) || equal(a.1, ZERO) {
        (([(ZERO, ZERO); 8], ONE), (ZERO, ZERO))
    } else {
        (odd_multiples(a), split_lambda(k))
    };

    let da = wnaf(v, false);
    let db = wnaf(w, false);
    let dg = wnaf([g[0], g[1], g[2], g[3], 0, 0, 0, 0], true);
    let dh = wnaf([g[4], g[5], g[6], g[7], 0, 0, 0, 0], true);

    let mut r = INFINITY;
    let mut i = 129;
    while i > 0 {
        i -= 1;
        r = add_digit(double(r), da[i], &table, false);
        r = add_digit(r, db[i], &table, true);
        r = add_generator(r, dg[i], G, z);
        r = add_generator(r, dh[i], H, z);
    }

    Jacobian(r.0, mul(r.1, z))
}

// The third candidate in the Fouque–Tibouchi map uses the power result directly.
// The sign follows the reduced input, independently of the root's parity.
fn swu(t: U) -> Affine {
    const NEG_C: U = [
        0xe32a03dd, 0x8272d850, 0x25eb132b, 0x39e092ea, 0x586869d3, 0xdcc88f3d, 0xcaf80e20,
        0xf5d2d456,
    ];
    const D: U = [
        0x8e6afa40, 0x3ec693d6, 0xed0a766a, 0x630fb68a, 0x53cbcb16, 0x919bb861, 0x9a83f8ef,
        0x851695d4,
    ];

    let u = sq(t);
    let w = add(u, [8, 0, 0, 0, 0, 0, 0, 0]);
    let v = neg(add(u, add(u, u)));
    let j = fe_invert(mul(w, v));
    let a = add(D, mul(mul(NEG_C, u), mul(v, j)));
    let b = neg(add(a, ONE));

    let xy = match fe_square_root(add(cube(a), SEVEN)) {
        Some(y) => (a, y),
        None => match fe_square_root(add(cube(b), SEVEN)) {
            Some(y) => (b, y),
            None => {
                let c = add(ONE, mul(cube(w), j));
                (c, root_power(add(cube(c), SEVEN)))
            }
        },
    };

    if fe_is_odd(t) { negate(xy) } else { xy }
}

fn bytes(x: U) -> [u8; 32] {
    sha256::state_to_bytes(reverse_words(x))
}

/// Add a canonical scalar times G to the even lift of an x-only key.
/// Both inputs are raw, big-endian encodings, before modular reduction.
pub(super) fn tweak_add(key: &[u8; 32], tweak: &[u8; 32]) -> Result<[u8; 32], JetError> {
    let x = reverse_words(sha256::bytes_to_state(key));
    let t = reverse_words(sha256::bytes_to_state(tweak));
    if !equal(x, fe_normalize(x)) || !equal(t, scalar_normalize(t)) {
        return Err(JetError::Failed);
    }

    let Some(p) = decompress(false, x) else {
        return Err(JetError::Failed);
    };

    match normalize(ecmult(ONE, Jacobian(p, ONE), t)) {
        Some((out, _)) => Ok(bytes(out)),
        None => Err(JetError::Failed),
    }
}

fn generation_hash(prefix: &[u8; 16], key: &[u8; 32]) -> U {
    let mut block = [0; 64];

    let mut i = 0;
    while i < 16 {
        block[i] = prefix[i];
        i += 1;
    }

    let mut j = 0;
    while j < 32 {
        block[16 + j] = key[j];
        j += 1;
    }

    reverse_words(sha256::finalize(sha256::IV, block, 48))
}

fn map_hashes(a: U, b: U) -> Result<Affine, JetError> {
    if !equal(fe_normalize(a), a) || !equal(fe_normalize(b), b) {
        return Err(JetError::Failed);
    }

    // C clears both affine coordinates if the two points cancel.
    let Jacobian(xy, z) = mixed_add(Jacobian(swu(a), ONE), swu(b));
    Ok(scale_xy(xy, fe_invert(z)))
}

fn hash_to_curve(seed: U) -> Result<Affine, JetError> {
    let key = bytes(seed);
    map_hashes(
        generation_hash(b"1st generation: ", &key),
        generation_hash(b"2nd generation: ", &key),
    )
}

fn signature_hash(msg: &[u8; 64]) -> U {
    let iv = sha256::bip340_tag(b"Simplicity\x1fSignature");
    reverse_words(sha256::finalize(sha256::compress(iv, msg), [0; 64], 128))
}

fn challenge(r: U, pk: U, msg: U) -> U {
    let iv = sha256::bip340_tag(b"BIP0340/challenge");
    let state = sha256::compress_2x32(iv, &bytes(r), &bytes(pk));

    let message = bytes(msg);
    let mut block = [0; 64];
    let mut i = 0;
    while i < 32 {
        block[i] = message[i];
        i += 1;
    }

    reverse_words(sha256::finalize(state, block, 160))
}

fn bip_0340_verify(pk: U, msg: U, r: U, s: U) -> bool {
    if !equal(fe_normalize(pk), pk) || !equal(fe_normalize(r), r) || !equal(scalar_normalize(s), s)
    {
        return false;
    }

    let Some(p) = decompress(false, pk) else {
        return false;
    };

    let k = scalar_negate(challenge(r, pk, msg));
    match normalize(ecmult(k, Jacobian(p, ONE), s)) {
        Some((x, y)) => equal(x, r) && !fe_is_odd(y),
        None => false,
    }
}

fn linear_verify(k: U, a: Affine, g: U, b: Affine) -> bool {
    on_curve(Jacobian(a, ONE))
        && on_curve(Jacobian(b, ONE))
        && equiv(ecmult(k, Jacobian(a, ONE), g), Jacobian(b, ONE))
}

fn raw(cells: &[u8], r: u32) -> Result<U, JetError> {
    Ok(reverse_words(checked!(read_u32s_8(cells, r))))
}

fn field(cells: &[u8], r: u32) -> Result<U, JetError> {
    Ok(fe_normalize(checked!(raw(cells, r))))
}

fn affine(cells: &[u8], r: u32) -> Result<Affine, JetError> {
    Ok((
        checked!(field(cells, r)),
        checked!(field(cells, r.wrapping_add(256))),
    ))
}

fn jacobian(cells: &[u8], r: u32) -> Result<Jacobian, JetError> {
    Ok(Jacobian(
        checked!(affine(cells, r)),
        checked!(field(cells, r.wrapping_add(512))),
    ))
}

fn compressed(cells: &[u8], r: u32) -> Result<Option<Affine>, JetError> {
    let odd = checked!(read_bit(cells, r)) != 0;
    Ok(decompress(odd, checked!(field(cells, r.wrapping_add(1)))))
}

fn write_affine(cells: &mut [u8], w: u32, (x, y): Affine) -> Result<(), JetError> {
    checked!(write_u32s_8(cells, w, reverse_words(x)));
    write_u32s_8(cells, w.wrapping_add(256), reverse_words(y))
}

fn write_optional(cells: &mut [u8], w: u32, point: Option<Affine>) -> Result<(), JetError> {
    match point {
        None => write_bit(cells, w, 0),
        Some(xy) => {
            checked!(write_bit(cells, w, 1));
            write_affine(cells, w.wrapping_add(1), xy)
        }
    }
}

fn write_jacobian(cells: &mut [u8], w: u32, Jacobian(xy, z): Jacobian) -> Result<(), JetError> {
    checked!(write_affine(cells, w, xy));
    write_u32s_8(cells, w.wrapping_add(512), reverse_words(z))
}

fn verify(valid: bool) -> Result<(), JetError> {
    if valid { Ok(()) } else { Err(JetError::Failed) }
}

// The caller has checked both ranges.
// Read every operand and resolve every possible failure before an overlapping write.
pub(super) fn exec_curve(op: CurveOp, cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    use CurveOp::*;

    let result = match op {
        GejInfinity => INFINITY,
        GejRescale => {
            let Jacobian(xy, z) = checked!(jacobian(cells, r));
            let c = checked!(field(cells, r.wrapping_add(768)));
            Jacobian(scale_xy(xy, c), mul(z, c))
        }
        GejNormalize => {
            let a = checked!(jacobian(cells, r));
            return write_optional(cells, w, normalize(a));
        }
        GejNegate => {
            let Jacobian(xy, z) = checked!(jacobian(cells, r));
            Jacobian(negate(xy), z)
        }
        GeNegate => {
            let a = checked!(affine(cells, r));
            return write_affine(cells, w, negate(a));
        }
        GejDouble => double(checked!(jacobian(cells, r))),
        GejAdd | GejEquiv => {
            let a = checked!(jacobian(cells, r));
            let b = checked!(jacobian(cells, r.wrapping_add(768)));

            if let GejEquiv = op {
                return write_bit(cells, w, equiv(a, b) as u8);
            }
            add_ex(a, b).1
        }
        GejGeAddEx | GejGeAdd | GejGeEquiv => {
            let a = checked!(jacobian(cells, r));
            let b = Jacobian(checked!(affine(cells, r.wrapping_add(768))), ONE);

            if let GejGeEquiv = op {
                return write_bit(cells, w, equiv(a, b) as u8);
            }

            let (ratio, sum) = add_ex(a, b);
            if let GejGeAddEx = op {
                checked!(write_u32s_8(cells, w, reverse_words(ratio)));
                return write_jacobian(cells, w.wrapping_add(256), sum);
            }
            sum
        }
        GejIsInfinity => {
            let a = checked!(jacobian(cells, r));
            return write_bit(cells, w, equal(a.1, ZERO) as u8);
        }
        GejXEquiv => {
            let x = checked!(field(cells, r));
            let Jacobian((u, _), z) = checked!(jacobian(cells, r.wrapping_add(256)));

            let same = !equal(z, ZERO) && equal(mul(x, sq(z)), u);
            return write_bit(cells, w, same as u8);
        }
        GejYIsOdd => {
            let odd = match normalize(checked!(jacobian(cells, r))) {
                Some((_, y)) => fe_is_odd(y),
                None => false,
            };
            return write_bit(cells, w, odd as u8);
        }
        GejIsOnCurve => {
            let a = checked!(jacobian(cells, r));
            return write_bit(cells, w, on_curve(a) as u8);
        }
        GeIsOnCurve => {
            let a = checked!(affine(cells, r));
            return write_bit(cells, w, on_curve(Jacobian(a, ONE)) as u8);
        }
        Decompress => {
            let a = checked!(compressed(cells, r));
            return write_optional(cells, w, a);
        }
        Scale | LinearCombination1 => {
            let k = checked!(raw(cells, r));
            let a = checked!(jacobian(cells, r.wrapping_add(256)));
            let g = if let Scale = op {
                ZERO
            } else {
                checked!(raw(cells, r.wrapping_add(1024)))
            };

            checked!(verify(on_curve(a)));
            ecmult(k, a, g)
        }
        Generate => ecmult(ZERO, INFINITY, checked!(raw(cells, r))),
        Swu => {
            let t = checked!(field(cells, r));
            return write_affine(cells, w, swu(t));
        }
        HashToCurve => {
            let seed = checked!(raw(cells, r));
            let xy = checked!(hash_to_curve(seed));
            return write_affine(cells, w, xy);
        }
        LinearVerify1 => {
            let k = checked!(raw(cells, r));
            let a = checked!(affine(cells, r.wrapping_add(256)));
            let g = checked!(raw(cells, r.wrapping_add(768)));
            let b = checked!(affine(cells, r.wrapping_add(1024)));

            return verify(linear_verify(k, a, g, b));
        }
        PointVerify1 => {
            let k = checked!(raw(cells, r));
            let a = checked!(compressed(cells, r.wrapping_add(256)));
            let g = checked!(raw(cells, r.wrapping_add(513)));
            let b = checked!(compressed(cells, r.wrapping_add(769)));

            return match (a, b) {
                (Some(p), Some(q)) => verify(linear_verify(k, p, g, q)),
                _ => Err(JetError::Failed),
            };
        }
        Bip0340Verify | CheckSigVerify => {
            let pk = checked!(raw(cells, r));
            let m = r.wrapping_add(256);
            let (msg, sig) = match op {
                CheckSigVerify => {
                    let data = checked!(read_bytes_64(cells, m));
                    (signature_hash(&data), m.wrapping_add(512))
                }
                _ => (checked!(raw(cells, m)), m.wrapping_add(256)),
            };
            let rx = checked!(raw(cells, sig));
            let s = checked!(raw(cells, sig.wrapping_add(256)));

            return verify(bip_0340_verify(pk, msg, rx, s));
        }
    };

    write_jacobian(cells, w, result)
}

// Both the monomorphic jet and the linked ABI instantiate the same formulas.
// The latter passes each field result directly to the next call by address.
mod formula {
    macro_rules! three_halves {
        () => {
            [
                0x7ffffe19, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
                0x7fffffff,
            ]
        };
    }

    macro_rules! negate {
        ($x:expr, $y:expr, $neg:path) => {
            ($x, $neg($y))
        };
    }

    macro_rules! on_curve {
        ($x:expr, $y:expr, $b:expr, $sq:path, $cube:path, $add:path, $equal:path) => {
            $equal($sq($y), $add($cube($x), $b))
        };
    }

    macro_rules! double {
        (($x:expr, $y:expr, $z:expr), $half:expr;
         ($mul:path, $sq:path, $add:path, $neg:path);
         ($write_x:path, $write_y:path, $write_z:path, $point:path)) => {{
            let l = $mul($half, $sq($x));
            let s = $sq($y);
            let t = $neg($mul($x, s));
            let u = $write_x($sq(l), $add(t, t));
            $point(
                (u, $write_y($add($mul(l, $add(u, t)), $sq(s)))),
                $write_z($y, $z),
            )
        }};
    }

    macro_rules! scale {
        ($x:expr, $y:expr, $c:expr, $sq:path, $mul:path) => {{
            let c2 = $sq($c);
            ($mul($x, c2), $mul($y, $mul(c2, $c)))
        }};
    }

    macro_rules! add_ex {
        ($z1:expr, $z2:expr; $left:expr, $right:expr;
         ($eq:path, $sub:path, $sq:path, $mul:path, $add:path);
         $first:expr, $second:expr; $same:expr, $opposite:expr;
         ($write_x:path, $write_y:path, $write_r:path, $write_z:path);
         $point:path) => {{
            if $eq($z1, ZERO) {
                return $first;
            }
            if $eq($z2, ZERO) {
                return $second;
            }

            let (u, s) = $left;
            let (v, t) = $right;
            let h = $sub(v, u, P);
            let i = $sub(s, t, P);
            if $eq(h, ZERO) {
                return if $eq(i, ZERO) { $same } else { $opposite };
            }

            let h2 = $sq(h);
            let h3 = $mul(h2, h);
            let q = $mul(u, h2);
            let x = $write_x($sq(i), $add(h3, $add(q, q)), P);
            let y = $write_y($mul($sub(x, q, P), i), $mul(s, h3), P);
            let ratio = $write_r(h, $z2);
            (ratio, $point((x, y), $write_z($z1, ratio)))
        }};
    }

    macro_rules! equiv {
        ($neg:expr, $b:expr, $add:path, $result:pat, $z:expr, $eq:path) => {{
            let $result = $add($neg, $b);
            $eq($z, ZERO)
        }};
    }

    pub(super) use {add_ex, double, equiv, negate, on_curve, scale, three_halves};
}

#[cfg(not(hax))]
pub mod abi {
    use super::*;

    static FIELD_ZERO: U = ZERO;
    static FIELD_ONE: U = ONE;
    static CURVE_B: U = SEVEN;
    static THREE_HALVES: U = formula::three_halves!();

    /// Field operations shared by the linked curve routines, including direct writes to caller storage.
    pub trait Field {
        fn normalize(x: &U, out: &mut U);
        fn add(x: U, y: U) -> U;
        fn mul(x: U, y: U) -> U;
        fn sq(x: U) -> U;
        fn neg(x: U) -> U;
        fn add_into(x: &U, y: &U, out: &mut U);
        fn mul_into(x: &U, y: &U, out: &mut U);
        fn neg_into(x: &U, out: &mut U);
        fn is_zero(x: &U) -> bool;
    }

    #[inline(always)]
    pub fn gej_is_infinity<F: Field>(a: &[U; 3]) -> bool {
        F::is_zero(&a[2])
    }

    #[inline(always)]
    pub fn gej_negate<F: Field>(a: &[U; 3], out: &mut [U; 3]) {
        let mut neg = |y| F::neg_into(y, &mut out[1]);
        let (x, ()) = formula::negate!(&a[0], &a[1], neg);
        F::normalize(x, &mut out[0]);
        F::normalize(&a[2], &mut out[2]);
    }

    #[inline(always)]
    pub fn ge_is_on_curve<F: Field>(a: &[U; 2]) -> bool {
        let mut x = ZERO;
        let mut y = ZERO;
        F::normalize(&a[0], &mut x);
        F::normalize(&a[1], &mut y);

        let cube = |x| F::mul(F::sq(x), x);
        let equal = |u, v| F::is_zero(&F::add(u, F::neg(v)));
        formula::on_curve!(x, y, CURVE_B, F::sq, cube, F::add, equal)
    }

    #[inline(always)]
    pub fn gej_double<F: Field>(a: &[U; 3], out: &mut [U; 3]) {
        if gej_is_infinity::<F>(a) {
            *out = [ZERO; 3];
            return;
        }

        let [x, y, z] = out;
        let mut write_x = |a, b| {
            F::add_into(&a, &b, x);
            *x
        };
        let mut write_y = |a| F::neg_into(&a, y);
        let mut write_z = |a, b| F::mul_into(&a, &b, z);
        let done = |_, _| ();

        formula::double! {
            (a[0], a[1], a[2]), THREE_HALVES;
            (F::mul, F::sq, F::add, F::neg);
            (write_x, write_y, write_z, done)
        }
    }

    /// Linked point operations used by addition and equivalence checks.
    pub trait Curve: Field {
        fn double(a: &[U; 3], out: &mut [U; 3]);
        fn negate(a: &[U; 3], out: &mut [U; 3]);
        fn sum(a: &[U; 3], b: &[U; 3], out: &mut [U; 4]);
        fn mixed(a: &[U; 3], b: &[U; 2], out: &mut [U; 4]);
    }

    #[inline(always)]
    fn copy<F: Field>(r: &U, b: &[U; 3], out: &mut [U; 4]) {
        F::normalize(r, &mut out[0]);
        F::normalize(&b[0], &mut out[1]);
        F::normalize(&b[1], &mut out[2]);
        F::normalize(&b[2], &mut out[3]);
    }

    #[inline(always)]
    pub fn gej_add<F: Curve>(a: &[U; 3], b: &[U; 3], out: &mut [U; 4]) {
        let zero = |x, _| F::is_zero(&x);
        let sub = |x, y, _| F::add(x, F::neg(y));
        let [r, x, y, z] = out;
        let mut write_x = |a, b, _| {
            F::add_into(&a, &F::neg(b), x);
            *x
        };
        let mut write_y = |a, b, _| F::add_into(&a, &F::neg(b), y);
        let write_r = |a, b| {
            let ratio = r;
            F::mul_into(&a, &b, ratio);
            &*ratio
        };
        let mut write_z = |a, b| F::mul_into(&a, b, z);
        let done = |_, _| ();

        let _ = formula::add_ex! {
            a[2], b[2];
            // Multiplication reduces the coordinates even at scale one.
            formula::scale!(a[0], a[1], b[2], F::sq, F::mul),
            formula::scale!(b[0], b[1], a[2], F::sq, F::mul);
            (zero, sub, F::sq, F::mul, F::add);
            copy::<F>(&FIELD_ZERO, b, out), copy::<F>(&FIELD_ONE, a, out);
            {
                let [ratio, point @ ..] = out;
                F::double(a, point);
                F::normalize(&a[1], ratio);
            },
            {
                let [ratio, x, y, z] = out;
                F::normalize(&FIELD_ZERO, ratio);
                F::normalize(ratio, x);
                F::normalize(ratio, y);
                F::normalize(ratio, z);
            };
            (write_x, write_y, write_r, write_z);
            done
        };
    }

    #[inline(always)]
    pub fn gej_add_ge<F: Curve>(a: &[U; 3], b: &[U; 2], out: &mut [U; 4]) {
        let mut q = [ZERO; 3];
        F::normalize(&b[0], &mut q[0]);
        F::normalize(&b[1], &mut q[1]);
        F::normalize(&FIELD_ONE, &mut q[2]);

        F::sum(a, &q, out);
    }

    #[inline(always)]
    pub fn gej_equiv<F: Curve, const N: usize>(
        a: &[U; 3],
        b: &[U; N],
        sum: fn(&[U; 3], &[U; N], &mut [U; 4]),
    ) -> bool {
        let mut neg = [ZERO; 3];
        F::negate(a, &mut neg);

        let mut out = [ZERO; 4];
        let mut add = |x, y| sum(x, y, &mut out);
        let zero = |x, _| F::is_zero(x);
        formula::equiv!(&neg, b, add, (), &out[3], zero)
    }
}

#[cfg(test)]
mod tests {
    use super::{JetError, ONE, P, ZERO, map_hashes, neg};
    use crate::jets::core::*;
    use crate::jets::tests::{FAIL, FIELD, GX, ORDER, cat, offset, run, small};
    use crate::test_arena::{bits, hex32, join};

    const GY: &str = "483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8";

    fn words_256(ws: &[&str]) -> Vec<u8> {
        ws.iter().flat_map(|s| bits(&hex32(s))).collect()
    }

    fn generator() -> (Vec<u8>, Vec<u8>) {
        let affine = words_256(&[GX, GY]);
        let jacobian = cat(&affine, &small(1));
        (affine, jacobian)
    }

    fn invalid_infinity() -> Vec<u8> {
        join(&[&small(2), &small(3), &small(0)])
    }

    #[test]
    fn jacobian_operations_preserve_wire_coordinates() {
        let (zero, one, two, infinity, bad) = (
            small(0),
            small(1),
            small(2),
            vec![0; 768],
            invalid_infinity(),
        );
        let (g, gj) = generator();
        let xy = cat(&two, &zero);
        let minus = words_256(&[
            GX,
            "b7c52588d95c3b9aa25b0403f1eef75702e84bb7597aabe663b82f6f04ef2777",
        ]);
        let doubled = words_256(&[
            "9f454b0107aa38770864610f47ea76d56da3e23fbda578b1e4750110acd96a08",
            "6ad22b093ea5991eedebfafc97ec1b694877ec67c362707f0bfd122c37f5b80d",
            GY,
        ]);
        let twist = cat(&xy, &one);
        let twist_y =
            words_256(&["fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffb57"]);
        let twist_dbl = join(&[&small(36), &twist_y, &zero]);

        for (r, w) in [(0, 0), (7, 3), (3, 11), (5, 517)] {
            let jet = |op, x: &[u8]| run(op, x, r, w).unwrap();

            assert_eq!(jet(JET_GEJ_INFINITY, &[]), infinity);
            assert_eq!(jet(JET_GEJ_RESCALE, &cat(&gj, &zero)), infinity);
            let rescaled = jet(JET_GEJ_RESCALE, &cat(&gj, &two));
            assert_eq!(jet(JET_GEJ_NORMALIZE, &rescaled), cat(&[1], &g));
            assert_eq!(jet(JET_GEJ_NORMALIZE, &bad)[0], 0);

            assert_eq!(jet(JET_GE_NEGATE, &g), minus);
            assert_eq!(jet(JET_GEJ_NEGATE, &gj), cat(&minus, &one));
            assert_eq!(jet(JET_GEJ_DOUBLE, &gj), doubled);
            assert_eq!(jet(JET_GEJ_DOUBLE, &twist), twist_dbl);
            assert_eq!(jet(JET_GEJ_DOUBLE, &bad), infinity);

            assert_eq!(jet(JET_GEJ_ADD, &cat(&infinity, &bad)), bad);
            assert_eq!(jet(JET_GEJ_ADD, &cat(&gj, &rescaled)), doubled);
            let twist_sum = jet(JET_GEJ_ADD, &cat(&twist, &gj));
            for (a, b, ratio, sum) in [
                (&bad, &g, &zero, &gj),
                (&gj, &g, &words_256(&[GY]), &doubled),
                (&gj, &minus, &zero, &infinity),
                (&twist, &xy, &zero, &twist_dbl),
                (&twist, &g, &offset(hex32(GX), -2), &twist_sum),
            ] {
                let inp = cat(a, b);
                assert_eq!(jet(JET_GEJ_GE_ADD_EX, &inp), cat(ratio, sum));
                assert_eq!(jet(JET_GEJ_GE_ADD, &inp), *sum);
            }

            assert_eq!(jet(JET_GEJ_IS_INFINITY, &bad), [1]);
            assert_eq!(jet(JET_GEJ_EQUIV, &cat(&gj, &rescaled)), [1]);
            assert_eq!(
                jet(JET_GEJ_GE_EQUIV, &join(&[&twist, &two, &small(4)])),
                [1]
            );
            assert_eq!(jet(JET_GEJ_X_EQUIV, &cat(&g[..256], &rescaled)), [1]);
            assert_eq!(jet(JET_GEJ_Y_IS_ODD, &jet(JET_GEJ_NEGATE, &rescaled)), [1]);
            assert_eq!(jet(JET_GEJ_IS_ON_CURVE, &bad), [0]);
            assert_eq!(jet(JET_GEJ_IS_ON_CURVE, &join(&[&one, &one, &zero])), [1]);
            assert_eq!(jet(JET_GE_IS_ON_CURVE, &g), [1]);
            assert_eq!(
                jet(JET_DECOMPRESS, &cat(&[1], &g[..256])),
                cat(&[1], &minus)
            );
            assert_eq!(jet(JET_DECOMPRESS, &cat(&[0], &zero))[0], 0);
        }

        assert_eq!(
            run(JET_GEJ_NORMALIZE, &bad, 4, 3),
            Ok(cat(&[0], &bad[..512]))
        );
    }

    #[test]
    fn scalar_multiplication_uses_the_strauss_denominator() {
        let (zero, one) = (small(0), small(1));
        let (_, gj) = generator();
        let jet = |op, x: &[u8]| run(op, x, 5, 9);

        assert_eq!(jet(JET_GENERATE, &one), Ok(gj.clone()));
        assert_eq!(jet(JET_GENERATE, &words_256(&[ORDER])), Ok(vec![0; 768]));

        let scaled = words_256(&[
            "2d77c168356c98be30324ed531b36cf44ac71f96e85033fb4e4c9787251b3165",
            "7038add91438f568b05b9e9771f66174b5109d394efaee75eb2acc8612ff0601",
            "b1ccf2342ab0b116f3833f1ba9c21c26de8c3a8141144c45a63f3941f7ea73ce",
        ]);
        assert_eq!(jet(JET_SCALE, &cat(&one, &gj)), Ok(scaled));

        let rescaled = jet(JET_GEJ_RESCALE, &cat(&gj, &small(3))).unwrap();
        let msb = words_256(&["8000000000000000000000000000000000000000000000000000000000000000"]);
        let combination = words_256(&[
            "d0fea01b35a9331f4a727d44f09e45253c184badc8f3c9cb5bf2bde29c494559",
            "940f3137dab93ea2871a773f09757938fedf825cde1252a122b5e72f21acd3db",
            "610b76f0d7b6fe41efeb75586023c2d35b95c33bc210a53c54155c41850e3e03",
        ]);
        assert_eq!(
            jet(
                JET_LINEAR_COMBINATION_1,
                &join(&[&msb, &rescaled, &[1; 256]])
            ),
            Ok(combination)
        );

        for b in [cat(&[0; 512], &one), invalid_infinity()] {
            let inp = cat(&zero, &b);
            assert_eq!(jet(JET_SCALE, &inp), FAIL);
            assert_eq!(jet(JET_LINEAR_COMBINATION_1, &cat(&inp, &one)), FAIL);
        }
    }

    #[test]
    fn linear_verification_checks_point_parity() {
        let jet = |op, x: &[u8]| run(op, x, 5, 9);
        let (g, _) = generator();
        let one = small(1);
        let twice = words_256(&[
            "c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5",
            "1ae168fea63dc339a3c58419466ceaeef7f632653266d0e1236431a950cfe52a",
        ]);
        let lin = |a: &[u8], b: &[u8]| join(&[&one, a, &one, b]);

        assert_eq!(jet(JET_LINEAR_VERIFY_1, &lin(&g, &twice)), Ok(vec![]));
        assert_eq!(jet(JET_LINEAR_VERIFY_1, &lin(&g, &g)), FAIL);

        let key = cat(&[0], &g[..256]);
        for (parity, expected) in [(0, Ok(vec![])), (1, FAIL)] {
            let point = cat(&[parity], &twice[..256]);
            assert_eq!(jet(JET_POINT_VERIFY_1, &lin(&key, &point)), expected);
        }
        assert_eq!(jet(JET_POINT_VERIFY_1, &lin(&[0; 257], &key)), FAIL);
    }

    #[test]
    fn secp256k1_swu_and_hash_to_curve() {
        for (op, x, a, b) in [
            (
                JET_SWU,
                0,
                "851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa40",
                "4218f20ae6c646b363db68605822fb14264ca8d2587fdd6fbc750d587e76a7ee",
            ),
            (
                JET_SWU,
                1,
                "edd1fd3e327ce90cc7a3542614289aee9682003e9cf7dcc9cf2ca9743be5aa0c",
                "0225f529ee75acafccfc456026c5e46bf80237a33924655a16f90e88085ed52a",
            ),
            (
                JET_SWU,
                9,
                "aee172d4ce7c5010db20a88f469598c1d7f7926fabb85cb5339f140387e6b494",
                "380659804de81b35098c7190e3380f9d95b2ed6c6c869e85c772bc5a7bc3d9d5",
            ),
            (
                JET_HASH_TO_CURVE,
                0,
                "eececc507afa39bcded2c67dc921115c5ebc290d85caa2eab0c61428214f5341",
                "82bce09d1e023bb9b5b34caf60e68ff432f2c99fb465b8bdebbfb0eb52c0613f",
            ),
        ] {
            assert_eq!(run(op, &small(x), 3, 7), Ok(words_256(&[a, b])));
        }
    }

    #[test]
    fn bip0340_and_check_sig_verify() {
        let pk = "f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9";
        let r = "e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca8215";
        let s = "25f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0";
        let z = "0000000000000000000000000000000000000000000000000000000000000000";
        let pk2 = "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659";
        let r2 = "fff97bd5755eeea420453a14355235d382f6472f8568a18b2f057a1460297556";
        let s2 = "3cc27944640ac607cd107ae10923d9ef7a73c643e166be5ebeafa34b1ac553e2";
        let m1 = "5e2d58d8b3bcdf1abadec7829054f90dda9805aab56c77333024b9d0a508b75c";
        let m2 = "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89";
        let bad_s = "cacf7bce81d8a36992a1cec7955e755e1d1764aadef3a09e4ee3dda38e6a12e2";
        let bip = |x, m, rv, sv| run(JET_BIP_0340_VERIFY, &words_256(&[x, m, rv, sv]), 7, 3);

        assert_eq!(bip(pk, z, r, s), Ok(vec![]));
        for (x, m, rv, sv) in [
            (pk2, m1, r2, s2),
            (pk2, m2, r2, s2),
            (FIELD, z, r, s),
            (pk, z, FIELD, s),
            (pk, z, r, ORDER),
            (GX, z, z, bad_s),
        ] {
            assert_eq!(bip(x, m, rv, sv), FAIL);
        }

        let check = |sv| run(JET_CHECK_SIG_VERIFY, &words_256(&[GX, z, z, GX, sv]), 3, 7);

        assert_eq!(
            check("2abd02f7dd82b0c9fa448d74233db010ca8aa46edce75a4e6e1f31be19854040"),
            Ok(vec![])
        );
        assert_eq!(
            check("1bdf8742f1f105e5e55bc2f477f30ecc932c535cc4afc3620ea8fca3e93486fc"),
            FAIL
        );
    }

    #[test]
    fn exceptional_generation_hashes() {
        // Supply the digests directly, without relying on a SHA-256 preimage.
        assert_eq!(map_hashes(P, ZERO), Err(JetError::Failed));
        assert_eq!(map_hashes(ZERO, P), Err(JetError::Failed));
        assert_eq!(map_hashes(ONE, neg(ONE)), Ok((ZERO, ZERO)));
    }
}
