//! Core jets use a single catalog for type checks, costs, commitments and dispatch.
//! The [parent module](super) describes cell layout and overlapping ranges.

#![forbid(unsafe_code)]

use super::{
    JetError, ctx8, range_fits, read_bit, read_bytes_64, read_u32s_8, secp256k1_arith,
    secp256k1_curve, window, word, write_u32s_8,
};
use crate::node::{self, Node, NodeError, NodeRoots};
use crate::sha256;
use crate::types::{TY_PROD, TY_SUM, TyEntry};

pub use super::catalog::*;

/// `jet_id` as an index into the `CORE_JET_*` tables.
fn core_index(jet_id: u32) -> Result<usize, JetError> {
    let i = jet_id as usize;
    if i >= CORE_JET_COUNT {
        return Err(JetError::Unsupported);
    }

    Ok(i)
}

/// Source bit width of core jet `jet_id`.
pub fn core_jet_in_bits(jet_id: u32) -> Result<u32, JetError> {
    let i = checked!(i: core_index(jet_id));
    Ok(CORE_JET_IN_BITS[i])
}

/// Target bit width of core jet `jet_id`.
pub fn core_jet_out_bits(jet_id: u32) -> Result<u32, JetError> {
    let i = checked!(i: core_index(jet_id));
    Ok(CORE_JET_OUT_BITS[i])
}

/// Cost of core jet `jet_id` in milliweight.
pub fn core_jet_cost(jet_id: u32) -> Result<u32, JetError> {
    let i = checked!(i: core_index(jet_id));
    Ok(CORE_JET_COSTS[i])
}

/// CMR of core jet `jet_id`.
pub fn core_jet_cmr(jet_id: u32) -> Result<[u8; 32], JetError> {
    let i = checked!(i: core_index(jet_id));
    Ok(CORE_JET_CMRS[i])
}

fn descriptor(jet_id: u32) -> Result<CoreJetDesc, JetError> {
    let i = checked!(i: core_index(jet_id));
    Ok(DESCS[i])
}

fn shape(id: u16) -> Option<TyShape> {
    let i = id as usize;
    if i < SHAPES.len() {
        Some(SHAPES[i])
    } else {
        None
    }
}

// A buffer is a right-associated product of optional words ending in `1 + 2^8`.
// The largest word has `2^exp` bits, with `exp = 8` for Buffer63 and `exp = 11` for Buffer511.
fn matches_buffer(tys: &[TyEntry], len: usize, mut idx: u32, mut exp: u32) -> bool {
    loop {
        let head = if exp > 3 {
            let Ok((l, r)) = node::ty_split(tys, len, idx, TY_PROD, NodeError::InvalidType) else {
                return false;
            };
            idx = r;
            l
        } else {
            idx
        };

        let Ok((unit, word)) = node::ty_split(tys, len, head, TY_SUM, NodeError::InvalidType)
        else {
            return false;
        };
        if !node::ty_is_unit(tys, len, unit) || !node::ty_is_word(tys, len, word, exp) {
            return false;
        }

        if exp <= 3 {
            return true;
        }
        exp -= 1;
    }
}

fn matches_ctx8(tys: &[TyEntry], len: usize, idx: u32) -> bool {
    let Ok((buf, rest)) = node::ty_split(tys, len, idx, TY_PROD, NodeError::InvalidType) else {
        return false;
    };
    let Ok((blocks, h)) = node::ty_split(tys, len, rest, TY_PROD, NodeError::InvalidType) else {
        return false;
    };

    matches_buffer(tys, len, buf, 8)
        && node::ty_is_word(tys, len, blocks, 6)
        && node::ty_is_word(tys, len, h, 8)
}

fn matches_leaf(tys: &[TyEntry], len: usize, idx: u32, id: u16) -> bool {
    match shape(id) {
        Some(TyShape::Ctx8) => matches_ctx8(tys, len, idx),
        Some(TyShape::Buffer511) => matches_buffer(tys, len, idx, 11),
        Some(TyShape::Unit) => node::ty_is_unit(tys, len, idx),
        Some(TyShape::Word(n)) => node::ty_is_word(tys, len, idx, n),
        _ => false,
    }
}

// Every right child in the catalog is either a leaf or a pair of leaves.
fn matches_right(tys: &[TyEntry], len: usize, idx: u32, id: u16) -> bool {
    let (tag, a, b) = match shape(id) {
        Some(TyShape::Prod(l, r)) => (TY_PROD, l, r),
        Some(TyShape::Sum(l, r)) => (TY_SUM, l, r),
        _ => return matches_leaf(tys, len, idx, id),
    };

    match node::ty_split(tys, len, idx, tag, NodeError::InvalidType) {
        Ok((l, r)) => matches_leaf(tys, len, l, a) && matches_leaf(tys, len, r, b),
        Err(_) => false,
    }
}

// Descending the left spine decreases the shape index even for a malformed arena.
fn matches_type(tys: &[TyEntry], len: usize, idx: u32, id: u16) -> bool {
    let mut cur = idx;
    let mut key = id;

    loop {
        let (tag, a, b) = match shape(key) {
            Some(TyShape::Prod(l, r)) => (TY_PROD, l, r),
            Some(TyShape::Sum(l, r)) => (TY_SUM, l, r),
            _ => return matches_leaf(tys, len, cur, key),
        };

        if a >= key {
            return false;
        }
        let Ok((l, r)) = node::ty_split(tys, len, cur, tag, NodeError::InvalidType) else {
            return false;
        };
        if !matches_right(tys, len, r, b) {
            return false;
        }

        cur = l;
        key = a;
    }
}

// Network types form small trees over Core shapes.
// Codes 90 through 110 match `infer::bind_shape` and the rest describe internal branches.
#[rustfmt::skip]
fn network_branch(key: u16) -> Option<(bool, u16, u16)> {
    let branch = match key {
        90 => (false, 8, 5), // Outpoint = 2^256 * 2^32
        91 => (true, 10, 90), // Option<Outpoint>
        92 => (true, 10, 5), // Option<2^32>
        93 => (true, 10, 6), // Option<2^64>
        94 => (true, 10, 75), // Option<Option<2^256>>
        95 => (false, 63, 75), // Ctx8 * Option<2^256>
        96 => (false, 63, 90), // Ctx8 * Outpoint
        97 => (true, 10, 0), // Option<2>
        98 => (true, 10, 97), // Option<Option<2>>
        99 => (true, 82, 8), // Asset1 = Point + 2^256
        100 => (true, 10, 99), // Nonce = Option<Asset1>
        101 => (true, 10, 100), // Option<Nonce>
        102 => (true, 10, 111), // Option<Amount1>
        103 => (true, 10, 102), // Option<Option<Amount1>>
        104 => (false, 99, 111), // Asset1 * Amount1
        105 => (true, 10, 104), // Option<Asset1 * Amount1>
        106 => (true, 10, 112), // Option<Option<NullDatum>>
        107 => (false, 90, 8), // Outpoint * 2^256
        108 => (false, 63, 116), // Ctx8 * (Option<2^256> * Outpoint)
        109 => (false, 63, 104), // Ctx8 * (Asset1 * Amount1)
        110 => (false, 63, 100), // Ctx8 * Nonce
        111 => (true, 82, 6), // Amount1 = Point + 2^64
        112 => (true, 10, 113), // Option<NullDatum>
        113 => (true, 114, 115), // NullDatum = Push + Opcode
        114 => (false, 1, 8), // Push = 2^2 * 2^256 (kind and payload hash)
        115 => (true, 0, 2), // Opcode = 2 + 2^4 (0x4f..=0x50 or 0x51..=0x60)
        116 => (false, 75, 90), // Option<2^256> * Outpoint
        _ => return None,
    };
    Some(branch)
}

// Unroll the four branch levels needed by `output_null_datum`.
// The catalog bounds the depth even if the arena contains a cycle.
macro_rules! network_matcher {
    ($name:ident, $child:ident) => {
        fn $name(tys: &[TyEntry], len: usize, idx: u32, key: u16) -> bool {
            let Some((sum, a, b)) = network_branch(key) else {
                return matches_type(tys, len, idx, key);
            };

            let tag = if sum { TY_SUM } else { TY_PROD };
            match node::ty_split(tys, len, idx, tag, NodeError::InvalidType) {
                Ok((l, r)) => $child(tys, len, l, a) && $child(tys, len, r, b),
                Err(_) => false,
            }
        }
    };
}

network_matcher!(matches_network_1, matches_type);
network_matcher!(matches_network_2, matches_network_1);
network_matcher!(matches_network_3, matches_network_2);
network_matcher!(matches_network_type, matches_network_3);

fn network_arrow(extensions: &[Extension], i: usize) -> Option<(u16, u16)> {
    if i < CORE_JET_COUNT {
        let d = DESCS[i];
        return Some((d.src, d.tgt));
    }

    let j = i - CORE_JET_COUNT;
    if j >= extensions.len() {
        return None;
    }

    let d = extensions[j];
    Some((d.src, d.tgt))
}

#[allow(clippy::too_many_arguments, reason = "flat arenas and profile tables")]
pub(super) fn node_push_network_jet(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    src_ty: u32,
    tgt_ty: u32,
    jet_id: u32,
    extensions: &[Extension],
    cmrs: &[[u8; 32]],
) -> Result<u32, NodeError> {
    let i = jet_id as usize;
    if i >= cmrs.len() {
        return Err(NodeError::InvalidType);
    }

    let Some((src, tgt)) = network_arrow(extensions, i) else {
        return Err(NodeError::InvalidType);
    };
    if !matches_network_type(tys, ty_len, src_ty, src)
        || !matches_network_type(tys, ty_len, tgt_ty, tgt)
    {
        return Err(NodeError::InvalidType);
    }

    node::node_push_jet(
        tys, tmrs, ty_len, nodes, roots, node_len, src_ty, tgt_ty, jet_id, &cmrs[i],
    )
}

/// Check the Core arrow and append its catalog commitment.
/// Words must share their two halves as in [`crate::types::ty_push_word`].
/// Unknown IDs and mismatched types return [`NodeError::InvalidType`] before any write.
#[allow(
    clippy::too_many_arguments,
    reason = "same flat arenas as node_push_jet"
)]
pub fn node_push_core_jet(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    src_ty: u32,
    tgt_ty: u32,
    jet_id: u32,
) -> Result<u32, NodeError> {
    let i = checked!(i: core_index(jet_id) => NodeError::InvalidType);
    let desc = DESCS[i];
    if !matches_type(tys, ty_len, src_ty, desc.src) || !matches_type(tys, ty_len, tgt_ty, desc.tgt)
    {
        return Err(NodeError::InvalidType);
    }

    node::node_push_jet(
        tys,
        tmrs,
        ty_len,
        nodes,
        roots,
        node_len,
        src_ty,
        tgt_ty,
        jet_id,
        &CORE_JET_CMRS[i],
    )
}

/// Whether `x + y` overflows `u32`, as `UINT32_MAX - y < x` in `jets.c`.
fn add_carries(x: u32, y: u32) -> bool {
    u32::MAX - y < x
}

/// Return the carry and low word of `x + y`.
#[must_use]
pub fn jet_add_32(x: u32, y: u32) -> (bool, u32) {
    (add_carries(x, y), x.wrapping_add(y))
}

/// Return the carry and low word of `x + y + c`.
/// At most one addition can carry.
#[must_use]
pub fn jet_full_add_32(c: bool, x: u32, y: u32) -> (bool, u32) {
    let z: u32 = if c { 1 } else { 0 };
    let s = x.wrapping_add(y);
    (add_carries(x, y) || add_carries(s, z), s.wrapping_add(z))
}

/// Test whether the two words are equal.
#[must_use]
pub fn jet_eq_32(x: u32, y: u32) -> bool {
    x == y
}

/// Return the bitwise AND of the two words.
#[must_use]
pub fn jet_and_32(x: u32, y: u32) -> u32 {
    x & y
}

/// Return the bitwise OR of the two words.
#[must_use]
pub fn jet_or_32(x: u32, y: u32) -> u32 {
    x | y
}

/// Return the bitwise XOR of the two words.
#[must_use]
pub fn jet_xor_32(x: u32, y: u32) -> u32 {
    x ^ y
}

/// Select bits from `y` where `x` is set and from `z` elsewhere.
#[must_use]
pub fn jet_ch_32(x: u32, y: u32, z: u32) -> u32 {
    sha256::ch(x, y, z)
}

/// Return the bitwise majority of the three words.
#[must_use]
pub fn jet_maj_32(x: u32, y: u32, z: u32) -> u32 {
    sha256::maj(x, y, z)
}

/// Compress one SHA-256 block into midstate `h`.
#[must_use]
pub fn jet_sha_256_block(h: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    sha256::compress(h, block)
}

/// Fail if the input cell is clear.
fn exec_verify(cells: &[u8], r: u32) -> Result<(), JetError> {
    let bit = checked!(b: read_bit(cells, r));

    if bit == 0 {
        Err(JetError::Failed)
    } else {
        Ok(())
    }
}

fn exec_sha_256_iv(cells: &mut [u8], w: u32) -> Result<(), JetError> {
    write_u32s_8(cells, w, sha256::IV)
}

/// Read the 256-bit midstate and 512-bit block before writing the new midstate.
fn exec_sha_256_block(cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let Some(r1) = r.checked_add(256) else {
        return Err(JetError::OutOfBounds);
    };

    let h = checked!(h: read_u32s_8(cells, r));
    let block = checked!(b: read_bytes_64(cells, r1));

    write_u32s_8(cells, w, jet_sha_256_block(h, &block))
}

/// Read the input at `r_cursor`, write the result at `w_cursor` and return [`core_jet_out_bits`].
/// The ranges may overlap because the jet reads its entire input before writing.
///
/// An unknown ID returns [`JetError::Unsupported`] and a rejected input returns [`JetError::Failed`].
/// If either range fails to fit, the jet returns [`JetError::OutOfBounds`] without writing.
pub fn exec_core_jet(
    jet_id: u32,
    cells: &mut [u8],
    r_cursor: u32,
    w_cursor: u32,
) -> Result<u32, JetError> {
    let in_bits = checked!(n: core_jet_in_bits(jet_id));
    let out_bits = checked!(n: core_jet_out_bits(jet_id));
    if !range_fits(cells.len(), r_cursor, in_bits) || !range_fits(cells.len(), w_cursor, out_bits) {
        return Err(JetError::OutOfBounds);
    }

    let desc = checked!(d: descriptor(jet_id));
    let res = match desc.op {
        Op::Verify => exec_verify(cells, r_cursor),
        Op::Sha256Iv => exec_sha_256_iv(cells, w_cursor),
        Op::Sha256Block => exec_sha_256_block(cells, r_cursor, w_cursor),
        Op::Word(op) => word::exec_word_jet(op, desc.width, in_bits, cells, r_cursor, w_cursor),
        Op::Window(op) => window::exec_window(op, in_bits, out_bits, cells, r_cursor, w_cursor),
        Op::Shift(op) => window::exec_shift(op, desc.width, cells, r_cursor, w_cursor),
        Op::Ctx8(op) => ctx8::exec_ctx8(op, cells, r_cursor, w_cursor),
        Op::Secp(op) => secp256k1_arith::exec_secp(op, in_bits, cells, r_cursor, w_cursor),
        Op::Curve(op) => secp256k1_curve::exec_curve(op, cells, r_cursor, w_cursor),
        Op::Eq256 => window::exec_eq_256(cells, r_cursor, w_cursor),
    };

    checked!(res);
    Ok(out_bits)
}

/// Run the same `verify` check as [`exec_core_jet`] on one input cell.
/// The binary ABI places this bit in the most significant position of the first byte.
#[cfg(not(hax))]
#[inline]
#[must_use]
pub fn jet_verify(bit: bool) -> bool {
    exec_verify(&[u8::from(bit) << 7], 0).is_ok()
}

/// Write the SHA-256 initial state for the Track B proof of `Simplicity.CoreJet.eval .sha256Iv`.
/// Individual stores avoid both `memcpy` and a constant in `.rodata` on the strict-alignment target.
#[cfg(not(hax))]
#[inline]
pub fn jet_sha_256_iv_into(out: &mut [u32; 8]) {
    let iv = sha256::IV;

    out[0] = iv[0];
    out[1] = iv[1];
    out[2] = iv[2];
    out[3] = iv[3];
    out[4] = iv[4];
    out[5] = iv[5];
    out[6] = iv[6];
    out[7] = iv[7];
}

/// Write [`jet_sha_256_block`] to `out` using the in-place compressor `C`.
/// Track B proves `Simplicity.CoreJet.eval .sha256Block` by composing the word stores with the verified compressor.
#[cfg(not(hax))]
#[inline]
pub fn jet_sha_256_block_into<C: sha256::Compress>(
    h: &[u32; 8],
    block: &[u8; 64],
    out: &mut [u32; 8],
) {
    out[0] = h[0];
    out[1] = h[1];
    out[2] = h[2];
    out[3] = h[3];
    out[4] = h[4];
    out[5] = h[5];
    out[6] = h[6];
    out[7] = h[7];

    C::compress(out, block);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jets::tests::{FAIL, cat, put_bits, run};
    use crate::jets::{read_u32, write_bit, write_u32};
    use crate::test_arena::{
        Arena, abc_block, abc_digest, bits, bits_of, carry_word, hex32, jet_tys, join, words_bits,
    };

    const OOB: JetError = JetError::OutOfBounds;
    const CURSORS: [(u32, u32); 4] = [(0, 800), (3, 1101), (800, 5), (13, 1030)];

    fn sample_words() -> Vec<u32> {
        let mut v = vec![
            0,
            1,
            2,
            0x7fff_ffff,
            0x8000_0000,
            0x8000_0001,
            u32::MAX - 1,
            u32::MAX,
        ];

        let mut s = 0x2545_f491_4f6c_dd1d_u64;
        for _ in 0..24 {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            v.push(s as u32);
        }

        v
    }

    #[test]
    fn core_jet_arrow_checking() {
        let mut a = Arena::new();
        let t = jet_tys(&mut a);

        assert_eq!(t.arrows.len(), 368);
        for (id, (src, tgt)) in t.arrows.into_iter().enumerate() {
            assert_eq!(a.tys[src as usize].bit_width, CORE_JET_IN_BITS[id]);
            assert_eq!(a.tys[tgt as usize].bit_width, CORE_JET_OUT_BITS[id]);
            for (s, t) in [(a.prod(a.one, src), tgt), (src, a.prod(a.one, tgt))] {
                assert_eq!(a.try_core_jet(s, t, id as u32), Err(NodeError::InvalidType));
                assert_eq!(a.node_len, id);
            }
            let j = a.core_jet(src, tgt, id as u32);
            assert_eq!((a.node(j).aux0, a.cmr(j)), (id as u32, CORE_JET_CMRS[id]));
        }

        // Corrupt the last optional byte without changing the total width.
        let ctx = t.arrows[JET_SHA_256_CTX_8_INIT as usize].1;
        let mut tail = a.tys[ctx as usize].left;
        for _ in 0..5 {
            tail = a.tys[tail as usize].right;
        }
        let e = &mut a.tys[tail as usize];
        ::core::mem::swap(&mut e.left, &mut e.right);

        assert_eq!(
            a.try_core_jet(ctx, t.w256, JET_SHA_256_CTX_8_FINALIZE),
            Err(NodeError::InvalidType)
        );

        let wide_first = a.prod(t.w64, t.w32);
        let narrow_first = a.prod(t.w32, t.w64);
        let (w8, w16) = (a.word(3), a.word(4));
        let wrapped_bit = a.prod(a.one, t.two);
        let bit_word = a.prod(t.two, t.w32);
        let duration = a.prod(t.two, w16);
        let add_tgt = t.arrows[JET_ADD_32 as usize].1;

        for (src, tgt, id) in [
            (wide_first, wide_first, JET_FULL_LEFT_SHIFT_64_32),
            (narrow_first, narrow_first, JET_FULL_RIGHT_SHIFT_64_32),
            (a.prod(w8, bit_word), t.w32, JET_LEFT_SHIFT_WITH_32),
            (t.w256, a.sum(t.w256, a.one), JET_FE_SQUARE_ROOT),
            (a.one, a.prod(t.w256, t.w512), JET_GEJ_INFINITY),
            (
                t.arrows[JET_GEJ_NORMALIZE as usize].0,
                a.sum(t.w512, a.one),
                JET_GEJ_NORMALIZE,
            ),
            (
                a.prod(t.w256, t.two),
                t.arrows[JET_DECOMPRESS as usize].1,
                JET_DECOMPRESS,
            ),
            (t.w512, wrapped_bit, JET_EQ_256),
            (t.w32, a.sum(a.one, duration), JET_PARSE_SEQUENCE),
            (t.w32, add_tgt, JET_PARSE_LOCK),
            (wrapped_bit, a.one, JET_VERIFY),
            (a.prod(a.one, t.w64), add_tgt, JET_ADD_32),
            (t.w64, a.prod(wrapped_bit, t.w32), JET_ADD_32),
            (t.two, a.one, CORE_JET_COUNT as u32),
            (t.two, a.one, u32::MAX),
            (a.ty_len as u32, a.one, JET_VERIFY),
        ] {
            assert_eq!(a.try_core_jet(src, tgt, id), Err(NodeError::InvalidType));
            assert_eq!(a.node_len, CORE_JET_COUNT);
        }
    }

    #[test]
    fn pure_word32_jets() {
        let ws = sample_words();

        for &x in &ws {
            for &y in &ws {
                let sum = u64::from(x) + u64::from(y);
                let split = |n: u64| (n >> 32 == 1, n as u32);
                assert_eq!(jet_add_32(x, y), split(sum));
                assert_eq!(jet_full_add_32(false, x, y), split(sum));
                assert_eq!(jet_full_add_32(true, x, y), split(sum + 1));
                assert_eq!(jet_eq_32(x, y), x == y);
                assert_eq!(
                    (jet_and_32(x, y), jet_or_32(x, y), jet_xor_32(x, y)),
                    (x & y, x | y, x ^ y)
                );
                let z = x.rotate_left(7) ^ y;
                assert_eq!(jet_ch_32(x, y, z), (x & y) | (!x & z));
                assert_eq!(jet_maj_32(x, y, z), (x & y) | (y & z) | (z & x));
            }
        }

        for (c, x, y, want) in [
            (false, u32::MAX, 0, (false, u32::MAX)),
            (true, u32::MAX, 0, (true, 0)),
            (true, 0, u32::MAX, (true, 0)),
            (true, 0x7fff_ffff, 0x8000_0000, (true, 0)),
            (true, 0x7fff_fffe, 0x8000_0000, (false, u32::MAX)),
            (true, u32::MAX, u32::MAX, (true, u32::MAX)),
            (true, 0, 0, (false, 1)),
        ] {
            assert_eq!(jet_full_add_32(c, x, y), want);
        }
    }

    #[test]
    fn sha256_into_matches_pure_compression() {
        let mut iv_out = [0u32; 8];

        jet_sha_256_iv_into(&mut iv_out);

        assert_eq!(iv_out, sha256::IV);

        let mut h = sha256::IV;
        for round in 0..8 {
            let blk = std::array::from_fn(|i| (i * 37 + round * 101) as u8);
            let mut out = [0u32; 8];

            jet_sha_256_block_into::<sha256::Native>(&h, &blk, &mut out);

            assert_eq!(out, jet_sha_256_block(h, &blk));
            h = out;
        }
    }

    #[test]
    fn sha256_and_tapdata_cells() {
        let (abc, digest, iv_bits) = (abc_block(), abc_digest(), words_bits(&sha256::IV));
        let tap_h = hex32("59e91c0c823ad580c95cde84121a9a62117893c39c101849a5b4f2f3390197de");

        for (r, w) in CURSORS {
            assert_eq!(run(JET_SHA_256_IV, &[], r, w), Ok(iv_bits.clone()));
            assert_eq!(
                run(JET_SHA_256_BLOCK, &cat(&iv_bits, &bits(&abc)), r, w),
                Ok(bits(&digest))
            );

            let td = run(JET_TAPDATA_INIT, &[], r, w).unwrap();
            assert_eq!(&td[510..574], bits_of(1, 64).as_slice());
            assert_eq!(&td[574..], bits(&tap_h).as_slice());
        }

        let mut cells = [0; 97];
        write_u32s_8(&mut cells, 1, sha256::IV).unwrap();
        put_bits(&mut cells, 257, bits(&abc));

        assert_eq!(exec_core_jet(JET_SHA_256_BLOCK, &mut cells, 1, 1), Ok(256));
        assert_eq!(
            read_u32s_8(&cells, 1),
            Ok(jet_sha_256_block(sha256::IV, &abc))
        );
    }

    #[test]
    fn verify_and_word32_cells() {
        let ws = sample_words();

        assert!(jet_verify(true));
        assert!(!jet_verify(false));

        for (r, w) in CURSORS {
            assert_eq!(run(JET_VERIFY, &[1], r, w), Ok(vec![]));
            assert_eq!(run(JET_VERIFY, &[0], r, w), FAIL);

            for (&x, &y) in ws.iter().zip(ws.iter().rev()) {
                let inp = words_bits(&[x, y]);
                let (c, s) = jet_add_32(x, y);
                assert_eq!(run(JET_ADD_32, &inp, r, w), Ok(carry_word(c as u8, s)));
                assert_eq!(run(JET_EQ_32, &inp, r, w), Ok(vec![(x == y) as u8]));
                for (j, v) in [(JET_AND_32, x & y), (JET_OR_32, x | y), (JET_XOR_32, x ^ y)] {
                    assert_eq!(run(j, &inp, r, w), Ok(bits_of(v.into(), 32)));
                }
                for ci in [0u8, 1] {
                    let (c, s) = jet_full_add_32(ci == 1, x, y);
                    let want = carry_word(c as u8, s);
                    assert_eq!(run(JET_FULL_ADD_32, &cat(&[ci], &inp), r, w), Ok(want));
                }
            }

            for k in 0..ws.len() {
                let (x, y, z) = (ws[k], ws[(k + 5) % ws.len()], ws[(k + 11) % ws.len()]);
                let inp = words_bits(&[x, y, z]);
                for (id, value) in [
                    (JET_CH_32, (x & y) | (!x & z)),
                    (JET_MAJ_32, (x & y) | (y & z) | (z & x)),
                ] {
                    assert_eq!(run(id, &inp, r, w), Ok(bits_of(value.into(), 32)));
                }
            }

            assert_eq!(
                run(JET_EQ_32, &bits_of(0xdead_beef_dead_beef, 64), r, w),
                Ok(vec![1])
            );
            let (m32, z32) = (bits_of(u32::MAX.into(), 32), vec![0; 32]);
            assert_eq!(
                run(JET_ADD_32, &cat(&m32, &bits_of(1, 32)), r, w),
                Ok(cat(&[1], &z32))
            );
            assert_eq!(
                run(JET_FULL_ADD_32, &join(&[&[1], &m32, &z32]), r, w),
                Ok(cat(&[1], &z32))
            );
        }

        let mut cells = [0; 9];
        write_u32(&mut cells, 3, u32::MAX).unwrap();
        write_u32(&mut cells, 35, 1).unwrap();

        assert_eq!(exec_core_jet(JET_ADD_32, &mut cells, 3, 4), Ok(33));
        assert_eq!((read_bit(&cells, 4), read_u32(&cells, 5)), (Ok(1), Ok(0)));
    }

    #[test]
    fn core_jet_bounds_and_errors() {
        const END: u32 = 8 * 616;
        let mut cells = [0x5au8; 616];
        let before = cells;

        for id in IDS {
            let input = CORE_JET_IN_BITS[id as usize];
            let output = CORE_JET_OUT_BITS[id as usize];
            for end in [END, u32::MAX] {
                if input > 0 {
                    assert_eq!(exec_core_jet(id, &mut cells, end - input + 1, 0), Err(OOB));
                }
                if output > 0 {
                    assert_eq!(exec_core_jet(id, &mut cells, 0, end - output + 1), Err(OOB));
                }
                assert_eq!(cells, before, "jet {id}, end {end}");
            }
            assert_eq!(exec_core_jet(id, &mut [], 0, 0), Err(OOB));
        }

        for id in [CORE_JET_COUNT as u32, CORE_JET_COUNT as u32 + 1, u32::MAX] {
            assert_eq!(
                exec_core_jet(id, &mut cells, 0, 0),
                Err(JetError::Unsupported)
            );
        }

        assert_eq!(exec_core_jet(JET_SHA_256_IV, &mut cells, END, 0), Ok(256));
        assert_eq!(
            exec_core_jet(JET_SHA_256_IV, &mut cells, END + 1, 0),
            Err(OOB)
        );
        write_bit(&mut cells, 0, 1).unwrap();
        assert_eq!(exec_core_jet(JET_VERIFY, &mut cells, 0, END), Ok(0));
        assert_eq!(exec_core_jet(JET_VERIFY, &mut cells, 0, END + 1), Err(OOB));

        write_bit(&mut cells, 0, 0).unwrap();
        let before = cells;

        assert_eq!(
            exec_core_jet(JET_VERIFY, &mut cells, 0, 0),
            Err(JetError::Failed)
        );
        assert_eq!(cells, before);
    }
}
