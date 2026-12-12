//! Checked construction and execution of Core jets. IDs index the same
//! catalog for type checking, cost analysis, CMR lookup and dispatch.
//! Cell layout and overlap guarantees are described in the [parent module](super).

#![forbid(unsafe_code)]

pub use super::catalog::*;
use super::{
    JetError, ctx8, range_fits, read_bit, read_bytes_64, read_u32s_8, secp256k1_arith,
    secp256k1_curve, window, word, write_u32s_8,
};
use crate::node::{self, Node, NodeError, NodeRoots};
use crate::sha256;
use crate::types::{TY_PROD, TY_SUM, TyEntry};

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
    match core_index(jet_id) {
        Ok(i) => Ok(CORE_JET_IN_BITS[i]),
        Err(e) => Err(e),
    }
}

/// Target bit width of core jet `jet_id`.
pub fn core_jet_out_bits(jet_id: u32) -> Result<u32, JetError> {
    match core_index(jet_id) {
        Ok(i) => Ok(CORE_JET_OUT_BITS[i]),
        Err(e) => Err(e),
    }
}

/// Cost of core jet `jet_id` in milliweight.
pub fn core_jet_cost(jet_id: u32) -> Result<u32, JetError> {
    match core_index(jet_id) {
        Ok(i) => Ok(CORE_JET_COSTS[i]),
        Err(e) => Err(e),
    }
}

/// CMR of core jet `jet_id`.
pub fn core_jet_cmr(jet_id: u32) -> Result<[u8; 32], JetError> {
    match core_index(jet_id) {
        Ok(i) => Ok(CORE_JET_CMRS[i]),
        Err(e) => Err(e),
    }
}

fn descriptor(jet_id: u32) -> Result<CoreJetDesc, JetError> {
    match core_index(jet_id) {
        Ok(i) => Ok(DESCS[i]),
        Err(e) => Err(e),
    }
}

fn shape(id: u16) -> Option<TyShape> {
    let i = id as usize;
    if i < SHAPES.len() {
        Some(SHAPES[i])
    } else {
        None
    }
}

// A buffer is a right-associated product of optional words, ending in
// 1 + 2^8. The largest word has 2^exp bits (8 for Buffer63, 11 for Buffer511).
fn matches_buffer(tys: &[TyEntry], len: usize, mut idx: u32, mut exp: u32) -> bool {
    loop {
        let head = if exp > 3 {
            match node::ty_split(tys, len, idx, TY_PROD, NodeError::InvalidType) {
                Ok((l, r)) => {
                    idx = r;
                    l
                }
                Err(_) => return false,
            }
        } else {
            idx
        };
        let (unit, word) = match node::ty_split(tys, len, head, TY_SUM, NodeError::InvalidType) {
            Ok(pair) => pair,
            Err(_) => return false,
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
    let (buf, rest) = match node::ty_split(tys, len, idx, TY_PROD, NodeError::InvalidType) {
        Ok(pair) => pair,
        Err(_) => return false,
    };
    let (blocks, h) = match node::ty_split(tys, len, rest, TY_PROD, NodeError::InvalidType) {
        Ok(pair) => pair,
        Err(_) => return false,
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

// Follow the left spine. The shape index decreases even for malformed arenas.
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
        let (l, r) = match node::ty_split(tys, len, cur, tag, NodeError::InvalidType) {
            Ok(pair) => pair,
            Err(_) => return false,
        };
        if !matches_right(tys, len, r, b) {
            return false;
        }
        cur = l;
        key = a;
    }
}

// Extension endpoints are small trees over Core shapes. Codes 90..110
// are shared with infer::bind_shape. The remaining codes name internal
// branches of the amount, datum and outpoint types.
fn network_branch(key: u16) -> Option<(bool, u16, u16)> {
    let branch = match key {
        90 => (false, 8, 5),
        91 => (true, 10, 90),
        92 => (true, 10, 5),
        93 => (true, 10, 6),
        94 => (true, 10, 75),
        95 => (false, 63, 75),
        96 => (false, 63, 90),
        97 => (true, 10, 0),
        98 => (true, 10, 97),
        99 => (true, 82, 8),
        100 => (true, 10, 99),
        101 => (true, 10, 100),
        102 => (true, 10, 111),
        103 => (true, 10, 102),
        104 => (false, 99, 111),
        105 => (true, 10, 104),
        106 => (true, 10, 112),
        107 => (false, 90, 8),
        108 => (false, 63, 116),
        109 => (false, 63, 104),
        110 => (false, 63, 100),
        111 => (true, 82, 6),
        112 => (true, 10, 113),
        113 => (true, 114, 115),
        114 => (false, 1, 8),
        115 => (true, 0, 2),
        116 => (false, 75, 90),
        _ => return None,
    };
    Some(branch)
}

// Unroll the four branch levels of output_null_datum. The depth is
// bounded by the catalog even for cyclic or otherwise malformed arenas.
macro_rules! network_matcher {
    ($name:ident, $child:ident) => {
        fn $name(tys: &[TyEntry], len: usize, idx: u32, key: u16) -> bool {
            let (sum, a, b) = match network_branch(key) {
                Some(branch) => branch,
                None => return matches_type(tys, len, idx, key),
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
    let (src, tgt) = match network_arrow(extensions, i) {
        Some(arrow) => arrow,
        None => return Err(NodeError::InvalidType),
    };
    if !matches_network_type(tys, ty_len, src_ty, src) {
        return Err(NodeError::InvalidType);
    }
    if !matches_network_type(tys, ty_len, tgt_ty, tgt) {
        return Err(NodeError::InvalidType);
    }
    node::node_push_jet(
        tys, tmrs, ty_len, nodes, roots, node_len, src_ty, tgt_ty, jet_id, &cmrs[i],
    )
}

/// Appends a core jet with its catalog CMR. Checks the exact arrow, including
/// shared word halves as in [`crate::types::ty_push_word`]. An unknown ID or
/// a mismatched type returns [`NodeError::InvalidType`] before any write.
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
    let i = match core_index(jet_id) {
        Ok(i) => i,
        Err(_) => return Err(NodeError::InvalidType),
    };
    let desc = DESCS[i];
    if !matches_type(tys, ty_len, src_ty, desc.src) {
        return Err(NodeError::InvalidType);
    }
    if !matches_type(tys, ty_len, tgt_ty, desc.tgt) {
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

/// `add_32`: the carry and low word of `x + y`.
#[must_use]
pub fn jet_add_32(x: u32, y: u32) -> (bool, u32) {
    (add_carries(x, y), x.wrapping_add(y))
}

/// `full_add_32`: the carry and low word of `x + y + c`. At most one of the
/// two additions carries.
#[must_use]
pub fn jet_full_add_32(c: bool, x: u32, y: u32) -> (bool, u32) {
    let z: u32 = if c { 1 } else { 0 };
    let s = x.wrapping_add(y);
    (add_carries(x, y) || add_carries(s, z), s.wrapping_add(z))
}

/// `eq_32`: whether `x == y`.
#[must_use]
pub fn jet_eq_32(x: u32, y: u32) -> bool {
    x == y
}

/// `and_32`: `x & y`.
#[must_use]
pub fn jet_and_32(x: u32, y: u32) -> u32 {
    x & y
}

/// `or_32`: `x | y`.
#[must_use]
pub fn jet_or_32(x: u32, y: u32) -> u32 {
    x | y
}

/// `xor_32`: `x ^ y`.
#[must_use]
pub fn jet_xor_32(x: u32, y: u32) -> u32 {
    x ^ y
}

/// `ch_32`: `Ch(x, y, z)`, each bit of `y` where `x` is set and of `z`
/// elsewhere.
#[must_use]
pub fn jet_ch_32(x: u32, y: u32, z: u32) -> u32 {
    sha256::ch(x, y, z)
}

/// `maj_32`: `Maj(x, y, z)`, the bitwise majority.
#[must_use]
pub fn jet_maj_32(x: u32, y: u32, z: u32) -> u32 {
    sha256::maj(x, y, z)
}

/// `sha_256_block`: the SHA-256 compression of `block` into the midstate
/// `h`.
#[must_use]
pub fn jet_sha_256_block(h: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    sha256::compress(h, block)
}

/// `verify`: fails unless the cell at `r` is `1`.
fn exec_verify(cells: &[u8], r: u32) -> Result<(), JetError> {
    match read_bit(cells, r) {
        Ok(b) => {
            if b == 0 {
                Err(JetError::Failed)
            } else {
                Ok(())
            }
        }
        Err(e) => Err(e),
    }
}

fn exec_sha_256_iv(cells: &mut [u8], w: u32) -> Result<(), JetError> {
    write_u32s_8(cells, w, sha256::IV)
}

/// `sha_256_block : 2^256 × 2^512 ⊢ 2^256`.
fn exec_sha_256_block(cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let r1 = match r.checked_add(256) {
        Some(p) => p,
        None => return Err(JetError::OutOfBounds),
    };
    let h = match read_u32s_8(cells, r) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    let block = match read_bytes_64(cells, r1) {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    write_u32s_8(cells, w, jet_sha_256_block(h, &block))
}

/// Runs core jet `jet_id` on the input cells at `r_cursor`, writing its
/// output cells at `w_cursor`, and returns the number of output cells,
/// [`core_jet_out_bits`]`(jet_id)`.
///
/// The whole input is read before any output cell is written, so the two
/// ranges may overlap. Fails with `Unsupported` for an unknown `jet_id`,
/// `OutOfBounds` if either range does not fit in `cells` (then nothing is
/// written), and `Failed` if the jet rejects its input.
pub fn exec_core_jet(
    jet_id: u32,
    cells: &mut [u8],
    r_cursor: u32,
    w_cursor: u32,
) -> Result<u32, JetError> {
    let in_bits = match core_jet_in_bits(jet_id) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let out_bits = match core_jet_out_bits(jet_id) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if !range_fits(cells.len(), r_cursor, in_bits) {
        return Err(JetError::OutOfBounds);
    }
    if !range_fits(cells.len(), w_cursor, out_bits) {
        return Err(JetError::OutOfBounds);
    }
    let desc = match descriptor(jet_id) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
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
    match res {
        Ok(()) => Ok(out_bits),
        Err(e) => Err(e),
    }
}

/// Run the same `verify` check as [`exec_core_jet`] on one input cell.
/// Cell zero is the most significant bit. Left out of extraction.
#[cfg(not(hax))]
#[inline]
#[must_use]
pub fn jet_verify(bit: bool) -> bool {
    exec_verify(&[u8::from(bit) << 7], 0).is_ok()
}

/// `sha_256_iv` into `*out`: `*out = sha256::IV`.
///
/// Track B proves the machine code of its `bin-abi` instance against
/// `Simplicity.CoreJet.eval .sha256Iv`. The words are stored one by one, so
/// the strict-alignment target needs neither a `memcpy` call nor a constant
/// in `.rodata`. Left out of extraction.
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

/// [`jet_sha_256_block`] into `*out`: `*out = compress(*h, block)`, compressing
/// in place with `C`.
///
/// Track B proves the machine code of its `bin-abi` instance against
/// `Simplicity.CoreJet.eval .sha256Block`: the word-by-word copy of `*h` into
/// `*out` (no `memcpy` call) is followed by a call to the already proved
/// compression function. Left out of extraction.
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
    use crate::jets::{read_u32, write_bit, write_u32};
    use crate::test_arena::{Arena, bits, bits_of, cells_of, jet_tys};

    const OOB: JetError = JetError::OutOfBounds;

    /// `Core::cmr` of each jet, from `rust-simplicity/src/jet/init/core.rs`.
    const CMR_HEX: [&str; 11] = [
        "cdca2a05e52cefa59dc7a5b0dae22098fb896e3913bfdd446b594e1f9250783e",
        "4668cd55e8d1591953327014ec64c8e7d52b86b53e11c01457eaf2c3d3cebf9f",
        "a7afd040fcb0b2f27190781ae53a6cca00e9fe59531115c258ccb69d3be5a213",
        "f5d6edc8b6164e125bbbef08c9e08a1e6fd492f5bdca6fdc8b5f5a6f05c5ab96",
        "13b02c4c60ae6ea491161649acf9a47a7025af847d5f581e6f1cccfb21d3001d",
        "3552383a57ffb48d63a0337af0dd6efab6b46c5de1720e420bdd1c82276bc9a9",
        "d5ae2712edeaf676520fa3ba0f40bf4a1657437effbd9986d06ae81b29a4f98c",
        "ed93bef1f66e3a75e6120602ecee6740653e7bd46e07eb77144ef1bb2c9de53d",
        "5554349b584f5c3872c7f4f257829e2ae822d823424ceb9598f08318586a8807",
        "12e4593751c9463b562503c140d78b3b757a1f4f16321d2862d325438538971b",
        "4535f3e1ab9f1b757a069137e1d5b1caad8e31f78dc5fbd0734649f940a7fc96",
    ];

    fn hex32(s: &str) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (i, b) in out.iter_mut().enumerate() {
            *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
        }
        out
    }

    /// The cells of `x` followed by those of `y`.
    fn cat(x: &[u8], y: &[u8]) -> Vec<u8> {
        [x, y].concat()
    }

    /// Pseudo-random words, including every carry boundary.
    fn sample_words() -> Vec<u32> {
        let mut v = vec![
            0,
            1,
            2,
            0x7fff_ffff,
            0x8000_0000,
            0x8000_0001,
            0xffff_fffe,
            0xffff_ffff,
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
    fn checked_core_jet_arrows() {
        let mut a = Arena::new();
        let t = jet_tys(&mut a);
        assert_eq!(t.arrows.len(), 368);
        for (id, (src, tgt)) in t.arrows.into_iter().enumerate() {
            assert_eq!(a.tys[src as usize].bit_width, CORE_JET_IN_BITS[id]);
            assert_eq!(a.tys[tgt as usize].bit_width, CORE_JET_OUT_BITS[id]);
            // A product with unit has the right size but the wrong structure.
            let wrong_src = a.prod(a.one, src);
            let wrong_tgt = a.prod(a.one, tgt);
            for (s, t) in [(wrong_src, tgt), (src, wrong_tgt)] {
                assert_eq!(a.try_core_jet(s, t, id as u32), Err(NodeError::InvalidType));
                assert_eq!(a.node_len, id);
            }
            let j = a.core_jet(src, tgt, id as u32);
            assert_eq!(a.node(j).aux0, id as u32);
            assert_eq!(a.cmr(j), CORE_JET_CMRS[id]);
        }

        // Replace an optional byte by the same-width sum with reversed arms.
        let ctx = t.arrows[JET_SHA_256_CTX_8_INIT as usize].1;
        let mut tail = a.tys[ctx as usize].left;
        for _ in 0..5 {
            tail = a.tys[tail as usize].right;
        }
        let entry = &mut a.tys[tail as usize];
        ::core::mem::swap(&mut entry.left, &mut entry.right);
        assert_eq!(
            a.try_core_jet(ctx, t.w256, JET_SHA_256_CTX_8_FINALIZE),
            Err(NodeError::InvalidType)
        );

        let wide_first = a.prod(t.w64, t.w32);
        let narrow_first = a.prod(t.w32, t.w64);
        let w8 = a.word(3);
        let fake_bit = a.prod(a.one, t.two);
        let fake_word = a.prod(a.one, t.w64);
        let fake_carry = a.prod(fake_bit, t.w32);
        let bit_word = a.prod(t.two, t.w32);
        let count_first = a.prod(w8, bit_word);
        let w16 = a.word(4);
        let duration = a.prod(t.two, w16);
        let reversed_root = a.sum(t.w256, a.one);
        let reversed_point = a.sum(t.w512, a.one);
        let wrong_jacobian = a.prod(t.w256, t.w512);
        let x_first = a.prod(t.w256, t.two);
        let fake_sequence = a.sum(a.one, duration);
        for (src, tgt, id) in [
            (wide_first, wide_first, JET_FULL_LEFT_SHIFT_64_32),
            (narrow_first, narrow_first, JET_FULL_RIGHT_SHIFT_64_32),
            (count_first, t.w32, JET_LEFT_SHIFT_WITH_32),
            (t.w256, reversed_root, JET_FE_SQUARE_ROOT),
            (a.one, wrong_jacobian, JET_GEJ_INFINITY),
            (
                t.arrows[JET_GEJ_NORMALIZE as usize].0,
                reversed_point,
                JET_GEJ_NORMALIZE,
            ),
            (x_first, t.arrows[JET_DECOMPRESS as usize].1, JET_DECOMPRESS),
            (t.w512, fake_bit, JET_EQ_256),
            (t.w32, fake_sequence, JET_PARSE_SEQUENCE),
            (t.w32, t.arrows[JET_ADD_32 as usize].1, JET_PARSE_LOCK),
            (fake_bit, a.one, JET_VERIFY),
            (fake_word, t.arrows[JET_ADD_32 as usize].1, JET_ADD_32),
            (t.w64, fake_carry, JET_ADD_32),
            (t.two, a.one, CORE_JET_COUNT as u32),
            (t.two, a.one, u32::MAX),
            (a.ty_len as u32, a.one, JET_VERIFY),
        ] {
            assert_eq!(a.try_core_jet(src, tgt, id), Err(NodeError::InvalidType));
            assert_eq!(a.node_len, CORE_JET_COUNT);
        }
    }

    #[test]
    fn metadata() {
        let ids = [
            JET_VERIFY,
            JET_ADD_32,
            JET_FULL_ADD_32,
            JET_EQ_32,
            JET_AND_32,
            JET_OR_32,
            JET_XOR_32,
            JET_CH_32,
            JET_MAJ_32,
            JET_SHA_256_IV,
            JET_SHA_256_BLOCK,
        ];
        assert_eq!(ids, ::core::array::from_fn(|i| i as u32));
        assert_eq!(
            CORE_JET_COSTS[..11],
            [44, 92, 96, 74, 77, 80, 77, 69, 73, 92, 765]
        );
        for (j, hex) in CMR_HEX.iter().enumerate() {
            assert_eq!(CORE_JET_CMRS[j], hex32(hex), "CMR of jet {j}");
        }
        for (j, id) in IDS.into_iter().enumerate() {
            assert_eq!(id as usize, j);
            assert_eq!(core_jet_cmr(id), Ok(CORE_JET_CMRS[j]));
            assert_eq!(core_jet_cost(id), Ok(CORE_JET_COSTS[j]));
            assert_eq!(core_jet_in_bits(id), Ok(CORE_JET_IN_BITS[j]));
            assert_eq!(core_jet_out_bits(id), Ok(CORE_JET_OUT_BITS[j]));
        }
        // `2`, `2^64`, `2 × 2^64`, `2^32 × 2^64`, `1`, `2^256 × 2^512`.
        let ins = [1, 64, 65, 64, 64, 64, 64, 96, 96, 0, 768];
        // `1`, `2 × 2^32`, `2`, `2^32`, `2^256`.
        let outs = [0, 33, 33, 1, 32, 32, 32, 32, 32, 256, 256];
        assert_eq!(CORE_JET_IN_BITS[..11], ins);
        assert_eq!(CORE_JET_OUT_BITS[..11], outs);
        for id in [CORE_JET_COUNT as u32, CORE_JET_COUNT as u32 + 1, u32::MAX] {
            assert_eq!(core_jet_in_bits(id), Err(JetError::Unsupported));
            assert_eq!(core_jet_out_bits(id), Err(JetError::Unsupported));
            assert_eq!(core_jet_cost(id), Err(JetError::Unsupported));
            assert_eq!(core_jet_cmr(id), Err(JetError::Unsupported));
        }
    }

    #[test]
    fn arithmetic() {
        assert_eq!(jet_add_32(0, 0), (false, 0));
        assert_eq!(jet_add_32(u32::MAX, 0), (false, u32::MAX));
        assert_eq!(jet_add_32(u32::MAX, 1), (true, 0));
        assert_eq!(jet_add_32(1, u32::MAX), (true, 0));
        assert_eq!(jet_add_32(0x8000_0000, 0x7fff_ffff), (false, u32::MAX));
        assert_eq!(jet_add_32(0x8000_0000, 0x8000_0000), (true, 0));
        assert_eq!(jet_add_32(u32::MAX, u32::MAX), (true, u32::MAX - 1));

        assert_eq!(jet_full_add_32(false, u32::MAX, 0), (false, u32::MAX));
        assert_eq!(jet_full_add_32(true, u32::MAX, 0), (true, 0));
        assert_eq!(jet_full_add_32(true, 0, u32::MAX), (true, 0));
        assert_eq!(jet_full_add_32(true, 0x7fff_ffff, 0x8000_0000), (true, 0));
        assert_eq!(
            jet_full_add_32(true, 0x7fff_fffe, 0x8000_0000),
            (false, u32::MAX)
        );
        assert_eq!(jet_full_add_32(true, u32::MAX, u32::MAX), (true, u32::MAX));
        assert_eq!(jet_full_add_32(true, 0, 0), (false, 1));

        let ws = sample_words();
        for &x in &ws {
            for &y in &ws {
                let sum = u64::from(x) + u64::from(y);
                assert_eq!(jet_add_32(x, y), (sum >> 32 == 1, sum as u32));
                for c in [false, true] {
                    let sum = sum + u64::from(c);
                    assert_eq!(jet_full_add_32(c, x, y), (sum >> 32 == 1, sum as u32));
                }
                assert_eq!(jet_eq_32(x, y), x == y);
                assert_eq!(jet_and_32(x, y), x & y);
                assert_eq!(jet_or_32(x, y), x | y);
                assert_eq!(jet_xor_32(x, y), x ^ y);
                let z = x.rotate_left(7) ^ y;
                // The formulas of `CH_` and `MAJ_` in `jets.c`.
                assert_eq!(jet_ch_32(x, y, z), (x & y) | (!x & z));
                assert_eq!(jet_maj_32(x, y, z), (x & y) | (y & z) | (z & x));
            }
        }
    }

    /// FIPS 180-4 §B.1: SHA-256 of `"abc"` is one compression of its padded
    /// block from the IV.
    #[test]
    fn sha_256_block_of_abc() {
        let mut block = [0u8; 64];
        block[..3].copy_from_slice(b"abc");
        block[3] = 0x80;
        block[63] = 24;
        assert_eq!(
            jet_sha_256_block(sha256::IV, &block),
            [
                0xba78_16bf,
                0x8f01_cfea,
                0x4141_40de,
                0x5dae_2223,
                0xb003_61a3,
                0x9617_7a9c,
                0xb410_ff61,
                0xf200_15ad,
            ]
        );
    }

    /// Runs `jet_id` on `input` stored at cell `r` of an array of `0xa5`
    /// bytes, writing at cell `w`, and returns the output cells. Checks the
    /// returned width and that no cell outside the output range changes.
    fn run(jet_id: u32, input: &[u8], r: u32, w: u32) -> Result<Vec<u8>, JetError> {
        let j = jet_id as usize;
        let n_out = CORE_JET_OUT_BITS[j];
        assert_eq!(input.len() as u32, CORE_JET_IN_BITS[j], "input width");
        let len = (r + CORE_JET_IN_BITS[j]).max(w + n_out).div_ceil(8) as usize;
        let mut cells = vec![0xa5u8; len];
        for (k, &b) in input.iter().enumerate() {
            write_bit(&mut cells, r + k as u32, b).unwrap();
        }
        let before = cells.clone();
        let res = exec_core_jet(jet_id, &mut cells, r, w);
        let total = 8 * len as u32;
        let outside = |c: &[u8]| cat(&cells_of(c, 0, w), &cells_of(c, w + n_out, total));
        assert_eq!(
            outside(&cells),
            outside(&before),
            "cells outside the output"
        );
        match res {
            Ok(n) => {
                assert_eq!(n, n_out);
                Ok(cells_of(&cells, w, w + n_out))
            }
            Err(e) => {
                assert_eq!(cells, before, "nothing written on error");
                Err(e)
            }
        }
    }

    /// Cursor pairs `(r, w)`, aligned and unaligned.
    const CURSORS: [(u32, u32); 4] = [(0, 800), (3, 1101), (800, 5), (13, 1030)];

    #[test]
    fn overlapping_windows() {
        for id in JET_FULL_LEFT_SHIFT_8_1..=JET_RIGHT_EXTEND_32_64 {
            let n = core_jet_in_bits(id).unwrap() as usize;
            let m = core_jet_out_bits(id).unwrap() as usize;
            for p in [0x86, 0x79] {
                let input = bits(&[p, p ^ 0x36, 0xda, p, 1, 2, 3, 4, 5, 6, 7, 8]);
                let x = &input[..n];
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
                    assert_eq!(run(id, x, r, w).unwrap(), want, "jet {id}, r={r}, w={w}");
                }
            }
        }
    }

    #[test]
    fn eq_256_reads_both_halves_before_writing() {
        let mut input = bits(&[0x5a; 64]);
        for i in 0..512 {
            let w = 3 + i as u32;
            assert_eq!(run(JET_EQ_256, &input, 3, w), Ok(vec![1]));
            input[i] ^= 1;
            assert_eq!(run(JET_EQ_256, &input, 3, w), Ok(vec![0]));
            input[i] ^= 1;
        }
    }

    #[test]
    fn scalar_max_inputs() {
        use WordOp::*;
        for (id, d) in DESCS.into_iter().enumerate() {
            let Op::Word(op) = d.op else { continue };
            let m = u64::MAX >> (64 - d.width);
            let word = |x| bits_of(x, d.width);
            let tagged = |b, x| cat(&[b], &word(x));
            let pair = |x, y| cat(&word(x), &word(y));
            let want = match op {
                Add => tagged(1, m - 1),
                FullAdd | FullSubtract | ParseLock => tagged(1, m),
                Subtract => tagged(0, 0),
                Multiply => pair(m - 1, 1),
                FullMultiply | DivMod128 => pair(m, m),
                DivMod => pair(1, 0),
                Divide | One => word(1),
                Modulo | Xor | Complement | Low => word(0),
                Divides | Le | Eq | All | Some => vec![1],
                Negate => tagged(1, 1),
                Increment | FullIncrement => tagged(1, 0),
                Decrement | FullDecrement => tagged(0, m - 1),
                IsZero | IsOne | Lt => vec![0],
                Min | Max | Median | And | Or | Ch | Maj | XorXor | High => word(m),
                ParseSequence => cat(&[0], &[1; 17]), // skipped cells overlap the input
            };
            let input = vec![1; CORE_JET_IN_BITS[id] as usize];
            assert_eq!(run(id as u32, &input, 3, 5), Ok(want), "jet {id}");
        }
    }

    #[test]
    fn unequal_operands_and_carries() {
        use WordOp::*;
        for (id, d) in DESCS.into_iter().enumerate() {
            let Op::Word(op) = d.op else { continue };
            let m = u64::MAX >> (64 - d.width);
            let word = |x| bits_of(x, d.width);
            let pair = |x, y| cat(&word(x), &word(y));
            let (input, want) = match op {
                FullSubtract => (cat(&[1], &pair(0, m)), cat(&[1], &word(0))),
                FullIncrement | FullDecrement => (cat(&[0], &word(m)), cat(&[0], &word(m))),
                Decrement => (word(0), cat(&[1], &word(m))),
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
            assert_eq!(run(id as u32, &input, 7, 1), Ok(want), "jet {id}");
        }
    }

    #[test]
    fn zero_divisors() {
        use WordOp::*;
        for (id, d) in DESCS.into_iter().enumerate() {
            let Op::Word(op) = d.op else { continue };
            if !matches!(op, DivMod | Divide | Modulo | Divides) {
                continue;
            }
            let zero = bits_of(0, d.width);
            for x in [0, 1, 42, u64::MAX] {
                let n = bits_of(x, d.width);
                let (input, want) = match op {
                    DivMod => (cat(&n, &zero), cat(&zero, &n)),
                    Divide => (cat(&n, &zero), zero.clone()),
                    Modulo => (cat(&n, &zero), n),
                    _ => (cat(&zero, &n), vec![u8::from(x == 0)]),
                };
                assert_eq!(run(id as u32, &input, 3, 7), Ok(want), "jet {id}");
            }
        }
    }

    #[test]
    fn timelock_tags_and_padding() {
        for x in [0, 499_999_999, 500_000_000, 0xffff_ffff] {
            let input = bits_of(x, 32);
            let want = cat(&[u8::from(x >= 500_000_000)], &input);
            assert_eq!(run(JET_PARSE_LOCK, &input, 5, 5), Ok(want));
        }
        for x in [
            0,
            0x003f_abcd,
            0x0040_0000,
            0x7fff_ffff,
            0x8000_0000,
            0xffff_ffff,
        ] {
            let input = bits_of(x, 32);
            let want = if x >> 31 == 1 {
                cat(&[0], &input[1..18])
            } else {
                cat(&[1, input[9]], &input[16..])
            };
            assert_eq!(run(JET_PARSE_SEQUENCE, &input, 5, 5), Ok(want));
        }
    }

    #[test]
    fn verify() {
        for (r, w) in CURSORS {
            assert_eq!(run(JET_VERIFY, &[1], r, w), Ok(vec![]));
            assert_eq!(run(JET_VERIFY, &[0], r, w), Err(JetError::Failed));
        }
    }

    #[test]
    fn word_pair_jets() {
        let ws = sample_words();
        for (r, w) in CURSORS {
            for (&x, &y) in ws.iter().zip(ws.iter().rev()) {
                let input = cat(&bits_of(x.into(), 32), &bits_of(y.into(), 32));
                let (c, s) = jet_add_32(x, y);
                let want = cat(&[u8::from(c)], &bits_of(s.into(), 32));
                assert_eq!(run(JET_ADD_32, &input, r, w), Ok(want));
                assert_eq!(run(JET_EQ_32, &input, r, w), Ok(vec![u8::from(x == y)]));
                let word = |v: u32| Ok(bits_of(v.into(), 32));
                assert_eq!(run(JET_AND_32, &input, r, w), word(x & y));
                assert_eq!(run(JET_OR_32, &input, r, w), word(x | y));
                assert_eq!(run(JET_XOR_32, &input, r, w), word(x ^ y));
                for carry in [0u8, 1] {
                    let input = cat(&[carry], &input);
                    let (c, s) = jet_full_add_32(carry == 1, x, y);
                    let want = cat(&[u8::from(c)], &bits_of(s.into(), 32));
                    assert_eq!(run(JET_FULL_ADD_32, &input, r, w), Ok(want));
                }
            }
            let same = bits_of(0xdead_beef_dead_beef, 64);
            assert_eq!(run(JET_EQ_32, &same, r, w), Ok(vec![1]));
            let max_one = cat(&bits_of(u32::MAX.into(), 32), &bits_of(1, 32));
            assert_eq!(
                run(JET_ADD_32, &max_one, r, w),
                Ok(cat(&[1], &[0; 32])),
                "carry out"
            );
            let max_zero = cat(&[1], &cat(&bits_of(u32::MAX.into(), 32), &[0; 32]));
            assert_eq!(
                run(JET_FULL_ADD_32, &max_zero, r, w),
                Ok(cat(&[1], &[0; 32])),
                "carry in propagates"
            );
        }
    }

    #[test]
    fn word_triple_jets() {
        let ws = sample_words();
        for (r, w) in CURSORS {
            for k in 0..ws.len() {
                let (x, y, z) = (ws[k], ws[(k + 5) % ws.len()], ws[(k + 11) % ws.len()]);
                let input = [x, y, z].map(|v| bits_of(v.into(), 32)).concat();
                let ch = (x & y) | (!x & z);
                let maj = (x & y) | (y & z) | (z & x);
                assert_eq!(run(JET_CH_32, &input, r, w), Ok(bits_of(ch.into(), 32)));
                assert_eq!(run(JET_MAJ_32, &input, r, w), Ok(bits_of(maj.into(), 32)));
            }
        }
    }

    #[test]
    fn sha_256_jets() {
        let iv_bits: Vec<u8> = sha256::IV
            .iter()
            .flat_map(|&v| bits_of(v.into(), 32))
            .collect();
        let mut block = [0u8; 64];
        block[..3].copy_from_slice(b"abc");
        block[3] = 0x80;
        block[63] = 24;
        let digest = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
        for (r, w) in CURSORS {
            assert_eq!(run(JET_SHA_256_IV, &[], r, w), Ok(iv_bits.clone()));
            let input = cat(&iv_bits, &bits(&block));
            assert_eq!(
                run(JET_SHA_256_BLOCK, &input, r, w),
                Ok(bits(&hex32(digest)))
            );
        }
    }

    #[test]
    fn tapdata_midstate() {
        // The tagged prefix in jets.c is one block, with no pending bytes.
        let h = hex32("59e91c0c823ad580c95cde84121a9a62117893c39c101849a5b4f2f3390197de");
        for (r, w) in CURSORS {
            let out = run(JET_TAPDATA_INIT, &[], r, w).unwrap();
            assert_eq!(out[510..574], bits_of(1, 64));
            assert_eq!(out[574..], bits(&h));
        }
    }

    /// The whole input is read before the output is written.
    #[test]
    fn overlapping_ranges() {
        let mut cells = [0u8; 9];
        write_u32(&mut cells, 3, 0xffff_ffff).unwrap();
        write_u32(&mut cells, 35, 1).unwrap();
        assert_eq!(exec_core_jet(JET_ADD_32, &mut cells, 3, 4), Ok(33));
        assert_eq!(read_bit(&cells, 4), Ok(1));
        assert_eq!(read_u32(&cells, 5), Ok(0));

        let mut cells = [0u8; 97];
        let mut block = [0u8; 64];
        block[..3].copy_from_slice(b"abc");
        block[3] = 0x80;
        block[63] = 24;
        write_u32s_8(&mut cells, 1, sha256::IV).unwrap();
        for (k, &b) in bits(&block).iter().enumerate() {
            write_bit(&mut cells, 257 + k as u32, b).unwrap();
        }
        assert_eq!(exec_core_jet(JET_SHA_256_BLOCK, &mut cells, 1, 1), Ok(256));
        assert_eq!(
            read_u32s_8(&cells, 1),
            Ok(jet_sha_256_block(sha256::IV, &block))
        );
    }

    #[test]
    fn errors_write_nothing() {
        const END: u32 = 8 * 616;
        let mut cells = [0x5au8; 616];
        let before = cells;
        for j in 0..CORE_JET_COUNT as u32 {
            let (n_in, n_out) = (CORE_JET_IN_BITS[j as usize], CORE_JET_OUT_BITS[j as usize]);
            // Each range one cell too long, or overflowing `u32`.
            if n_in > 0 {
                let r = END - n_in + 1;
                assert_eq!(exec_core_jet(j, &mut cells, r, 0), Err(OOB), "jet {j} r");
                let r = u32::MAX - n_in + 1;
                assert_eq!(exec_core_jet(j, &mut cells, r, 0), Err(OOB), "jet {j} r");
            }
            if n_out > 0 {
                let w = END - n_out + 1;
                assert_eq!(exec_core_jet(j, &mut cells, 0, w), Err(OOB), "jet {j} w");
                let w = u32::MAX - n_out + 1;
                assert_eq!(exec_core_jet(j, &mut cells, 0, w), Err(OOB), "jet {j} w");
            }
            assert_eq!(exec_core_jet(j, &mut [], 0, 0), Err(OOB), "jet {j} empty");
        }
        assert_eq!(cells, before);
        for id in [CORE_JET_COUNT as u32, CORE_JET_COUNT as u32 + 1, u32::MAX] {
            assert_eq!(
                exec_core_jet(id, &mut cells, 0, 0),
                Err(JetError::Unsupported)
            );
        }
        // Zero-width ranges fit at the end of the cells, but not past it.
        assert_eq!(exec_core_jet(JET_SHA_256_IV, &mut cells, END, 0), Ok(256));
        assert_eq!(
            exec_core_jet(JET_SHA_256_IV, &mut cells, END + 1, 0),
            Err(OOB)
        );
        write_bit(&mut cells, 0, 1).unwrap();
        assert_eq!(exec_core_jet(JET_VERIFY, &mut cells, 0, END), Ok(0));
        assert_eq!(exec_core_jet(JET_VERIFY, &mut cells, 0, END + 1), Err(OOB));
        // A failing jet writes nothing either.
        write_bit(&mut cells, 0, 0).unwrap();
        let before = cells;
        assert_eq!(
            exec_core_jet(JET_VERIFY, &mut cells, 0, 0),
            Err(JetError::Failed)
        );
        assert_eq!(cells, before);
    }

    const FIELD: &str = "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f";
    const ORDER: &str = "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141";

    // All offsets used here stay within the low byte.
    fn offset(mut x: [u8; 32], delta: i8) -> Vec<u8> {
        x[31] = x[31].checked_add_signed(delta).unwrap();
        bits(&x)
    }

    #[test]
    fn secp256k1_arithmetic() {
        let zero = bits(&[0; 32]);
        let one = offset([0; 32], 1);
        let two = offset([0; 32], 2);
        let max = bits(&[0xff; 32]);
        for (modulus, ops, residue, square, factor, half) in [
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
        ] {
            let [norm, neg, add, sq, mul, scale, inv, is_zero] = ops;
            let m = hex32(modulus);
            let minus_one = offset(m, -1);
            let plus_one = offset(m, 1);
            for (r, w) in [(0, 0), (7, 3), (3, 11), (5, 261), (7, 529)] {
                let jet = |id, input: &[u8]| run(id, input, r, w).unwrap();
                for x in [&zero, &bits(&m)] {
                    assert_eq!(jet(norm, x), zero);
                    assert_eq!(jet(neg, x), zero);
                    assert_eq!(jet(inv, x), zero);
                    assert_eq!(jet(is_zero, x), [1]);
                }
                assert_eq!(jet(is_zero, &plus_one), [0]);
                assert_eq!(jet(norm, &plus_one), one);
                assert_eq!(jet(norm, &max), bits(&hex32(residue)));
                assert_eq!(jet(neg, &plus_one), minus_one);
                assert_eq!(jet(add, &cat(&minus_one, &minus_one)), offset(m, -2));
                assert_eq!(jet(add, &cat(&minus_one, &plus_one)), zero);
                assert_eq!(jet(sq, &max), bits(&hex32(square)));
                assert_eq!(jet(mul, &cat(&max, &max)), bits(&hex32(square)));
                assert_eq!(jet(mul, &cat(&minus_one, &minus_one)), one);
                assert_eq!(jet(mul, &cat(&two, &minus_one)), offset(m, -2));
                assert_eq!(jet(inv, &two), bits(&hex32(half)));
                let k = jet(scale, &plus_one);
                assert_eq!(k, bits(&hex32(factor)));
                assert_eq!(jet(scale, &jet(scale, &k)), one);
            }
        }
    }

    #[test]
    fn field_square_root_and_parity() {
        let p = hex32(FIELD);
        let small = |x| offset([0; 32], x);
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
        // With w + 1 = r, the entire left payload must retain the input.
        for x in [small(3), small(7), offset(p, -1)] {
            assert_eq!(run(JET_FE_SQUARE_ROOT, &x, 6, 5), Ok(cat(&[0], &x)));
        }
        for (x, odd) in [(bits(&p), 0), (offset(p, 1), 1), (bits(&[0xff; 32]), 0)] {
            assert_eq!(run(JET_FE_IS_ODD, &x, 7, 7), Ok(vec![odd]));
        }
    }

    const GX: &str = "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798";
    const GY: &str = "483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8";

    fn words256(words: &[&str]) -> Vec<u8> {
        words.iter().flat_map(|s| bits(&hex32(s))).collect()
    }

    fn small(x: i8) -> Vec<u8> {
        offset([0; 32], x)
    }

    #[test]
    fn jacobian_coordinates_and_ratios() {
        let (zero, one, two) = (small(0), small(1), small(2));
        let g = words256(&[GX, GY]);
        let gj = cat(&g, &one);
        let minus = words256(&[
            GX,
            "b7c52588d95c3b9aa25b0403f1eef75702e84bb7597aabe663b82f6f04ef2777",
        ]);
        let dbl = words256(&[
            "9f454b0107aa38770864610f47ea76d56da3e23fbda578b1e4750110acd96a08",
            "6ad22b093ea5991eedebfafc97ec1b694877ec67c362707f0bfd122c37f5b80d",
            GY,
        ]);
        let inf = vec![0; 768];
        let bad = cat(&cat(&two, &small(3)), &zero);
        let xy = cat(&two, &zero);
        let twist = cat(&xy, &one);
        let twist_dbl = cat(
            &cat(
                &small(36),
                &words256(&["fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffb57"]),
            ),
            &zero,
        );
        for (r, w) in [(0, 0), (7, 3), (3, 11), (5, 517)] {
            let jet = |op, x: &[u8]| run(op, x, r, w).unwrap();
            assert_eq!(jet(JET_GEJ_INFINITY, &[]), inf);
            assert_eq!(jet(JET_GEJ_RESCALE, &cat(&gj, &zero)), inf);
            let rescaled = jet(JET_GEJ_RESCALE, &cat(&gj, &two));
            assert_eq!(jet(JET_GEJ_NORMALIZE, &rescaled), cat(&[1], &g));
            assert_eq!(jet(JET_GEJ_NORMALIZE, &bad)[0], 0);
            assert_eq!(jet(JET_GE_NEGATE, &g), minus);
            assert_eq!(jet(JET_GEJ_NEGATE, &gj), cat(&minus, &one));
            assert_eq!(jet(JET_GEJ_DOUBLE, &gj), dbl);
            assert_eq!(jet(JET_GEJ_DOUBLE, &twist), twist_dbl);
            assert_eq!(jet(JET_GEJ_DOUBLE, &bad), inf);
            assert_eq!(jet(JET_GEJ_ADD, &cat(&inf, &bad)), bad);
            assert_eq!(jet(JET_GEJ_ADD, &cat(&gj, &rescaled)), dbl);
            for (a, b, ratio, sum) in [
                (&bad, &g, &zero, &gj),
                (&gj, &g, &words256(&[GY]), &dbl),
                (&gj, &minus, &zero, &inf),
                (&twist, &xy, &zero, &twist_dbl),
                (
                    &twist,
                    &g,
                    &offset(hex32(GX), -2),
                    &jet(JET_GEJ_ADD, &cat(&twist, &gj)),
                ),
            ] {
                let input = cat(a, b);
                assert_eq!(jet(JET_GEJ_GE_ADD_EX, &input), cat(ratio, sum));
                assert_eq!(&jet(JET_GEJ_GE_ADD, &input), sum);
            }
            assert_eq!(jet(JET_GEJ_IS_INFINITY, &bad), [1]);
            assert_eq!(jet(JET_GEJ_EQUIV, &cat(&gj, &rescaled)), [1]);
            assert_eq!(
                jet(JET_GEJ_GE_EQUIV, &cat(&twist, &cat(&two, &small(4)))),
                [1]
            );
            assert_eq!(jet(JET_GEJ_X_EQUIV, &cat(&g[..256], &rescaled)), [1]);
            assert_eq!(jet(JET_GEJ_Y_IS_ODD, &jet(JET_GEJ_NEGATE, &rescaled)), [1]);
            assert_eq!(jet(JET_GEJ_IS_ON_CURVE, &bad), [0]);
            assert_eq!(jet(JET_GEJ_IS_ON_CURVE, &cat(&cat(&one, &one), &zero)), [1]);
            assert_eq!(jet(JET_GE_IS_ON_CURVE, &g), [1]);
            assert_eq!(
                jet(JET_DECOMPRESS, &cat(&[1], &g[..256])),
                cat(&[1], &minus)
            );
            assert_eq!(jet(JET_DECOMPRESS, &cat(&[0], &zero))[0], 0);
        }
        // Empty sums skip the entire payload, even when it aliases the input.
        assert_eq!(
            run(JET_GEJ_NORMALIZE, &bad, 4, 3),
            Ok(cat(&[0], &bad[..512]))
        );
    }

    #[test]
    fn strauss_and_linear_assertions() {
        let (zero, one) = (small(0), small(1));
        let g = words256(&[GX, GY]);
        let gj = cat(&g, &one);
        let scaled = words256(&[
            "2d77c168356c98be30324ed531b36cf44ac71f96e85033fb4e4c9787251b3165",
            "7038add91438f568b05b9e9771f66174b5109d394efaee75eb2acc8612ff0601",
            "b1ccf2342ab0b116f3833f1ba9c21c26de8c3a8141144c45a63f3941f7ea73ce",
        ]);
        let jet = |op, x: &[u8]| run(op, x, 5, 9);
        assert_eq!(jet(JET_GENERATE, &one), Ok(gj.clone()));
        assert_eq!(jet(JET_GENERATE, &words256(&[ORDER])), Ok(vec![0; 768]));
        assert_eq!(jet(JET_SCALE, &cat(&one, &gj)), Ok(scaled));
        let rescaled = jet(JET_GEJ_RESCALE, &cat(&gj, &small(3))).unwrap();
        let input = cat(
            &cat(
                &bits(&hex32(
                    "8000000000000000000000000000000000000000000000000000000000000000",
                )),
                &rescaled,
            ),
            &vec![1; 256],
        );
        assert_eq!(
            jet(JET_LINEAR_COMBINATION_1, &input),
            Ok(words256(&[
                "d0fea01b35a9331f4a727d44f09e45253c184badc8f3c9cb5bf2bde29c494559",
                "940f3137dab93ea2871a773f09757938fedf825cde1252a122b5e72f21acd3db",
                "610b76f0d7b6fe41efeb75586023c2d35b95c33bc210a53c54155c41850e3e03",
            ]))
        );
        let fail = Err(JetError::Failed);
        for bad in [
            cat(&vec![0; 512], &one),
            cat(&cat(&small(2), &small(3)), &zero),
        ] {
            let input = cat(&zero, &bad);
            assert_eq!(jet(JET_SCALE, &input), fail);
            assert_eq!(jet(JET_LINEAR_COMBINATION_1, &cat(&input, &one)), fail);
        }
        let twice = words256(&[
            "c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5",
            "1ae168fea63dc339a3c58419466ceaeef7f632653266d0e1236431a950cfe52a",
        ]);
        let linear = |a: &[u8], b: &[u8]| cat(&cat(&one, a), &cat(&one, b));
        assert_eq!(jet(JET_LINEAR_VERIFY_1, &linear(&g, &twice)), Ok(vec![]));
        assert_eq!(jet(JET_LINEAR_VERIFY_1, &linear(&g, &g)), fail);
        let point = |a: &[u8], b: &[u8]| jet(JET_POINT_VERIFY_1, &linear(a, b));
        let key = cat(&[0], &g[..256]);
        assert_eq!(point(&key, &cat(&[0], &twice[..256])), Ok(vec![]));
        assert_eq!(point(&key, &cat(&[1], &twice[..256])), fail);
        assert_eq!(point(&[0; 257], &key), fail);
    }

    #[test]
    fn curve_maps() {
        // First, second and third SWU candidates, then both generation hashes.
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
            assert_eq!(run(op, &small(x), 3, 7), Ok(words256(&[a, b])));
        }
    }

    #[test]
    fn schnorr_verification() {
        // BIP-340 vector 0.
        let pk = "f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9";
        let r = "e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca8215";
        let s = "25f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0";
        let z = "0000000000000000000000000000000000000000000000000000000000000000";
        let bip = |x, m, r, s| run(JET_BIP_0340_VERIFY, &words256(&[x, m, r, s]), 7, 3);
        let fail = Err(JetError::Failed);
        assert_eq!(bip(pk, z, r, s), Ok(vec![]));
        // Simplicity schnorr6 and libsecp256k1 vector 6 share the key
        // and signature. Only the latter isolates odd R.y at matching R.x.
        for message in [
            "5e2d58d8b3bcdf1abadec7829054f90dda9805aab56c77333024b9d0a508b75c",
            "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89",
        ] {
            assert_eq!(
                bip(
                    "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659",
                    message,
                    "fff97bd5755eeea420453a14355235d382f6472f8568a18b2f057a1460297556",
                    "3cc27944640ac607cd107ae10923d9ef7a73c643e166be5ebeafa34b1ac553e2",
                ),
                fail
            );
        }
        assert_eq!(bip(FIELD, z, r, s), fail);
        assert_eq!(bip(pk, z, FIELD, s), fail);
        assert_eq!(bip(pk, z, r, ORDER), fail);
        // For pk = G.x and s = challenge, sG - eP is infinity.
        assert_eq!(
            bip(
                GX,
                z,
                z,
                "cacf7bce81d8a36992a1cec7955e755e1d1764aadef3a09e4ee3dda38e6a12e2"
            ),
            fail
        );
        let check = |s| run(JET_CHECK_SIG_VERIFY, &words256(&[GX, z, z, GX, s]), 3, 7);
        assert_eq!(
            check("2abd02f7dd82b0c9fa448d74233db010ca8aa46edce75a4e6e1f31be19854040"),
            Ok(vec![])
        );
        // A valid signature for plain SHA256(0^512) fails the Simplicity tag.
        assert_eq!(
            check("1bdf8742f1f105e5e55bc2f477f30ecc932c535cc4afc3620ea8fca3e93486fc"),
            fail
        );
    }

    #[test]
    fn sha_256_iv_into_is_iv() {
        let mut out = [0u32; 8];
        jet_sha_256_iv_into(&mut out);
        assert_eq!(out, sha256::IV);
    }

    /// The in-place helper agrees with [`jet_sha_256_block`] on varied inputs.
    #[test]
    fn sha_256_block_into_matches() {
        let mut h = sha256::IV;
        let mut block = [0u8; 64];
        for round in 0..8u32 {
            for (i, b) in block.iter_mut().enumerate() {
                *b = (i as u32).wrapping_mul(37).wrapping_add(round * 101) as u8;
            }
            let mut out = [0u32; 8];
            jet_sha_256_block_into::<sha256::Native>(&h, &block, &mut out);
            assert_eq!(out, jet_sha_256_block(h, &block));
            h = out;
        }
    }
}
