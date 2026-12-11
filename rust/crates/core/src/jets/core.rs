//! The first eleven core jets of `Core` in
//! `rust-simplicity/src/jet/init/core.rs`, with the semantics of their C
//! implementations in `simplicity-sys/depend/simplicity/jets.c`.
//!
//! | id | jet             | type                      | cells in/out | cost |
//! |----|-----------------|---------------------------|--------------|------|
//! | 0  | `verify`        | `2 ⊢ 1`                   | 1 / 0        | 44   |
//! | 1  | `add_32`        | `2^64 ⊢ 2 × 2^32`         | 64 / 33      | 92   |
//! | 2  | `full_add_32`   | `2 × 2^64 ⊢ 2 × 2^32`     | 65 / 33      | 96   |
//! | 3  | `eq_32`         | `2^64 ⊢ 2`                | 64 / 1       | 74   |
//! | 4  | `and_32`        | `2^64 ⊢ 2^32`             | 64 / 32      | 77   |
//! | 5  | `or_32`         | `2^64 ⊢ 2^32`             | 64 / 32      | 80   |
//! | 6  | `xor_32`        | `2^64 ⊢ 2^32`             | 64 / 32      | 77   |
//! | 7  | `ch_32`         | `2^32 × 2^64 ⊢ 2^32`      | 96 / 32      | 69   |
//! | 8  | `maj_32`        | `2^32 × 2^64 ⊢ 2^32`      | 96 / 32      | 73   |
//! | 9  | `sha_256_iv`    | `1 ⊢ 2^256`               | 0 / 256      | 92   |
//! | 10 | `sha_256_block` | `2^256 × 2^512 ⊢ 2^256`   | 768 / 256    | 765  |
//!
//! Costs are in milliweight. The identifier `id` is the [`Node::aux0`] of a
//! jet node, so [`CORE_JET_COSTS`] is the `jet_costs` slice of
//! [`compute_bounds_into`].
//!
//! The arithmetic of each jet is a pure function (`jet_add_32`, ...);
//! [`exec_core_jet`] decodes the input cells, applies it, and encodes the
//! output cells, in the layout of the [parent module](super).
//!
//! [`Node::aux0`]: crate::node::Node::aux0
//! [`compute_bounds_into`]: crate::analysis::compute_bounds_into

#![forbid(unsafe_code)]
#![allow(
    clippy::question_mark,
    reason = "explicit `match` keeps extraction free of `Try`/`FromResidual` calls"
)]

use super::{
    JetError, range_fits, read_bit, read_bytes_64, read_u32, read_u32s_8, write_bit, write_u32,
    write_u32s_8,
};
use crate::node::{self, Node, NodeError, NodeRoots};
use crate::sha256;
use crate::types::{TY_PROD, TyEntry};

/// Identifier of `verify : 2 ⊢ 1`.
pub const JET_VERIFY: u32 = 0;
/// Identifier of `add_32 : 2^64 ⊢ 2 × 2^32`.
pub const JET_ADD_32: u32 = 1;
/// Identifier of `full_add_32 : 2 × 2^64 ⊢ 2 × 2^32`.
pub const JET_FULL_ADD_32: u32 = 2;
/// Identifier of `eq_32 : 2^64 ⊢ 2`.
pub const JET_EQ_32: u32 = 3;
/// Identifier of `and_32 : 2^64 ⊢ 2^32`.
pub const JET_AND_32: u32 = 4;
/// Identifier of `or_32 : 2^64 ⊢ 2^32`.
pub const JET_OR_32: u32 = 5;
/// Identifier of `xor_32 : 2^64 ⊢ 2^32`.
pub const JET_XOR_32: u32 = 6;
/// Identifier of `ch_32 : 2^32 × 2^64 ⊢ 2^32`.
pub const JET_CH_32: u32 = 7;
/// Identifier of `maj_32 : 2^32 × 2^64 ⊢ 2^32`.
pub const JET_MAJ_32: u32 = 8;
/// Identifier of `sha_256_iv : 1 ⊢ 2^256`.
pub const JET_SHA_256_IV: u32 = 9;
/// Identifier of `sha_256_block : 2^256 × 2^512 ⊢ 2^256`.
pub const JET_SHA_256_BLOCK: u32 = 10;

/// Number of core jets; identifiers are `0..CORE_JET_COUNT`.
pub const CORE_JET_COUNT: usize = 11;

/// Bit width of each core jet's source type.
pub const CORE_JET_IN_BITS: [u32; CORE_JET_COUNT] = [1, 64, 65, 64, 64, 64, 64, 96, 96, 0, 768];

/// Bit width of each core jet's target type.
pub const CORE_JET_OUT_BITS: [u32; CORE_JET_COUNT] = [0, 33, 33, 1, 32, 32, 32, 32, 32, 256, 256];

/// Cost of each core jet in milliweight (`Core::cost`).
pub const CORE_JET_COSTS: [u32; CORE_JET_COUNT] = [44, 92, 96, 74, 77, 80, 77, 69, 73, 92, 765];

/// CMR of each core jet (`Core::cmr`).
#[rustfmt::skip]
pub const CORE_JET_CMRS: [[u8; 32]; CORE_JET_COUNT] = [
    // verify
    [
        0xcd, 0xca, 0x2a, 0x05, 0xe5, 0x2c, 0xef, 0xa5,
        0x9d, 0xc7, 0xa5, 0xb0, 0xda, 0xe2, 0x20, 0x98,
        0xfb, 0x89, 0x6e, 0x39, 0x13, 0xbf, 0xdd, 0x44,
        0x6b, 0x59, 0x4e, 0x1f, 0x92, 0x50, 0x78, 0x3e,
    ],
    // add_32
    [
        0x46, 0x68, 0xcd, 0x55, 0xe8, 0xd1, 0x59, 0x19,
        0x53, 0x32, 0x70, 0x14, 0xec, 0x64, 0xc8, 0xe7,
        0xd5, 0x2b, 0x86, 0xb5, 0x3e, 0x11, 0xc0, 0x14,
        0x57, 0xea, 0xf2, 0xc3, 0xd3, 0xce, 0xbf, 0x9f,
    ],
    // full_add_32
    [
        0xa7, 0xaf, 0xd0, 0x40, 0xfc, 0xb0, 0xb2, 0xf2,
        0x71, 0x90, 0x78, 0x1a, 0xe5, 0x3a, 0x6c, 0xca,
        0x00, 0xe9, 0xfe, 0x59, 0x53, 0x11, 0x15, 0xc2,
        0x58, 0xcc, 0xb6, 0x9d, 0x3b, 0xe5, 0xa2, 0x13,
    ],
    // eq_32
    [
        0xf5, 0xd6, 0xed, 0xc8, 0xb6, 0x16, 0x4e, 0x12,
        0x5b, 0xbb, 0xef, 0x08, 0xc9, 0xe0, 0x8a, 0x1e,
        0x6f, 0xd4, 0x92, 0xf5, 0xbd, 0xca, 0x6f, 0xdc,
        0x8b, 0x5f, 0x5a, 0x6f, 0x05, 0xc5, 0xab, 0x96,
    ],
    // and_32
    [
        0x13, 0xb0, 0x2c, 0x4c, 0x60, 0xae, 0x6e, 0xa4,
        0x91, 0x16, 0x16, 0x49, 0xac, 0xf9, 0xa4, 0x7a,
        0x70, 0x25, 0xaf, 0x84, 0x7d, 0x5f, 0x58, 0x1e,
        0x6f, 0x1c, 0xcc, 0xfb, 0x21, 0xd3, 0x00, 0x1d,
    ],
    // or_32
    [
        0x35, 0x52, 0x38, 0x3a, 0x57, 0xff, 0xb4, 0x8d,
        0x63, 0xa0, 0x33, 0x7a, 0xf0, 0xdd, 0x6e, 0xfa,
        0xb6, 0xb4, 0x6c, 0x5d, 0xe1, 0x72, 0x0e, 0x42,
        0x0b, 0xdd, 0x1c, 0x82, 0x27, 0x6b, 0xc9, 0xa9,
    ],
    // xor_32
    [
        0xd5, 0xae, 0x27, 0x12, 0xed, 0xea, 0xf6, 0x76,
        0x52, 0x0f, 0xa3, 0xba, 0x0f, 0x40, 0xbf, 0x4a,
        0x16, 0x57, 0x43, 0x7e, 0xff, 0xbd, 0x99, 0x86,
        0xd0, 0x6a, 0xe8, 0x1b, 0x29, 0xa4, 0xf9, 0x8c,
    ],
    // ch_32
    [
        0xed, 0x93, 0xbe, 0xf1, 0xf6, 0x6e, 0x3a, 0x75,
        0xe6, 0x12, 0x06, 0x02, 0xec, 0xee, 0x67, 0x40,
        0x65, 0x3e, 0x7b, 0xd4, 0x6e, 0x07, 0xeb, 0x77,
        0x14, 0x4e, 0xf1, 0xbb, 0x2c, 0x9d, 0xe5, 0x3d,
    ],
    // maj_32
    [
        0x55, 0x54, 0x34, 0x9b, 0x58, 0x4f, 0x5c, 0x38,
        0x72, 0xc7, 0xf4, 0xf2, 0x57, 0x82, 0x9e, 0x2a,
        0xe8, 0x22, 0xd8, 0x23, 0x42, 0x4c, 0xeb, 0x95,
        0x98, 0xf0, 0x83, 0x18, 0x58, 0x6a, 0x88, 0x07,
    ],
    // sha_256_iv
    [
        0x12, 0xe4, 0x59, 0x37, 0x51, 0xc9, 0x46, 0x3b,
        0x56, 0x25, 0x03, 0xc1, 0x40, 0xd7, 0x8b, 0x3b,
        0x75, 0x7a, 0x1f, 0x4f, 0x16, 0x32, 0x1d, 0x28,
        0x62, 0xd3, 0x25, 0x43, 0x85, 0x38, 0x97, 0x1b,
    ],
    // sha_256_block
    [
        0x45, 0x35, 0xf3, 0xe1, 0xab, 0x9f, 0x1b, 0x75,
        0x7a, 0x06, 0x91, 0x37, 0xe1, 0xd5, 0xb1, 0xca,
        0xad, 0x8e, 0x31, 0xf7, 0x8d, 0xc5, 0xfb, 0xd0,
        0x73, 0x46, 0x49, 0xf9, 0x40, 0xa7, 0xfc, 0x96,
    ],
];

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

/// Word parameters are exponents, as in `ty_push_word`.
#[derive(Clone, Copy)]
enum JetType {
    Unit,
    Word(u32),
    Pair(u32, u32),
}

const CORE_JET_ARROWS: [(JetType, JetType); CORE_JET_COUNT] = {
    use JetType::{Pair, Unit, Word};
    [
        (Word(0), Unit),
        (Word(6), Pair(0, 5)),
        (Pair(0, 6), Pair(0, 5)),
        (Word(6), Word(0)),
        (Word(6), Word(5)),
        (Word(6), Word(5)),
        (Word(6), Word(5)),
        (Pair(5, 6), Word(5)),
        (Pair(5, 6), Word(5)),
        (Unit, Word(8)),
        (Pair(8, 9), Word(8)),
    ]
};

fn matches_type(tys: &[TyEntry], len: usize, idx: u32, ty: JetType) -> bool {
    match ty {
        JetType::Unit => node::ty_is_unit(tys, len, idx),
        JetType::Word(n) => node::ty_is_word(tys, len, idx, n),
        JetType::Pair(m, n) => match node::ty_split(tys, len, idx, TY_PROD, NodeError::InvalidType)
        {
            Ok((l, r)) => node::ty_is_word(tys, len, l, m) && node::ty_is_word(tys, len, r, n),
            Err(_) => false,
        },
    }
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
    let (src, tgt) = CORE_JET_ARROWS[i];
    if !matches_type(tys, ty_len, src_ty, src) || !matches_type(tys, ty_len, tgt_ty, tgt) {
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

/// `b` as a cell value.
fn bit_of(b: bool) -> u8 {
    if b { 1 } else { 0 }
}

/// Writes the cell `c` followed by the 32 cells of `s` at `w`.
fn write_carry_u32(cells: &mut [u8], w: u32, c: bool, s: u32) -> Result<(), JetError> {
    let w1 = match w.checked_add(1) {
        Some(p) => p,
        None => return Err(JetError::OutOfBounds),
    };
    if let Err(e) = write_bit(cells, w, bit_of(c)) {
        return Err(e);
    }
    write_u32(cells, w1, s)
}

/// The words `(x, y)` of the 64 cells at `r`.
fn read_u32_pair(cells: &[u8], r: u32) -> Result<(u32, u32), JetError> {
    let r1 = match r.checked_add(32) {
        Some(p) => p,
        None => return Err(JetError::OutOfBounds),
    };
    let x = match read_u32(cells, r) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    match read_u32(cells, r1) {
        Ok(y) => Ok((x, y)),
        Err(e) => Err(e),
    }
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

/// The jets `2^64 ⊢ B`: `add_32`, `eq_32`, `and_32`, `or_32`, `xor_32`.
fn exec_u32_pair(jet_id: u32, cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let (x, y) = match read_u32_pair(cells, r) {
        Ok(xy) => xy,
        Err(e) => return Err(e),
    };
    if jet_id == JET_ADD_32 {
        let (c, s) = jet_add_32(x, y);
        write_carry_u32(cells, w, c, s)
    } else if jet_id == JET_EQ_32 {
        write_bit(cells, w, bit_of(jet_eq_32(x, y)))
    } else if jet_id == JET_AND_32 {
        write_u32(cells, w, jet_and_32(x, y))
    } else if jet_id == JET_OR_32 {
        write_u32(cells, w, jet_or_32(x, y))
    } else if jet_id == JET_XOR_32 {
        write_u32(cells, w, jet_xor_32(x, y))
    } else {
        Err(JetError::Unsupported)
    }
}

/// `full_add_32 : 2 × 2^64 ⊢ 2 × 2^32`.
fn exec_full_add_32(cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let c = match read_bit(cells, r) {
        Ok(b) => b == 1,
        Err(e) => return Err(e),
    };
    let r1 = match r.checked_add(1) {
        Some(p) => p,
        None => return Err(JetError::OutOfBounds),
    };
    let (x, y) = match read_u32_pair(cells, r1) {
        Ok(xy) => xy,
        Err(e) => return Err(e),
    };
    let (carry, s) = jet_full_add_32(c, x, y);
    write_carry_u32(cells, w, carry, s)
}

/// The jets `2^32 × 2^64 ⊢ 2^32`: `ch_32` and `maj_32`.
fn exec_u32_triple(jet_id: u32, cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let r1 = match r.checked_add(32) {
        Some(p) => p,
        None => return Err(JetError::OutOfBounds),
    };
    let x = match read_u32(cells, r) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (y, z) = match read_u32_pair(cells, r1) {
        Ok(yz) => yz,
        Err(e) => return Err(e),
    };
    if jet_id == JET_CH_32 {
        write_u32(cells, w, jet_ch_32(x, y, z))
    } else if jet_id == JET_MAJ_32 {
        write_u32(cells, w, jet_maj_32(x, y, z))
    } else {
        Err(JetError::Unsupported)
    }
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
    if !range_fits(cells.len(), r_cursor, in_bits) || !range_fits(cells.len(), w_cursor, out_bits) {
        return Err(JetError::OutOfBounds);
    }
    let res = if jet_id == JET_VERIFY {
        exec_verify(cells, r_cursor)
    } else if jet_id == JET_ADD_32
        || jet_id == JET_EQ_32
        || jet_id == JET_AND_32
        || jet_id == JET_OR_32
        || jet_id == JET_XOR_32
    {
        exec_u32_pair(jet_id, cells, r_cursor, w_cursor)
    } else if jet_id == JET_FULL_ADD_32 {
        exec_full_add_32(cells, r_cursor, w_cursor)
    } else if jet_id == JET_CH_32 || jet_id == JET_MAJ_32 {
        exec_u32_triple(jet_id, cells, r_cursor, w_cursor)
    } else if jet_id == JET_SHA_256_IV {
        write_u32s_8(cells, w_cursor, sha256::IV)
    } else if jet_id == JET_SHA_256_BLOCK {
        exec_sha_256_block(cells, r_cursor, w_cursor)
    } else {
        Err(JetError::Unsupported)
    };
    match res {
        Ok(()) => Ok(out_bits),
        Err(e) => Err(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_arena::{Arena, bits, bits_of, cells_of, jet_tys};

    const OOB: JetError = JetError::OutOfBounds;

    /// `Core::cmr` of each jet, from `rust-simplicity/src/jet/init/core.rs`.
    const CMR_HEX: [&str; CORE_JET_COUNT] = [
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
        for (id, (src, tgt)) in t.arrows.into_iter().enumerate() {
            let j = a.core_jet(src, tgt, id as u32);
            assert_eq!(a.node(j).aux0, id as u32);
            assert_eq!(a.cmr(j), CORE_JET_CMRS[id]);
        }

        let fake_bit = a.prod(a.one, t.two);
        let fake_word = a.prod(a.one, t.w64);
        let fake_carry = a.prod(fake_bit, t.w32);
        for (src, tgt, id) in [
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
            CORE_JET_COSTS,
            [44, 92, 96, 74, 77, 80, 77, 69, 73, 92, 765]
        );
        for j in 0..CORE_JET_COUNT {
            let id = j as u32;
            assert_eq!(CORE_JET_CMRS[j], hex32(CMR_HEX[j]), "CMR of jet {j}");
            assert_eq!(core_jet_cmr(id), Ok(CORE_JET_CMRS[j]));
            assert_eq!(core_jet_cost(id), Ok(CORE_JET_COSTS[j]));
            assert_eq!(core_jet_in_bits(id), Ok(CORE_JET_IN_BITS[j]));
            assert_eq!(core_jet_out_bits(id), Ok(CORE_JET_OUT_BITS[j]));
        }
        // `2`, `2^64`, `2 × 2^64`, `2^32 × 2^64`, `1`, `2^256 × 2^512`.
        let ins = [1, 64, 65, 64, 64, 64, 64, 96, 96, 0, 768];
        // `1`, `2 × 2^32`, `2`, `2^32`, `2^256`.
        let outs = [0, 33, 33, 1, 32, 32, 32, 32, 32, 256, 256];
        assert_eq!((CORE_JET_IN_BITS, CORE_JET_OUT_BITS), (ins, outs));
        for id in [11, 12, 255, u32::MAX] {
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
        let len = (r.max(w) + 768 + 256).div_ceil(8) as usize;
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
        // 800 cells.
        let mut cells = [0x5au8; 100];
        let before = cells;
        for j in 0..CORE_JET_COUNT as u32 {
            let (n_in, n_out) = (CORE_JET_IN_BITS[j as usize], CORE_JET_OUT_BITS[j as usize]);
            // Each range one cell too long, or overflowing `u32`.
            if n_in > 0 {
                let r = 800 - n_in + 1;
                assert_eq!(exec_core_jet(j, &mut cells, r, 0), Err(OOB), "jet {j} r");
                let r = u32::MAX - n_in + 1;
                assert_eq!(exec_core_jet(j, &mut cells, r, 0), Err(OOB), "jet {j} r");
            }
            if n_out > 0 {
                let w = 800 - n_out + 1;
                assert_eq!(exec_core_jet(j, &mut cells, 0, w), Err(OOB), "jet {j} w");
                let w = u32::MAX - n_out + 1;
                assert_eq!(exec_core_jet(j, &mut cells, 0, w), Err(OOB), "jet {j} w");
            }
            assert_eq!(exec_core_jet(j, &mut [], 0, 0), Err(OOB), "jet {j} empty");
        }
        assert_eq!(cells, before);
        for id in [11, 12, u32::MAX] {
            assert_eq!(
                exec_core_jet(id, &mut cells, 0, 0),
                Err(JetError::Unsupported)
            );
        }
        // Zero-width ranges fit at the end of the cells, but not past it.
        assert_eq!(exec_core_jet(JET_SHA_256_IV, &mut cells, 800, 0), Ok(256));
        assert_eq!(exec_core_jet(JET_SHA_256_IV, &mut cells, 801, 0), Err(OOB));
        write_bit(&mut cells, 0, 1).unwrap();
        assert_eq!(exec_core_jet(JET_VERIFY, &mut cells, 0, 800), Ok(0));
        assert_eq!(exec_core_jet(JET_VERIFY, &mut cells, 0, 801), Err(OOB));
        // A failing jet writes nothing either.
        write_bit(&mut cells, 0, 0).unwrap();
        let before = cells;
        assert_eq!(
            exec_core_jet(JET_VERIFY, &mut cells, 0, 0),
            Err(JetError::Failed)
        );
        assert_eq!(cells, before);
    }
}
