//! Chain-independent transaction fields, byte encodings and Taproot kernels.
//! Hashes use wire order.
//! Callers supply the digests of scripts and annex payloads.

use super::ctx8::{Sha256Ctx8, read_ctx8, write_ctx8};
use super::{JetError, read_bit, read_u32s_8, secp256k1_curve, write_bit, write_u32s_8};
use crate::sha256::{self, IV, bytes_to_state, state_to_bytes};

pub type Hash = [u8; 32];

#[derive(Clone, Copy)]
pub struct HeaderView {
    pub version: u32,
    pub lock_time: u32,
    pub txid: Hash,
}

#[derive(Clone, Copy)]
pub struct OptHash {
    pub present: bool,
    pub digest: Hash,
}

#[derive(Clone, Copy)]
pub struct BaseInputView {
    pub prev_txid: Hash,
    pub vout: u32,
    pub sequence: u32,
    pub script_sig_hash: Hash,
    pub annex_hash: OptHash,
    pub spent_script_hash: Hash,
}

#[derive(Clone, Copy)]
pub struct TapView<'a> {
    /// The leaf version returned by [`parse_control_block`] has its parity bit cleared.
    pub leaf_version: u8,
    pub internal_key: Hash,
    pub script_cmr: Hash,
    pub path: &'a [Hash],
}

#[derive(Clone, Copy)]
pub struct TapCache {
    pub tapleaf_hash: Hash,
    pub tappath_hash: Hash,
    pub tap_env_hash: Hash,
}

fn copy_hash(data: &[u8], start: usize) -> Hash {
    let mut out = [0; 32];
    let mut i = 0;
    while i < 32 {
        let j = start.wrapping_add(i);
        if j < data.len() {
            out[i] = data[j];
        }
        i += 1;
    }

    out
}

/// Copy the Merkle path into caller storage and return the leaf version, internal key and path length.
/// This parses the control block without checking the spending commitment.
/// Invalid lengths return [`JetError::Failed`] and insufficient path storage returns [`JetError::OutOfBounds`].
pub fn parse_control_block(
    control: &[u8],
    path: &mut [Hash],
) -> Result<(u8, Hash, usize), JetError> {
    if control.len() < 33 {
        return Err(JetError::Failed);
    }
    let bytes = control.len().wrapping_sub(33);
    let depth = bytes / 32;
    if bytes & 31 != 0 || depth > 128 {
        return Err(JetError::Failed);
    }
    if depth > path.len() {
        return Err(JetError::OutOfBounds);
    }

    let version = control[0] & 0xfe;
    let mut i = 0;
    while i < depth {
        if i < path.len() {
            path[i] = copy_hash(control, 33usize.wrapping_add(i.wrapping_mul(32)));
        }
        i += 1;
    }

    Ok((version, copy_hash(control, 1), depth))
}

pub(super) fn stream() -> Sha256Ctx8 {
    Sha256Ctx8 {
        h: IV,
        block: [0; 64],
        bytes: 0,
    }
}

/// All transaction component lengths are bounded by the 32-bit row counts.
/// External contexts are checked separately before publishing a result.
pub(super) fn ctx8_append_bytes(ctx: &mut Sha256Ctx8, data: &[u8]) {
    let mut i = 0;
    while i < data.len() {
        let off = (ctx.bytes & 63) as usize;
        ctx.block[off] = data[i];
        ctx.bytes = ctx.bytes.wrapping_add(1);
        if off == 63 {
            ctx.h = sha256::compress(ctx.h, &ctx.block);
            ctx.block = [0; 64];
        }
        i += 1;
    }
}

pub(super) fn finish(ctx: Sha256Ctx8) -> Hash {
    state_to_bytes(sha256::finalize(ctx.h, ctx.block, ctx.bytes))
}

pub(super) fn append_opt(ctx: &mut Sha256Ctx8, h: &OptHash) {
    if h.present {
        ctx8_append_bytes(ctx, &[1]);
        ctx8_append_bytes(ctx, &h.digest);
    } else {
        ctx8_append_bytes(ctx, &[0]);
    }
}

pub(super) fn append_outpoint(ctx: &mut Sha256Ctx8, txid: &Hash, vout: u32) {
    ctx8_append_bytes(ctx, txid);
    ctx8_append_bytes(ctx, &vout.to_be_bytes());
}

pub(super) fn pair(a: &Hash, b: &Hash) -> Hash {
    state_to_bytes(sha256::finalize(
        sha256::compress_2x32(IV, a, b),
        [0; 64],
        64,
    ))
}

pub(super) fn triple(a: &Hash, b: &Hash, c: &Hash) -> Hash {
    let mut ctx = Sha256Ctx8 {
        h: sha256::compress_2x32(IV, a, b),
        block: [0; 64],
        bytes: 64,
    };
    ctx8_append_bytes(&mut ctx, c);
    finish(ctx)
}

/// The midstate `tag` already commits to two copies of the tag digest.
fn tagged_hash(tag: &[u32; 8], a: &Hash, b: &Hash) -> Hash {
    state_to_bytes(sha256::finalize(
        sha256::compress_2x32(*tag, a, b),
        [0; 64],
        128,
    ))
}

fn leaf(tag: &[u32; 8], version: u8, cmr: &Hash) -> Hash {
    let mut ctx = Sha256Ctx8 {
        h: *tag,
        block: [0; 64],
        bytes: 64,
    };

    ctx8_append_bytes(&mut ctx, &[version, 32]);
    ctx8_append_bytes(&mut ctx, cmr);
    finish(ctx)
}

fn path_hash(hashes: &[Hash]) -> Hash {
    let mut path = stream();
    let mut i = 0;
    while i < hashes.len() {
        ctx8_append_bytes(&mut path, &hashes[i]);
        i += 1;
    }

    finish(path)
}

/// Commit to the leaf, the ordered path and the internal key for one spend.
pub fn compute_tap_cache(tap: &TapView, leaf_tag_midstate: &[u32; 8]) -> TapCache {
    let tapleaf_hash = leaf(leaf_tag_midstate, tap.leaf_version, &tap.script_cmr);
    let tappath_hash = path_hash(tap.path);

    TapCache {
        tapleaf_hash,
        tappath_hash,
        tap_env_hash: triple(&tapleaf_hash, &tappath_hash, &tap.internal_key),
    }
}

/// Hash a 32-byte Simplicity script commitment with leaf version `0xbe`.
pub fn build_tapleaf_simplicity(tag: &[u32; 8], cmr: &Hash) -> Hash {
    leaf(tag, 0xbe, cmr)
}

pub(crate) fn compare(a: &Hash, b: &Hash) -> i8 {
    let mut i = 0;
    while i < 32 {
        if a[i] != b[i] {
            return if a[i] < b[i] { -1 } else { 1 };
        }
        i += 1;
    }

    0
}

/// Hash the two branch children in lexicographic byte order.
pub fn build_tapbranch(tag: &[u32; 8], a: &Hash, b: &Hash) -> Hash {
    if compare(a, b) < 0 {
        tagged_hash(tag, a, b)
    } else {
        tagged_hash(tag, b, a)
    }
}

/// Tweak the x-only internal key with the tagged hash of the key and Merkle root.
pub fn build_taptweak(tag: &[u32; 8], key: &Hash, root: &Hash) -> Result<Hash, JetError> {
    secp256k1_curve::tweak_add(key, &tagged_hash(tag, key, root))
}

/// Return the active height lock or zero for a final transaction or a timestamp.
pub fn tx_lock_height(lock: u32, is_final: bool) -> u32 {
    if !is_final && lock < 500_000_000 {
        lock
    } else {
        0
    }
}

/// Return the active time lock or zero for a final transaction or a block height.
pub fn tx_lock_time(lock: u32, is_final: bool) -> u32 {
    if !is_final && lock >= 500_000_000 {
        lock
    } else {
        0
    }
}

pub(super) fn check_lock(x: u32, limit: u32) -> Result<(), JetError> {
    if x <= limit {
        Ok(())
    } else {
        Err(JetError::Failed)
    }
}

pub fn check_lock_height(x: u32, lock: u32, is_final: bool) -> Result<(), JetError> {
    check_lock(x, tx_lock_height(lock, is_final))
}

pub fn check_lock_time(x: u32, lock: u32, is_final: bool) -> Result<(), JetError> {
    check_lock(x, tx_lock_time(lock, is_final))
}

pub(super) fn read_hash(cells: &[u8], r: u32) -> Result<Hash, JetError> {
    Ok(state_to_bytes(checked!(h: read_u32s_8(cells, r))))
}

pub(super) fn write_hash(cells: &mut [u8], w: u32, hash: &Hash) -> Result<(), JetError> {
    write_u32s_8(cells, w, bytes_to_state(hash))
}

pub(super) fn write_opt(cells: &mut [u8], w: u32, hash: &OptHash) -> Result<(), JetError> {
    checked!(write_bit(cells, w, hash.present as u8));

    if hash.present {
        write_hash(cells, w.wrapping_add(1), &hash.digest)
    } else {
        Ok(())
    }
}

pub(super) fn publish_ctx8(cells: &mut [u8], w: u32, ctx: &Sha256Ctx8) -> Result<(), JetError> {
    if ctx.bytes >= 1 << 61 {
        Err(JetError::Failed)
    } else {
        write_ctx8(cells, w, ctx)
    }
}

pub(super) fn annex_hash(cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let mut ctx = checked!(v: read_ctx8(cells, r));
    let present = checked!(v: read_bit(cells, r.wrapping_add(830))) != 0;
    let digest = if present {
        checked!(h: read_hash(cells, r.wrapping_add(831)))
    } else {
        [0; 32]
    };

    append_opt(&mut ctx, &OptHash { present, digest });
    publish_ctx8(cells, w, &ctx)
}

pub(super) fn outpoint_hash(cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let mut ctx = checked!(v: read_ctx8(cells, r));
    let txid = checked!(h: read_hash(cells, r.wrapping_add(830)));
    let vout = checked!(v: super::read_u32(cells, r.wrapping_add(1086)));

    append_outpoint(&mut ctx, &txid, vout);
    publish_ctx8(cells, w, &ctx)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn absolute_locks_switch_units_at_the_timestamp_threshold() {
        for (lock, height, time) in [
            (499_999_999, 499_999_999, 0),
            (500_000_000, 0, 500_000_000),
            (500_000_001, 0, 500_000_001),
        ] {
            for (is_final, height, time) in [(false, height, time), (true, 0, 0)] {
                assert_eq!(check_lock_height(height, lock, is_final), Ok(()));
                assert_eq!(check_lock_time(time, lock, is_final), Ok(()));
                assert_eq!(
                    check_lock_height(height + 1, lock, is_final),
                    Err(JetError::Failed)
                );
                assert_eq!(
                    check_lock_time(time + 1, lock, is_final),
                    Err(JetError::Failed)
                );
            }
        }
    }

    #[test]
    fn control_blocks_mask_parity_and_copy_only_the_path() {
        let control: Vec<_> = (0..33 + 32 * 129)
            .map(|i| 0xbfu8.wrapping_add(i as u8))
            .collect();
        let mut path = [[0; 32]; 128];

        for n in [0, 32, 34, 64, control.len()] {
            assert_eq!(
                parse_control_block(&control[..n], &mut path),
                Err(JetError::Failed)
            );
        }
        assert_eq!(
            parse_control_block(&control[..65], &mut path[..0]),
            Err(JetError::OutOfBounds)
        );

        for depth in [0, 1, 128] {
            let block = &control[..33 + 32 * depth];

            let (version, key, len) = parse_control_block(block, &mut path).unwrap();

            assert_eq!((version, len, key.as_slice()), (0xbe, depth, &block[1..33]));
            assert_eq!(path[..depth].concat(), block[33..]);
            assert!(path[depth..].iter().all(|hash| *hash == [0; 32]));
        }
    }
}
