//! C-ABI entry points over [`simplicity_core`] for Track B binary proofs.
//!
//! Every function forwards to the Track A kernel and contains no logic of its
//! own. `just bin-build` links this crate for `aarch64-unknown-none-softfloat`
//! into a relocation-free ELF; `proofs/lean-bin/` proves the machine code of
//! each `r4s_*` symbol refines `SimplicityCore/Spec/`. The crate is not an
//! extraction root, so Hax never sees it.

#![cfg_attr(not(test), no_std)]

use simplicity_core::sha256;
use simplicity_core::types::{self, TyEntry};
use simplicity_core::{merkle, sha256::Compress};

/// Bare-metal builds abort on panic; the proved symbols have no panic paths.
#[cfg(all(not(test), target_os = "none"))]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    loop {}
}

/// [`sha256::ch`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_ch(x: u32, y: u32, z: u32) -> u32 {
    sha256::ch(x, y, z)
}

/// [`sha256::maj`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_maj(x: u32, y: u32, z: u32) -> u32 {
    sha256::maj(x, y, z)
}

/// [`sha256::bsig0`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_bsig0(x: u32) -> u32 {
    sha256::bsig0(x)
}

/// [`sha256::bsig1`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_bsig1(x: u32) -> u32 {
    sha256::bsig1(x)
}

/// [`sha256::ssig0`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_ssig0(x: u32) -> u32 {
    sha256::ssig0(x)
}

/// [`sha256::ssig1`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_ssig1(x: u32) -> u32 {
    sha256::ssig1(x)
}

/// [`sha256::round`]: writes `round(*state, k, w)` to `*out`.
///
/// # Safety
///
/// `state` must be valid for reads and `out` valid for writes of `[u32; 8]`,
/// both 4-byte aligned. They may alias: every input word is read before any
/// output word is written.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_sha256_round(
    state: *const [u32; 8],
    k: u32,
    w: u32,
    out: *mut [u32; 8],
) {
    // SAFETY: the caller upholds the pointer contract above.
    unsafe { *out = sha256::round(*state, k, w) }
}

/// [`sha256::compress_into`]: `*state = compress(*state, block)`.
///
/// The references make the C contract explicit: `state` is a valid, exclusive,
/// 4-byte-aligned `[u32; 8]` and `block` a valid `[u8; 64]` that it does not
/// overlap. Never inlined, so [`Linked`] callers reach it with `bl`.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    sha256::compress_into(state, block);
}

/// [`r4s_sha256_compress`] as the compression function of `simplicity_core`'s
/// in-place helpers: each `r4s_*` hash below reaches the proved symbol by `bl`.
pub struct Linked;

impl Compress for Linked {
    #[inline(always)]
    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        r4s_sha256_compress(state, block);
    }
}

/// [`sha256::compress_2x32_into`]: `*out = state_to_bytes(compress_2x32(*iv, left, right))`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_compress_2x32(
    iv: &[u32; 8],
    left: &[u8; 32],
    right: &[u8; 32],
    out: &mut [u8; 32],
) {
    sha256::compress_2x32_into::<Linked>(iv, left, right, out);
}

/// [`sha256::compress_half_into`]: `*out = state_to_bytes(compress_half(*iv, right))`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_compress_half(iv: &[u32; 8], right: &[u8; 32], out: &mut [u8; 32]) {
    sha256::compress_half_into::<Linked>(iv, right, out);
}

/// [`merkle::tmr_sum`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_tmr_sum(a: &[u8; 32], b: &[u8; 32], out: &mut [u8; 32]) {
    merkle::tmr_sum_into::<Linked>(a, b, out);
}

/// [`merkle::tmr_prod`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_tmr_prod(a: &[u8; 32], b: &[u8; 32], out: &mut [u8; 32]) {
    merkle::tmr_prod_into::<Linked>(a, b, out);
}

/// [`merkle::cmr_comp`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_cmr_comp(left: &[u8; 32], right: &[u8; 32], out: &mut [u8; 32]) {
    merkle::cmr_comp_into::<Linked>(left, right, out);
}

/// [`merkle::cmr_injl`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_cmr_injl(child: &[u8; 32], out: &mut [u8; 32]) {
    merkle::cmr_injl_into::<Linked>(child, out);
}

/// [`merkle::ihr_finalize`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_ihr_finalize(imr: &[u8; 32], a: &[u8; 32], b: &[u8; 32], out: &mut [u8; 32]) {
    merkle::ihr_finalize_into::<Linked>(imr, a, b, out);
}

/// [`merkle::amr_comp`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_amr_comp(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
    out: &mut [u8; 32],
) {
    merkle::amr_comp_into::<Linked>(a, b, c, left, right, out);
}

/// `0` for `Ok(v)`, after storing `v` to `*out`; the [`types::TyError`]
/// discriminant for `Err`, leaving `*out` alone.
#[inline(always)]
fn ty_result(r: Result<u32, types::TyError>, out: &mut u32) -> u32 {
    match r {
        Ok(v) => {
            *out = v;
            0
        }
        Err(e) => e as u32,
    }
}

/// [`types::ty_bit_width`] of entry `idx` of the arena `tys[..len]`.
///
/// Returns `0` and stores the width to `*out`, or returns the
/// [`types::TyError`] discriminant and leaves `*out` alone.
///
/// # Safety
///
/// `tys` must be non-null, 4-byte aligned and valid for reads of `tys_len`
/// [`TyEntry`] values that are not written for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_ty_bit_width(
    tys: *const TyEntry,
    tys_len: usize,
    len: usize,
    idx: u32,
    out: &mut u32,
) -> u32 {
    // SAFETY: the caller upholds the pointer contract above.
    let tys = unsafe { core::slice::from_raw_parts(tys, tys_len) };
    ty_result(types::ty_bit_width(tys, len, idx), out)
}

/// [`types::ty_pad_left`] of the sum at entry `idx` of the arena `tys[..len]`;
/// result convention and safety contract as for [`r4s_ty_bit_width`].
///
/// # Safety
///
/// As for [`r4s_ty_bit_width`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_ty_pad_left(
    tys: *const TyEntry,
    tys_len: usize,
    len: usize,
    idx: u32,
    out: &mut u32,
) -> u32 {
    // SAFETY: the caller upholds the pointer contract of `r4s_ty_bit_width`.
    let tys = unsafe { core::slice::from_raw_parts(tys, tys_len) };
    ty_result(types::ty_pad_left(tys, len, idx), out)
}

/// [`types::ty_pad_right`] of the sum at entry `idx` of the arena `tys[..len]`;
/// result convention and safety contract as for [`r4s_ty_bit_width`].
///
/// # Safety
///
/// As for [`r4s_ty_bit_width`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_ty_pad_right(
    tys: *const TyEntry,
    tys_len: usize,
    len: usize,
    idx: u32,
    out: &mut u32,
) -> u32 {
    // SAFETY: the caller upholds the pointer contract of `r4s_ty_bit_width`.
    let tys = unsafe { core::slice::from_raw_parts(tys, tys_len) };
    ty_result(types::ty_pad_right(tys, len, idx), out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forwarders_match_core() {
        let (x, y, z) = (0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372);
        assert_eq!(r4s_sha256_ch(x, y, z), sha256::ch(x, y, z));
        assert_eq!(r4s_sha256_maj(x, y, z), sha256::maj(x, y, z));
        assert_eq!(r4s_sha256_bsig0(x), sha256::bsig0(x));
        assert_eq!(r4s_sha256_bsig1(x), sha256::bsig1(x));
        assert_eq!(r4s_sha256_ssig0(x), sha256::ssig0(x));
        assert_eq!(r4s_sha256_ssig1(x), sha256::ssig1(x));
    }

    #[test]
    fn compress_forwarder_matches_core() {
        let mut block = [0u8; 64];
        block[..3].copy_from_slice(b"abc");
        block[3] = 0x80;
        block[63] = 24;
        let mut state = sha256::IV;
        r4s_sha256_compress(&mut state, &block);
        assert_eq!(state, sha256::compress(sha256::IV, &block));
        assert_eq!(state, sha256::bytes_to_state(&sha256::hash_bytes(b"abc")));
    }

    #[test]
    fn round_forwarder_matches_core_and_allows_aliasing() {
        let state = sha256::IV;
        let (k, w) = (sha256::K[0], 0x6162_6380);
        let expected = sha256::round(state, k, w);

        let mut out = [0u32; 8];
        // SAFETY: distinct, live, aligned `[u32; 8]` buffers.
        unsafe { r4s_sha256_round(&state, k, w, &mut out) };
        assert_eq!(out, expected);

        let mut inout = state;
        let p = &raw mut inout;
        // SAFETY: one live, aligned buffer used as both input and output.
        unsafe { r4s_sha256_round(p, k, w, p) };
        assert_eq!(inout, expected);
    }

    #[test]
    fn merkle_exports_match_core() {
        let (a, b, c) = (merkle::tmr_unit(), merkle::cmr_unit(), merkle::cmr_iden());
        let (l, r) = (merkle::tmr_sum(&a, &b), merkle::tmr_prod(&b, &c));
        let iv = sha256::IV;
        let mut out = [0u8; 32];
        r4s_compress_2x32(&iv, &l, &r, &mut out);
        assert_eq!(
            out,
            sha256::state_to_bytes(sha256::compress_2x32(iv, &l, &r))
        );
        r4s_compress_half(&iv, &r, &mut out);
        assert_eq!(out, sha256::state_to_bytes(sha256::compress_half(iv, &r)));
        r4s_tmr_sum(&a, &b, &mut out);
        assert_eq!(out, merkle::tmr_sum(&a, &b));
        r4s_tmr_prod(&a, &b, &mut out);
        assert_eq!(out, merkle::tmr_prod(&a, &b));
        r4s_cmr_comp(&l, &r, &mut out);
        assert_eq!(out, merkle::cmr_comp(&l, &r));
        r4s_cmr_injl(&c, &mut out);
        assert_eq!(out, merkle::cmr_injl(&c));
        r4s_ihr_finalize(&a, &b, &c, &mut out);
        assert_eq!(out, merkle::ihr_finalize(&a, &b, &c));
        r4s_amr_comp(&a, &b, &c, &l, &r, &mut out);
        assert_eq!(out, merkle::amr_comp(&a, &b, &c, &l, &r));
    }

    type Export = unsafe extern "C" fn(*const TyEntry, usize, usize, u32, &mut u32) -> u32;
    type Core = fn(&[TyEntry], usize, u32) -> Result<u32, types::TyError>;
    const CASES: [(Export, Core); 3] = [
        (r4s_ty_bit_width, types::ty_bit_width),
        (r4s_ty_pad_left, types::ty_pad_left),
        (r4s_ty_pad_right, types::ty_pad_right),
    ];

    #[test]
    fn type_exports_match_core() {
        let mut tys = [types::ty_unit_entry(); 4];
        let mut tmrs = [[0u8; 32]; 4];
        let mut len = 0;
        let one = types::ty_push_unit(&mut tys, &mut tmrs, &mut len).unwrap();
        let two = types::ty_push_sum(&mut tys, &mut tmrs, &mut len, one, one).unwrap();
        let four = types::ty_push_prod(&mut tys, &mut tmrs, &mut len, two, two).unwrap();
        let sum = types::ty_push_sum(&mut tys, &mut tmrs, &mut len, two, four).unwrap();
        let p = tys.as_ptr();
        for tys_len in [0, 2, 4] {
            for idx in [one, two, four, sum, 7] {
                for (export, core) in CASES {
                    let mut out = 0xdead_beef;
                    // SAFETY: `p` points to `tys`, which holds `tys_len <= 4` entries.
                    let code = unsafe { export(p, tys_len, len, idx, &mut out) };
                    match core(&tys[..tys_len], len, idx) {
                        Ok(v) => assert_eq!((code, out), (0, v)),
                        Err(e) => assert_eq!((code, out), (e as u32, 0xdead_beef)),
                    }
                }
            }
        }
    }
}
