//! C-ABI entry points over [`simplicity_core`] for Track B binary proofs.
//!
//! Every function forwards to the Track A kernel and contains no logic of its
//! own. `just bin-build` links this crate for `aarch64-unknown-none-softfloat`
//! into a relocation-free ELF; `proofs/lean-bin/` proves the machine code of
//! each `r4s_*` symbol refines `SimplicityCore/Spec/`. The crate is not an
//! extraction root, so Hax never sees it.

#![cfg_attr(not(test), no_std)]

use simplicity_core::sha256;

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
/// overlap.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    sha256::compress_into(state, block);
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
}
