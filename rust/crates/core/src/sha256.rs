//! FIPS 180-4 SHA-256 compression and the BIP-340 tagged-midstate helpers used
//! by Simplicity's Merkle roots (TMR, CMR, IMR, IHR, AMR).
//!
//! Every function is written for Hax/Charon/Aeneas extraction: fixed-size
//! arrays, indexed `while` loops, and wrapping `u32` arithmetic only. There are
//! no iterators, closures, recursion, or fallible conversions.
//!
//! The 64-byte block layouts of [`compress_half`] and
//! [`compress_weight_then_32`] match `MidstateExt::update_0_then_32` and
//! `MidstateExt::update_weight_then_32` in `rust-simplicity`.

#![forbid(unsafe_code)]

/// FIPS 180-4 §5.3.3 initial hash value H⁽⁰⁾.
pub const IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// FIPS 180-4 §4.2.2 round constants K₀ … K₆₃.
#[rustfmt::skip]
pub const K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7, 0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
];

/// `Ch(x, y, z)` (FIPS 180-4 §4.1.2, eq. 4.2).
#[must_use]
pub fn ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (!x & z)
}

/// `Maj(x, y, z)` (FIPS 180-4 §4.1.2, eq. 4.3).
#[must_use]
pub fn maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

/// `Σ₀(x)` (FIPS 180-4 §4.1.2, eq. 4.4).
#[must_use]
pub fn bsig0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}

/// `Σ₁(x)` (FIPS 180-4 §4.1.2, eq. 4.5).
#[must_use]
pub fn bsig1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}

/// `σ₀(x)` (FIPS 180-4 §4.1.2, eq. 4.6).
#[must_use]
pub fn ssig0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

/// `σ₁(x)` (FIPS 180-4 §4.1.2, eq. 4.7).
#[must_use]
pub fn ssig1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

/// Message schedule W₀ … W₆₃ of one 512-bit block (FIPS 180-4 §6.2.2 step 1).
#[must_use]
pub fn expand_schedule(block: &[u8; 64]) -> [u32; 64] {
    let mut w = [0u32; 64];
    let mut i = 0;
    while i < 16 {
        let j = 4 * i;
        w[i] = u32::from_be_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]);
        i += 1;
    }
    let mut t = 16;
    while t < 64 {
        w[t] = ssig1(w[t - 2])
            .wrapping_add(w[t - 7])
            .wrapping_add(ssig0(w[t - 15]))
            .wrapping_add(w[t - 16]);
        t += 1;
    }
    w
}

/// One compression round on working variables `[a, b, c, d, e, f, g, h]`
/// (FIPS 180-4 §6.2.2 step 3).
#[must_use]
pub fn round(state: [u32; 8], k: u32, w: u32) -> [u32; 8] {
    let a = state[0];
    let b = state[1];
    let c = state[2];
    let d = state[3];
    let e = state[4];
    let f = state[5];
    let g = state[6];
    let h = state[7];
    let t1 = h
        .wrapping_add(bsig1(e))
        .wrapping_add(ch(e, f, g))
        .wrapping_add(k)
        .wrapping_add(w);
    let t2 = bsig0(a).wrapping_add(maj(a, b, c));
    [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g]
}

/// SHA-256 compression function: absorbs one 64-byte block into `state`
/// (FIPS 180-4 §6.2.2 steps 1–4).
#[must_use]
pub fn compress(state: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    let w = expand_schedule(block);
    let mut s = state;
    let mut i = 0;
    while i < 64 {
        s = round(s, K[i], w[i]);
        i += 1;
    }
    let mut out = [0u32; 8];
    let mut j = 0;
    while j < 8 {
        out[j] = state[j].wrapping_add(s[j]);
        j += 1;
    }
    out
}

/// Serializes a state as eight big-endian words (the SHA-256 digest encoding).
#[must_use]
pub fn state_to_bytes(state: [u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 8 {
        let b = state[i].to_be_bytes();
        let j = 4 * i;
        out[j] = b[0];
        out[j + 1] = b[1];
        out[j + 2] = b[2];
        out[j + 3] = b[3];
        i += 1;
    }
    out
}

/// Parses eight big-endian words; the inverse of [`state_to_bytes`].
#[must_use]
pub fn bytes_to_state(bytes: &[u8; 32]) -> [u32; 8] {
    let mut out = [0u32; 8];
    let mut i = 0;
    while i < 8 {
        let j = 4 * i;
        out[i] = u32::from_be_bytes([bytes[j], bytes[j + 1], bytes[j + 2], bytes[j + 3]]);
        i += 1;
    }
    out
}

/// Compresses the block `left || right` (`zz_update_2x32` in `rust-simplicity`).
#[must_use]
pub fn compress_2x32(iv: [u32; 8], left: &[u8; 32], right: &[u8; 32]) -> [u32; 8] {
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < 32 {
        block[i] = left[i];
        block[32 + i] = right[i];
        i += 1;
    }
    compress(iv, &block)
}

/// Compresses the block `[0; 32] || right` (`update_0_then_32` in `rust-simplicity`).
#[must_use]
pub fn compress_half(iv: [u32; 8], right: &[u8; 32]) -> [u32; 8] {
    compress_2x32(iv, &[0u8; 32], right)
}

/// Compresses the block `[0; 24] || weight (big-endian) || right`
/// (`update_weight_then_32` in `rust-simplicity`).
#[must_use]
pub fn compress_weight_then_32(iv: [u32; 8], weight: u64, right: &[u8; 32]) -> [u32; 8] {
    let wb = weight.to_be_bytes();
    let mut left = [0u8; 32];
    let mut i = 0;
    while i < 8 {
        left[24 + i] = wb[i];
        i += 1;
    }
    compress_2x32(iv, &left, right)
}

/// FIPS 180-4 SHA-256 of an arbitrary byte string (with §5.1.1 padding).
///
/// ```
/// use simplicity_core::sha256::hash_bytes;
/// assert_eq!(hash_bytes(b"abc")[..4], [0xba, 0x78, 0x16, 0xbf]);
/// ```
#[must_use]
pub fn hash_bytes(msg: &[u8]) -> [u8; 32] {
    let len = msg.len();
    let mut state = IV;
    let mut off = 0;
    let mut block = [0u8; 64];
    while off < len {
        block[off % 64] = msg[off];
        off += 1;
        if off % 64 == 0 {
            state = compress(state, &block);
            block = [0u8; 64];
        }
    }
    state_to_bytes(finalize(state, block, len as u64))
}

/// Finish a stream with a zero-filled suffix after the pending bytes.
/// Only the original message length contributes to the encoded bit count.
pub(crate) fn finalize(mut state: [u32; 8], mut block: [u8; 64], len: u64) -> [u32; 8] {
    let rem = (len % 64) as usize;
    block[rem] = 0x80;
    if rem >= 56 {
        state = compress(state, &block);
        block = [0u8; 64];
    }
    let lb = len.wrapping_mul(8).to_be_bytes();
    let mut j = 0;
    while j < 8 {
        block[56 + j] = lb[j];
        j += 1;
    }
    compress(state, &block)
}

/// BIP-340 tagged-hash midstate: `SHA-256` state after absorbing
/// `SHA-256(tag) || SHA-256(tag)` (`bip340_iv` in `rust-simplicity`).
#[must_use]
pub fn bip340_tag(tag: &[u8]) -> [u32; 8] {
    let h = hash_bytes(tag);
    compress_2x32(IV, &h, &h)
}

/// In-place SHA-256 compression with a 16-word sliding message-schedule window:
/// `*state = compress(*state, block)`, without the 64-word schedule.
///
/// Round `t` reads `Wₜ` from `w[t % 16]` and overwrites it with `Wₜ₊₁₆`, exactly
/// as `Simplicity.SHA256.compressLoop` in `Spec/SHA256.lean` slides its window
/// (including the 16 unused words of the last 16 rounds). Track B proves the
/// linked machine code of `r4s_sha256_compress` (`crates/bin-abi`) against
/// `Spec`'s `compress`; it is left out of extraction (`cargo hax` builds with
/// `--cfg hax`), so Track A's model and proofs are unchanged. `#[inline]` lets
/// `r4s_sha256_compress` carry the whole body instead of a tail call.
#[cfg(not(hax))]
#[inline]
pub fn compress_into(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 16];
    let mut i = 0;
    while i < 16 {
        let j = 4 * i;
        w[i] = u32::from_be_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]);
        i += 1;
    }
    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];
    let mut t = 0;
    while t < 64 {
        let w0 = w[t & 15];
        let t1 = h
            .wrapping_add(bsig1(e))
            .wrapping_add(ch(e, f, g))
            .wrapping_add(K[t])
            .wrapping_add(w0);
        let t2 = bsig0(a).wrapping_add(maj(a, b, c));
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        w[t & 15] = ssig1(w[(t + 14) & 15])
            .wrapping_add(w[(t + 9) & 15])
            .wrapping_add(ssig0(w[(t + 1) & 15]))
            .wrapping_add(w0);
        t += 1;
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

/// A SHA-256 compression function, `*state = compress(*state, block)`, for the
/// in-place helpers [`compress_2x32_into`] and [`compress_half_into`] (and the
/// `*_into` constructors of [`crate::merkle`]). [`Native`] runs
/// [`compress_into`]; Track B's `crates/bin-abi` passes its linked
/// `r4s_sha256_compress`, so each helper calls that symbol.
#[cfg(not(hax))]
pub trait Compress {
    /// `*state = compress(*state, block)`.
    fn compress(state: &mut [u32; 8], block: &[u8; 64]);
}

/// [`compress_into`] as a [`Compress`].
#[cfg(not(hax))]
pub struct Native;

#[cfg(not(hax))]
impl Compress for Native {
    #[inline]
    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        compress_into(state, block);
    }
}

/// In-place [`compress_2x32`]: `*out = state_to_bytes(compress_2x32(*iv, left, right))`,
/// compressing with `C`.
///
/// Track B proves the machine code of its `bin-abi` instance against
/// `Simplicity.SHA256.compress2x32`. The block is copied a big-endian word at a
/// time and the state element by element so that, on the strict-alignment
/// target, no copy becomes a `memcpy` call. Left out of extraction.
#[cfg(not(hax))]
#[inline(never)]
pub fn compress_2x32_into<C: Compress>(
    iv: &[u32; 8],
    left: &[u8; 32],
    right: &[u8; 32],
    out: &mut [u8; 32],
) {
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < 8 {
        let j = 4 * i;
        let l = u32::from_be_bytes([left[j], left[j + 1], left[j + 2], left[j + 3]]);
        let r = u32::from_be_bytes([right[j], right[j + 1], right[j + 2], right[j + 3]]);
        let lb = l.to_be_bytes();
        let rb = r.to_be_bytes();
        block[j] = lb[0];
        block[j + 1] = lb[1];
        block[j + 2] = lb[2];
        block[j + 3] = lb[3];
        block[32 + j] = rb[0];
        block[32 + j + 1] = rb[1];
        block[32 + j + 2] = rb[2];
        block[32 + j + 3] = rb[3];
        i += 1;
    }
    let mut state = [iv[0], iv[1], iv[2], iv[3], iv[4], iv[5], iv[6], iv[7]];
    C::compress(&mut state, &block);
    let mut j = 0;
    while j < 8 {
        let b = state[j].to_be_bytes();
        out[4 * j] = b[0];
        out[4 * j + 1] = b[1];
        out[4 * j + 2] = b[2];
        out[4 * j + 3] = b[3];
        j += 1;
    }
}

/// In-place [`compress_half`]: `*out = state_to_bytes(compress_half(*iv, right))`,
/// compressing with `C`; as [`compress_2x32_into`] with a zero left half.
#[cfg(not(hax))]
#[inline(never)]
pub fn compress_half_into<C: Compress>(iv: &[u32; 8], right: &[u8; 32], out: &mut [u8; 32]) {
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < 8 {
        let j = 4 * i;
        let r = u32::from_be_bytes([right[j], right[j + 1], right[j + 2], right[j + 3]]);
        let rb = r.to_be_bytes();
        block[32 + j] = rb[0];
        block[32 + j + 1] = rb[1];
        block[32 + j + 2] = rb[2];
        block[32 + j + 3] = rb[3];
        i += 1;
    }
    let mut state = [iv[0], iv[1], iv[2], iv[3], iv[4], iv[5], iv[6], iv[7]];
    C::compress(&mut state, &block);
    let mut j = 0;
    while j < 8 {
        let b = state[j].to_be_bytes();
        out[4 * j] = b[0];
        out[4 * j + 1] = b[1];
        out[4 * j + 2] = b[2];
        out[4 * j + 3] = b[3];
        j += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex32(s: &str) -> [u8; 32] {
        assert_eq!(s.len(), 64);
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
        }
        out
    }

    fn tag(t: &[u8]) -> [u8; 32] {
        state_to_bytes(bip340_tag(t))
    }

    /// FIPS 180-4 example messages and their digests.
    const NIST: [(&[u8], &str); 5] = [
        (
            b"",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
        (
            b"abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
        (
            b"0123456701234567012345670123456701234567012345670123456701234567",
            "8182cadb21af0e37c06414ece08e19c65bdb22c396d48ba7341012eea9ffdfdd",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        ),
    ];

    /// Prefix lengths of one million `'a'` that straddle the one-vs-two
    /// padding-block boundary, and their digests.
    const BOUNDARIES: [(usize, &str); 5] = [
        (
            55,
            "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
        ),
        (
            56,
            "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
        ),
        (
            63,
            "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34",
        ),
        (
            64,
            "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
        ),
        (
            65,
            "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0",
        ),
    ];

    /// FIPS 180-2 Appendix B.3: SHA-256 of one million `'a'`.
    const MILLION_A: &str = "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0";

    /// BIP-340 tags of Simplicity's Merkle roots and their tagged-hash midstates.
    const TAGS: [(&[u8], &str); 6] = [
        (
            b"Simplicity\x1fType\x1funit",
            "50b38cd76475ff8929288bfcd0d9df0e4a241c0a5708572ad264192a4fe67bee",
        ),
        (
            b"Simplicity\x1fType\x1fsum",
            "920cfd83cf96bb327317360f6d3ad7601eef0a16dd53146c2e5de35f51ef8da4",
        ),
        (
            b"Simplicity\x1fType\x1fprod",
            "ae992a3ee0713bf6195d3bac1af505a729c14d479558f0d6299630f7fa972ef8",
        ),
        (
            b"Simplicity\x1fCommitment\x1funit",
            "c40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7",
        ),
        (
            b"Simplicity\x1fCommitment\x1fiden",
            "541a1a69bd4bcbda7f34310e3078f726443122fbcc1cb5360c7864ec0d323ac0",
        ),
        (
            b"Simplicity\x1fIdentity",
            "0c5bc1cec8f141850e333e28ea01c05ac642eb30b49e692c56b122bb6949c5cd",
        ),
    ];

    #[test]
    fn nist_vectors() {
        for (msg, want) in NIST {
            assert_eq!(hash_bytes(msg), hex32(want), "len {}", msg.len());
        }
    }

    #[test]
    fn padding_boundaries() {
        // One million 'a' exercises many full blocks.
        let msg = vec![b'a'; 1_000_000];
        assert_eq!(hash_bytes(&msg), hex32(MILLION_A));
        for (n, want) in BOUNDARIES {
            assert_eq!(hash_bytes(&msg[..n]), hex32(want), "len {n}");
        }
    }

    #[test]
    fn state_bytes_roundtrip() {
        let bytes = state_to_bytes(IV);
        assert_eq!(bytes_to_state(&bytes), IV);
        assert_eq!(&bytes[..4], &[0x6a, 0x09, 0xe6, 0x67]);
    }

    #[test]
    fn simplicity_tag_ivs() {
        for (t, want) in TAGS {
            assert_eq!(tag(t), hex32(want));
        }
    }

    /// Absorbs one block with both `compress` and `compress_into`, asserting
    /// that they agree bit for bit, and returns the new state.
    fn compress_both(state: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
        let mut inplace = state;
        compress_into(&mut inplace, block);
        assert_eq!(inplace, compress(state, block), "state {state:08x?}");
        inplace
    }

    /// `hash_bytes` with every padded block absorbed by [`compress_both`].
    fn hash_bytes_both(msg: &[u8]) -> [u8; 32] {
        let mut padded = msg.to_vec();
        padded.push(0x80);
        while padded.len() % 64 != 56 {
            padded.push(0);
        }
        padded.extend_from_slice(&(msg.len() as u64).wrapping_mul(8).to_be_bytes());
        let (blocks, rest) = padded.as_chunks::<64>();
        assert!(rest.is_empty());
        let mut state = IV;
        for block in blocks {
            state = compress_both(state, block);
        }
        state_to_bytes(state)
    }

    #[test]
    fn compress_into_matches_compress_on_nist_vectors() {
        for (msg, want) in NIST {
            assert_eq!(hash_bytes_both(msg), hex32(want), "len {}", msg.len());
        }
        let msg = vec![b'a'; 1_000_000];
        assert_eq!(hash_bytes_both(&msg), hex32(MILLION_A));
        for (n, want) in BOUNDARIES {
            assert_eq!(hash_bytes_both(&msg[..n]), hex32(want), "len {n}");
        }
    }

    #[test]
    fn compress_into_matches_compress_on_bip340_tags() {
        for (t, want) in TAGS {
            let h = hash_bytes_both(t);
            let mut block = [0u8; 64];
            block[..32].copy_from_slice(&h);
            block[32..].copy_from_slice(&h);
            let midstate = compress_both(IV, &block);
            assert_eq!(midstate, bip340_tag(t));
            assert_eq!(state_to_bytes(midstate), hex32(want));
        }
    }

    #[test]
    fn compress_into_matches_compress_on_chained_blocks() {
        // xorshift32 stream: 4096 chained blocks with pseudo-random contents.
        let mut x: u32 = 0x9e37_79b9;
        let mut state = IV;
        for _ in 0..4096 {
            let mut block = [0u8; 64];
            for byte in &mut block {
                x ^= x << 13;
                x ^= x >> 17;
                x ^= x << 5;
                *byte = x.to_le_bytes()[0];
            }
            state = compress_both(state, &block);
        }
    }

    /// `Cmr::BITS[0]`: `injl(unit)` = `INJL_IV.update_0_then_32(unit)`.
    fn cmr_bit0() -> [u8; 32] {
        let unit = tag(b"Simplicity\x1fCommitment\x1funit");
        state_to_bytes(compress_half(
            bip340_tag(b"Simplicity\x1fCommitment\x1finjl"),
            &unit,
        ))
    }

    #[test]
    fn injl_unit_cmr() {
        assert_eq!(
            cmr_bit0(),
            hex32("8881aff5160cc0c9f8ecead8b401fa97eef5fc60752e98d247561a4da6ce965e")
        );
    }

    /// Replays `Cmr::const_word(&Word::u1(0))` from `rust-simplicity`.
    #[test]
    fn const_word_u1_zero_cmr() {
        let tmr_unit = tag(b"Simplicity\x1fType\x1funit");
        // `Tmr::TWO_TWO_N[0]` = `sum(unit, unit)`.
        let tmr_bit = state_to_bytes(compress_2x32(
            bip340_tag(b"Simplicity\x1fType\x1fsum"),
            &tmr_unit,
            &tmr_unit,
        ));
        assert_eq!(&tmr_bit[..4], &[0x88, 0x5a, 0x22, 0xde]);

        let pass1 = compress_half(bip340_tag(b"Simplicity\x1fIdentity"), &cmr_bit0());
        let pass2 = state_to_bytes(compress_2x32(pass1, &tmr_unit, &tmr_bit));
        let cmr = state_to_bytes(compress_weight_then_32(
            bip340_tag(b"Simplicity\x1fJet"),
            1,
            &pass2,
        ));
        assert_eq!(
            cmr,
            hex32("a51cfd799d0bc368f48208032fc3881953f35aa7fd2b985cb237cbad143e30d2")
        );
    }

    #[test]
    fn into_helpers_match_pure() {
        let (left, right) = (tag(b"left"), tag(b"right"));
        let mut out = [0u8; 32];
        compress_2x32_into::<Native>(&IV, &left, &right, &mut out);
        assert_eq!(out, state_to_bytes(compress_2x32(IV, &left, &right)));
        compress_half_into::<Native>(&IV, &right, &mut out);
        assert_eq!(out, state_to_bytes(compress_half(IV, &right)));
    }
}
