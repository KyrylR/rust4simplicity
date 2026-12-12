//! Simplicity Merkle roots: TMR (types), CMR (commitment), IMR/IHR (identity),
//! and AMR (annotated), matching the `merkle` module of `rust-simplicity` byte
//! for byte.
//!
//! Each `*_IV` is the BIP-340 tagged midstate ([`crate::sha256::bip340_tag`])
//! of the tag in its doc comment, precomputed as a SHA-256 state. Each root is
//! [`state_to_bytes`] of a chain of [`compress_2x32`], [`compress_half`], or
//! [`compress_weight_then_32`] calls, in the block order of `rust-simplicity`.
//! Arguments named `a`, `b`, `c`, `d` are type TMRs, using the letters of the
//! combinator's typing rule in each doc comment.
//!
//! The IMR of every combinator other than `disconnect` ([`imr_disconnect`]) and
//! `witness` ([`imr_witness`]) is computed by the CMR constructor of the same
//! name over child IMRs. `assertl`/`assertr` use [`cmr_case`] with the pruned
//! branch's CMR for both CMR and IMR. A jet's IMR and AMR equal its CMR
//! ([`cmr_jet`]). `fail` takes its 512-bit entropy as `h1 || h2`.

#![forbid(unsafe_code)]

use crate::sha256::{compress_2x32, compress_half, compress_weight_then_32, state_to_bytes};

/// `Simplicity\x1fType\x1funit`
#[rustfmt::skip]
pub const TMR_UNIT_IV: [u32; 8] = [
    0x50b3_8cd7, 0x6475_ff89, 0x2928_8bfc, 0xd0d9_df0e, 0x4a24_1c0a, 0x5708_572a, 0xd264_192a, 0x4fe6_7bee,
];
/// `Simplicity\x1fType\x1fsum`
#[rustfmt::skip]
pub const TMR_SUM_IV: [u32; 8] = [
    0x920c_fd83, 0xcf96_bb32, 0x7317_360f, 0x6d3a_d760, 0x1eef_0a16, 0xdd53_146c, 0x2e5d_e35f, 0x51ef_8da4,
];
/// `Simplicity\x1fType\x1fprod`
#[rustfmt::skip]
pub const TMR_PROD_IV: [u32; 8] = [
    0xae99_2a3e, 0xe071_3bf6, 0x195d_3bac, 0x1af5_05a7, 0x29c1_4d47, 0x9558_f0d6, 0x2996_30f7, 0xfa97_2ef8,
];

/// `Simplicity\x1fCommitment\x1funit`
#[rustfmt::skip]
pub const CMR_UNIT_IV: [u32; 8] = [
    0xc40a_1026, 0x3f74_36b4, 0x160a_cbef, 0x1c36_fba4, 0xbe4d_95df, 0x181a_968a, 0xfeab_5eac, 0x247a_dff7,
];
/// `Simplicity\x1fCommitment\x1fiden`
#[rustfmt::skip]
pub const CMR_IDEN_IV: [u32; 8] = [
    0x541a_1a69, 0xbd4b_cbda, 0x7f34_310e, 0x3078_f726, 0x4431_22fb, 0xcc1c_b536, 0x0c78_64ec, 0x0d32_3ac0,
];
/// `Simplicity\x1fCommitment\x1finjl`
#[rustfmt::skip]
pub const CMR_INJL_IV: [u32; 8] = [
    0x54e9_1d18, 0xd8f8_1f6d, 0x2986_bb58, 0x479a_54eb, 0x630e_9523, 0xb69e_e853, 0x2980_d055, 0x5819_4f15,
];
/// `Simplicity\x1fCommitment\x1finjr`
#[rustfmt::skip]
pub const CMR_INJR_IV: [u32; 8] = [
    0xd70f_fdce, 0x9777_7b4d, 0xfe31_fd9f, 0xf5d0_17a6, 0x305d_7ec6, 0x0df3_b1bf, 0x6d25_e816, 0x33de_d4bf,
];
/// `Simplicity\x1fCommitment\x1ftake`
#[rustfmt::skip]
pub const CMR_TAKE_IV: [u32; 8] = [
    0x505f_c081, 0xb5ba_2acd, 0x0950_67c3, 0xdfb8_ea12, 0x6fa1_5d55, 0xcb21_1e6a, 0xed34_e8d1, 0xe37a_f0fa,
];
/// `Simplicity\x1fCommitment\x1fdrop`
#[rustfmt::skip]
pub const CMR_DROP_IV: [u32; 8] = [
    0x8a30_8d38, 0xa113_a260, 0xb4c7_145a, 0xbdc5_224d, 0xeb70_1379, 0x590e_0c8c, 0x3886_0bab, 0x1271_a8a8,
];
/// `Simplicity\x1fCommitment\x1fcomp`
#[rustfmt::skip]
pub const CMR_COMP_IV: [u32; 8] = [
    0x57ec_23a2, 0xa477_8e01, 0x58a6_217a, 0xea3e_f742, 0x8ba0_9092, 0x73b9_73fa, 0x1432_a927, 0x843e_927a,
];
/// `Simplicity\x1fCommitment\x1fcase`
#[rustfmt::skip]
pub const CMR_CASE_IV: [u32; 8] = [
    0x295e_2a6d, 0xc8c5_ce59, 0xe4ed_cfe9, 0xb4d8_f764, 0x133a_a551, 0x4bd3_ee8b, 0x4b75_ec8f, 0x4deb_08be,
];
/// `Simplicity\x1fCommitment\x1fpair`
#[rustfmt::skip]
pub const CMR_PAIR_IV: [u32; 8] = [
    0x7d5e_6dac, 0x15b1_428a, 0x0d26_0c94, 0x29db_e889, 0x6593_f31f, 0x7086_27ee, 0x75b2_7eee, 0xfdd0_5005,
];
/// `Simplicity\x1fCommitment\x1fdisconnect`
#[rustfmt::skip]
pub const CMR_DISCONNECT_IV: [u32; 8] = [
    0x3533_8b5b, 0x8174_0c6d, 0x67dc_1ea3, 0xc831_e4c0, 0xafd8_6409, 0xbc04_d0dd, 0x4324_b7d9, 0xd583_f4eb,
];
/// `Simplicity\x1fCommitment\x1fwitness`
#[rustfmt::skip]
pub const CMR_WITNESS_IV: [u32; 8] = [
    0xa0fc_8deb, 0xd679_6917, 0xc86b_77ad, 0xed82_e6c6, 0x1649_889a, 0xe8f2_ed65, 0xb57b_41aa, 0x9d90_e375,
];
/// `Simplicity\x1fCommitment\x1ffail`
#[rustfmt::skip]
pub const CMR_FAIL_IV: [u32; 8] = [
    0x2283_c181, 0x9e69_2f96, 0x85fe_9540, 0x76c5_167c, 0x03bd_e7cc, 0xdaab_005e, 0x5536_122e, 0x18f7_237a,
];
/// `Simplicity\x1fJet`
#[rustfmt::skip]
pub const CMR_JET_IV: [u32; 8] = [
    0x9532_ee28, 0xcdca_69de, 0xc8a0_a218, 0xb79b_e362, 0xf740_ceaf, 0x647f_15b3, 0x8aed_9168, 0x163f_921b,
];

/// `Simplicity\x1fHidden`
#[rustfmt::skip]
pub const HIDDEN_IV: [u32; 8] = [
    0x104d_6d85, 0x2466_c4b4, 0x18ae_e81a, 0x256f_3432, 0x00be_ad20, 0x2c95_ccd6, 0x8c1e_f894, 0x956a_16d9,
];
/// `Simplicity\x1fIdentity`
#[rustfmt::skip]
pub const IDENTITY_IV: [u32; 8] = [
    0x0c5b_c1ce, 0xc8f1_4185, 0x0e33_3e28, 0xea01_c05a, 0xc642_eb30, 0xb49e_692c, 0x56b1_22bb, 0x6949_c5cd,
];
/// `Simplicity\x1fIdentity\x1fdisconnect`
#[rustfmt::skip]
pub const IMR_DISCONNECT_IV: [u32; 8] = [
    0x4eb7_995f, 0xb5dd_e5d0, 0x85f4_7085, 0xcd95_3d16, 0x8454_11ed, 0xc689_e27a, 0xf9c3_dea2, 0xfb12_25d5,
];
/// `Simplicity\x1fIdentity\x1fwitness`
#[rustfmt::skip]
pub const IMR_WITNESS_IV: [u32; 8] = [
    0xcb37_ff70, 0x01c6_2d94, 0x424f_987f, 0x3023_b35e, 0x30d2_1723, 0x9627_6f89, 0xd09f_07aa, 0x67b6_2196,
];

/// `Simplicity\x1fAnnotated\x1funit`
#[rustfmt::skip]
pub const AMR_UNIT_IV: [u32; 8] = [
    0xdbfe_e784, 0x3b59_1e8f, 0x7ce4_85dc, 0xb5d6_6bcc, 0x2398_4810, 0xbd6b_e52a, 0xa76e_af2b, 0x25cb_4423,
];
/// `Simplicity\x1fAnnotated\x1fiden`
#[rustfmt::skip]
pub const AMR_IDEN_IV: [u32; 8] = [
    0x451f_688c, 0x4150_9968, 0x3a8d_36a7, 0x09ba_4249, 0xe6de_f71b, 0x3529_b4c1, 0xf2e4_d563, 0x8554_91af,
];
/// `Simplicity\x1fAnnotated\x1finjl`
#[rustfmt::skip]
pub const AMR_INJL_IV: [u32; 8] = [
    0xbacb_6356, 0x6980_dcac, 0x4559_1f5a, 0xef0d_91d4, 0x9ea4_c1e0, 0x072b_1ce3, 0xdd20_7521, 0xc9ea_d808,
];
/// `Simplicity\x1fAnnotated\x1finjr`
#[rustfmt::skip]
pub const AMR_INJR_IV: [u32; 8] = [
    0x7b11_6ebc, 0x3f90_9eef, 0x1387_9871, 0x9984_4b91, 0xbcc7_402c, 0x2430_c485, 0x2975_d48f, 0x490c_547a,
];
/// `Simplicity\x1fAnnotated\x1ftake`
#[rustfmt::skip]
pub const AMR_TAKE_IV: [u32; 8] = [
    0x4175_a134, 0xe6b4_d15b, 0xb48a_c582, 0xd9bc_83a2, 0x9484_c7ec, 0x2700_4dff, 0x94aa_e4cb, 0x5d87_6fb6,
];
/// `Simplicity\x1fAnnotated\x1fdrop`
#[rustfmt::skip]
pub const AMR_DROP_IV: [u32; 8] = [
    0x3b32_93ab, 0xbcc9_b9db, 0xe1bd_70a3, 0x315f_38ff, 0x2605_fb30, 0xe31f_3cee, 0x7b25_1a88, 0x31c1_5689,
];
/// `Simplicity\x1fAnnotated\x1fcomp`
#[rustfmt::skip]
pub const AMR_COMP_IV: [u32; 8] = [
    0x737f_d053, 0x08d6_0500, 0x3bde_8eb2, 0x0a3b_9397, 0xc1da_aae5, 0x43d8_a4e4, 0xfeef_4838, 0x7685_9384,
];
/// `Simplicity\x1fAnnotated\x1fcase`
#[rustfmt::skip]
pub const AMR_CASE_IV: [u32; 8] = [
    0x5958_14f9, 0xe0c8_89b4, 0x847a_ba1d, 0x51e1_4e04, 0x8f95_344b, 0x2a43_2091, 0xf81b_d3b8, 0x36ec_3504,
];
/// `Simplicity\x1fAnnotated\x1fassertl`
#[rustfmt::skip]
pub const AMR_ASSERTL_IV: [u32; 8] = [
    0xd5dd_d741, 0xd727_e220, 0x3556_b0f8, 0xba4f_7fd0, 0xb48f_8dbf, 0x7a85_8487, 0x9bab_a8d6, 0xecaa_43ef,
];
/// `Simplicity\x1fAnnotated\x1fassertr`
#[rustfmt::skip]
pub const AMR_ASSERTR_IV: [u32; 8] = [
    0xc5fe_cd9c, 0xadc1_6a7a, 0x08cf_215a, 0xe758_40f6, 0xd205_e7aa, 0x27f6_fff2, 0x6bfa_1e6b, 0x3a0f_76fa,
];
/// `Simplicity\x1fAnnotated\x1fpair`
#[rustfmt::skip]
pub const AMR_PAIR_IV: [u32; 8] = [
    0x7996_b3bf, 0xa603_3673, 0x2515_a124, 0x3f6b_3c23, 0x6bff_0eb0, 0x662f_8add, 0x54af_0c98, 0xd1fd_dda7,
];
/// `Simplicity\x1fAnnotated\x1fdisconnect`
#[rustfmt::skip]
pub const AMR_DISCONNECT_IV: [u32; 8] = [
    0x27eb_bcaa, 0x5a53_7c25, 0xd8bb_4340, 0x37bb_2fff, 0x6b88_1535, 0x435e_6d60, 0xa5f8_5cd0, 0xf05a_6147,
];
/// `Simplicity\x1fAnnotated\x1fwitness`
#[rustfmt::skip]
pub const AMR_WITNESS_IV: [u32; 8] = [
    0x6bc6_20cb, 0x52f9_0c63, 0x0ef8_c80d, 0x5f69_0db4, 0xe993_0ad0, 0xfa70_7136, 0x5b5c_93e0, 0x391b_d796,
];
/// `Simplicity\x1fAnnotated\x1ffail`
#[rustfmt::skip]
pub const AMR_FAIL_IV: [u32; 8] = [
    0x369c_dd29, 0x3fd5_8a85, 0xa590_380f, 0x1220_7e18, 0x1002_0d39, 0x1c46_d1ab, 0xbeb2_122e, 0xa2fd_55ec,
];

/// TMR of the unit type `1`.
#[must_use]
pub fn tmr_unit() -> [u8; 32] {
    state_to_bytes(TMR_UNIT_IV)
}

/// TMR of the sum type `A + B`.
#[must_use]
pub fn tmr_sum(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(TMR_SUM_IV, a, b))
}

/// TMR of the product type `A × B`.
#[must_use]
pub fn tmr_prod(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(TMR_PROD_IV, a, b))
}

/// CMR (and IMR) of `unit`.
#[must_use]
pub fn cmr_unit() -> [u8; 32] {
    state_to_bytes(CMR_UNIT_IV)
}

/// CMR (and IMR) of `iden`.
#[must_use]
pub fn cmr_iden() -> [u8; 32] {
    state_to_bytes(CMR_IDEN_IV)
}

/// CMR (and IMR) of `injl t`.
#[must_use]
pub fn cmr_injl(child: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_half(CMR_INJL_IV, child))
}

/// CMR (and IMR) of `injr t`.
#[must_use]
pub fn cmr_injr(child: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_half(CMR_INJR_IV, child))
}

/// CMR (and IMR) of `take t`.
#[must_use]
pub fn cmr_take(child: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_half(CMR_TAKE_IV, child))
}

/// CMR (and IMR) of `drop t`.
#[must_use]
pub fn cmr_drop(child: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_half(CMR_DROP_IV, child))
}

/// CMR (and IMR) of `comp s t`.
#[must_use]
pub fn cmr_comp(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(CMR_COMP_IV, left, right))
}

/// CMR (and IMR) of `case s t`, `assertl s h`, and `assertr h t`.
#[must_use]
pub fn cmr_case(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(CMR_CASE_IV, left, right))
}

/// CMR (and IMR) of `pair s t`.
#[must_use]
pub fn cmr_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(CMR_PAIR_IV, left, right))
}

/// CMR of `disconnect s t`; commits to `s` only.
#[must_use]
pub fn cmr_disconnect(left: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_half(CMR_DISCONNECT_IV, left))
}

/// CMR of `witness v`; commits to nothing about `v`.
#[must_use]
pub fn cmr_witness() -> [u8; 32] {
    state_to_bytes(CMR_WITNESS_IV)
}

/// CMR (and IMR) of `fail (h1 || h2)`.
#[must_use]
pub fn cmr_fail(h1: &[u8; 32], h2: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(CMR_FAIL_IV, h1, h2))
}

/// CMR (and IMR, AMR) of a jet with cost `weight_milli` whose specification
/// has IHR `ihr`.
#[must_use]
pub fn cmr_jet(weight_milli: u64, ihr: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_weight_then_32(CMR_JET_IV, weight_milli, ihr))
}

/// IMR of `disconnect s t`; commits to both children.
#[must_use]
pub fn imr_disconnect(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(IMR_DISCONNECT_IV, left, right))
}

/// IMR of `witness v : A ⊢ B`, where `value_hash` is the SHA-256 of the
/// compact bit encoding of `v`.
#[must_use]
pub fn imr_witness(value_hash: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(IMR_WITNESS_IV, value_hash, b))
}

/// Identity of a hidden wire record for maximal sharing. Its parent
/// still uses the raw commitment when computing its IMR.
#[must_use]
pub fn hidden_identity_hash(hidden_cmr: [u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_half(HIDDEN_IV, &hidden_cmr))
}

/// IHR of a node `A ⊢ B` with IMR `imr`.
#[must_use]
pub fn ihr_finalize(imr: &[u8; 32], a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(compress_half(IDENTITY_IV, imr), a, b))
}

/// AMR of `iden : A ⊢ A`.
#[must_use]
pub fn amr_iden(a: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_half(AMR_IDEN_IV, a))
}

/// AMR of `unit : A ⊢ 1`.
#[must_use]
pub fn amr_unit(a: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_half(AMR_UNIT_IV, a))
}

/// AMR of `injl t : A ⊢ B + C`.
#[must_use]
pub fn amr_injl(a: &[u8; 32], b: &[u8; 32], c: &[u8; 32], child: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(compress_2x32(AMR_INJL_IV, a, b), c, child))
}

/// AMR of `injr t : A ⊢ B + C`.
#[must_use]
pub fn amr_injr(a: &[u8; 32], b: &[u8; 32], c: &[u8; 32], child: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(compress_2x32(AMR_INJR_IV, a, b), c, child))
}

/// AMR of `take t : A × B ⊢ C`.
#[must_use]
pub fn amr_take(a: &[u8; 32], b: &[u8; 32], c: &[u8; 32], child: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(compress_2x32(AMR_TAKE_IV, a, b), c, child))
}

/// AMR of `drop t : A × B ⊢ C`.
#[must_use]
pub fn amr_drop(a: &[u8; 32], b: &[u8; 32], c: &[u8; 32], child: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(compress_2x32(AMR_DROP_IV, a, b), c, child))
}

/// AMR of `comp s t : A ⊢ C`, where `s : A ⊢ B`.
#[must_use]
pub fn amr_comp(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let s = compress_2x32(compress_half(AMR_COMP_IV, a), b, c);
    state_to_bytes(compress_2x32(s, left, right))
}

/// AMR of `case s t : (A + B) × C ⊢ D`.
#[must_use]
pub fn amr_case(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    d: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let s = compress_2x32(compress_2x32(AMR_CASE_IV, a, b), c, d);
    state_to_bytes(compress_2x32(s, left, right))
}

/// AMR of `assertl s h : (A + B) × C ⊢ D`, where `right` is the CMR `h`.
#[must_use]
pub fn amr_assertl(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    d: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let s = compress_2x32(compress_2x32(AMR_ASSERTL_IV, a, b), c, d);
    state_to_bytes(compress_2x32(s, left, right))
}

/// AMR of `assertr h t : (A + B) × C ⊢ D`, where `left` is the CMR `h`.
#[must_use]
pub fn amr_assertr(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    d: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let s = compress_2x32(compress_2x32(AMR_ASSERTR_IV, a, b), c, d);
    state_to_bytes(compress_2x32(s, left, right))
}

/// AMR of `pair s t : A ⊢ B × C`.
#[must_use]
pub fn amr_pair(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let s = compress_2x32(compress_half(AMR_PAIR_IV, a), b, c);
    state_to_bytes(compress_2x32(s, left, right))
}

/// AMR of `disconnect s t : A ⊢ B × D`, where `s : 2²⁵⁶ × A ⊢ B × C` and
/// `t : C ⊢ D`.
#[must_use]
pub fn amr_disconnect(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    d: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let s = compress_2x32(compress_2x32(AMR_DISCONNECT_IV, a, b), c, d);
    state_to_bytes(compress_2x32(s, left, right))
}

/// AMR of `witness v : A ⊢ B`; `value_hash` is as for [`imr_witness`].
#[must_use]
pub fn amr_witness(a: &[u8; 32], b: &[u8; 32], value_hash: &[u8; 32]) -> [u8; 32] {
    let s = compress_half(AMR_WITNESS_IV, a);
    state_to_bytes(compress_2x32(s, b, value_hash))
}

/// AMR of `fail (h1 || h2)`.
#[must_use]
pub fn amr_fail(h1: &[u8; 32], h2: &[u8; 32]) -> [u8; 32] {
    state_to_bytes(compress_2x32(AMR_FAIL_IV, h1, h2))
}

/// In-place [`tmr_sum`] into `*out`, compressing with `C` (Track B proves its
/// `bin-abi` instance). Every `*_into` constructor below is left out of
/// extraction and placed after the extracted functions. Each passes its IV as
/// a `static`, so it links into `.rodata` proper rather than a mergeable
/// constant section.
#[cfg(not(hax))]
#[inline]
pub fn tmr_sum_into<C: crate::sha256::Compress>(a: &[u8; 32], b: &[u8; 32], out: &mut [u8; 32]) {
    static IV: [u32; 8] = TMR_SUM_IV;
    crate::sha256::compress_2x32_into::<C>(&IV, a, b, out);
}

/// In-place [`tmr_prod`] into `*out`, compressing with `C`.
#[cfg(not(hax))]
#[inline]
pub fn tmr_prod_into<C: crate::sha256::Compress>(a: &[u8; 32], b: &[u8; 32], out: &mut [u8; 32]) {
    static IV: [u32; 8] = TMR_PROD_IV;
    crate::sha256::compress_2x32_into::<C>(&IV, a, b, out);
}

/// In-place [`cmr_comp`] into `*out`, compressing with `C`.
#[cfg(not(hax))]
#[inline]
pub fn cmr_comp_into<C: crate::sha256::Compress>(
    left: &[u8; 32],
    right: &[u8; 32],
    out: &mut [u8; 32],
) {
    static IV: [u32; 8] = CMR_COMP_IV;
    crate::sha256::compress_2x32_into::<C>(&IV, left, right, out);
}

/// In-place [`cmr_injl`] into `*out`, compressing with `C`.
#[cfg(not(hax))]
#[inline]
pub fn cmr_injl_into<C: crate::sha256::Compress>(child: &[u8; 32], out: &mut [u8; 32]) {
    static IV: [u32; 8] = CMR_INJL_IV;
    crate::sha256::compress_half_into::<C>(&IV, child, out);
}

/// In-place [`ihr_finalize`] into `*out`, compressing with `C`.
#[cfg(not(hax))]
#[inline]
pub fn ihr_finalize_into<C: crate::sha256::Compress>(
    imr: &[u8; 32],
    a: &[u8; 32],
    b: &[u8; 32],
    out: &mut [u8; 32],
) {
    static IV: [u32; 8] = IDENTITY_IV;
    let mut h = [0u8; 32];
    crate::sha256::compress_half_into::<C>(&IV, imr, &mut h);
    crate::sha256::compress_2x32_into::<C>(&crate::sha256::bytes_to_state(&h), a, b, out);
}

/// In-place [`amr_comp`] into `*out`, compressing with `C`.
#[cfg(not(hax))]
#[inline]
pub fn amr_comp_into<C: crate::sha256::Compress>(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
    out: &mut [u8; 32],
) {
    static IV: [u32; 8] = AMR_COMP_IV;
    let mut h = [0u8; 32];
    crate::sha256::compress_half_into::<C>(&IV, a, &mut h);
    let mut h2 = [0u8; 32];
    crate::sha256::compress_2x32_into::<C>(&crate::sha256::bytes_to_state(&h), b, c, &mut h2);
    crate::sha256::compress_2x32_into::<C>(&crate::sha256::bytes_to_state(&h2), left, right, out);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha256::{Native, bip340_tag, hash_bytes};
    use crate::test_arena::hex32;

    fn two_two_n(n: usize) -> [u8; 32] {
        (0..n).fold(tmr_sum(&tmr_unit(), &tmr_unit()), |t, _| tmr_prod(&t, &t))
    }

    fn verify_jet() -> [u8; 32] {
        let fail0 = cmr_fail(&[0; 32], &[0; 32]);
        let spec = cmr_comp(
            &cmr_pair(&cmr_iden(), &cmr_unit()),
            &cmr_case(&fail0, &cmr_take(&cmr_iden())),
        );
        cmr_jet(44, &ihr_finalize(&spec, &two_two_n(0), &tmr_unit()))
    }

    #[test]
    fn ivs_and_leaf_vectors() {
        for (iv, suffix) in [
            (TMR_UNIT_IV, "Type\x1funit"),
            (TMR_SUM_IV, "Type\x1fsum"),
            (TMR_PROD_IV, "Type\x1fprod"),
            (CMR_UNIT_IV, "Commitment\x1funit"),
            (CMR_IDEN_IV, "Commitment\x1fiden"),
            (CMR_INJL_IV, "Commitment\x1finjl"),
            (CMR_INJR_IV, "Commitment\x1finjr"),
            (CMR_TAKE_IV, "Commitment\x1ftake"),
            (CMR_DROP_IV, "Commitment\x1fdrop"),
            (CMR_COMP_IV, "Commitment\x1fcomp"),
            (CMR_CASE_IV, "Commitment\x1fcase"),
            (CMR_PAIR_IV, "Commitment\x1fpair"),
            (CMR_DISCONNECT_IV, "Commitment\x1fdisconnect"),
            (CMR_WITNESS_IV, "Commitment\x1fwitness"),
            (CMR_FAIL_IV, "Commitment\x1ffail"),
            (CMR_JET_IV, "Jet"),
            (HIDDEN_IV, "Hidden"),
            (IDENTITY_IV, "Identity"),
            (IMR_DISCONNECT_IV, "Identity\x1fdisconnect"),
            (IMR_WITNESS_IV, "Identity\x1fwitness"),
            (AMR_UNIT_IV, "Annotated\x1funit"),
            (AMR_IDEN_IV, "Annotated\x1fiden"),
            (AMR_INJL_IV, "Annotated\x1finjl"),
            (AMR_INJR_IV, "Annotated\x1finjr"),
            (AMR_TAKE_IV, "Annotated\x1ftake"),
            (AMR_DROP_IV, "Annotated\x1fdrop"),
            (AMR_COMP_IV, "Annotated\x1fcomp"),
            (AMR_CASE_IV, "Annotated\x1fcase"),
            (AMR_ASSERTL_IV, "Annotated\x1fassertl"),
            (AMR_ASSERTR_IV, "Annotated\x1fassertr"),
            (AMR_PAIR_IV, "Annotated\x1fpair"),
            (AMR_DISCONNECT_IV, "Annotated\x1fdisconnect"),
            (AMR_WITNESS_IV, "Annotated\x1fwitness"),
            (AMR_FAIL_IV, "Annotated\x1ffail"),
        ] {
            let tag = format!("Simplicity\x1f{suffix}");
            assert_eq!(iv, bip340_tag(tag.as_bytes()), "{tag}");
        }

        let hid_in = hex32("804999701a927b1d6155e980196d3301b1b47d75953a220ac05fdd465e3ae881");
        let hid = hidden_identity_hash(hid_in);
        let one = tmr_unit();
        for (n, want) in [
            "885a22de3edb3f40db0609c24023303fec6787be4d4921e45ee9d983acb5d89d",
            "5522ba1c92894df25723cfeb5af259f4c55a5cfc8200d59bad0964997f9b2b04",
            "fa28ba9f0f07b4fae4dd8623614112ff3bafabe29c415d2e0c1ed3c4135128e0",
            "d343e4d5faa4cea44bb711ef4b1b96b7e0fb26cfa85a960439ba8458c0b6c5c3",
            "628c361f09cb2e5baad9c6b726a9fa95d1da67797ee24ccf01410c9793399500",
            "b1a9f9687833dc44bc8f17d3cbc255b7aa499a78fec85cc98a0c335c86ed26e9",
            "fd75bcd8cb55a5e424e09288ac8eb42942534ec1099b72bece0ea2c5479bf3e7",
            "e394d2a0516d738d6e0459b91bb0dd471d0daa779671a5313b62140ec70a226e",
            "e4c4728d876749bebe4d6297dfadd42ce26844500d96c5e9146157508eb9098f",
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(two_two_n(n), hex32(want), "TWO^(2^{n})");
        }
        let buf = (1..=5).fold(tmr_sum(&one, &two_two_n(3)), |b, n| {
            tmr_prod(&tmr_sum(&one, &two_two_n(n + 3)), &b)
        });
        let prod = tmr_prod(&buf, &tmr_prod(&two_two_n(6), &two_two_n(8)));
        let (unit, bit0) = (cmr_unit(), cmr_injl(&cmr_unit()));
        let (bit1, jet1) = (
            cmr_injr(&unit),
            cmr_jet(1, &ihr_finalize(&bit0, &one, &two_two_n(0))),
        );
        let ver = verify_jet();
        for (got, want) in [
            (
                hid,
                "2899ee5384527352f6fc7023238f710e4c470d90f4deaa771b9e224291ab88aa",
            ),
            (
                one,
                "50b38cd76475ff8929288bfcd0d9df0e4a241c0a5708572ad264192a4fe67bee",
            ),
            (
                buf,
                "906522e16df36f83a450328af84e2f3e52f6d649a788e3b21ccae3cd9a246677",
            ),
            (
                prod,
                "8d5ce5f6ebfc7061e79116bdf66fb4e4c6ca32a01cda48f6edc10aeefd310e8c",
            ),
            (
                unit,
                "c40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7",
            ),
            (
                bit0,
                "8881aff5160cc0c9f8ecead8b401fa97eef5fc60752e98d247561a4da6ce965e",
            ),
            (
                bit1,
                "a0438b723648727b3f2d185fcd9569e022a4478eb25fdfa538eac59d817c311c",
            ),
            (
                jet1,
                "a51cfd799d0bc368f48208032fc3881953f35aa7fd2b985cb237cbad143e30d2",
            ),
            (
                ver,
                "cdca2a05e52cefa59dc7a5b0dae22098fb896e3913bfdd446b594e1f9250783e",
            ),
        ] {
            assert_eq!(got, hex32(want));
        }
    }

    #[test]
    fn program_vectors_and_into() {
        let (one, two, four, unit) = (tmr_unit(), two_two_n(0), two_two_n(1), cmr_unit());
        let one_two = tmr_prod(&one, &two);
        let eq = |got: [[u8; 32]; 3], want: [&str; 3]| assert_eq!(got, want.map(hex32));

        // `shared_grandchild`
        let cp2 = cmr_comp(&cmr_iden(), &cmr_iden());
        let cmr = cmr_comp(&cmr_comp(&cp2, &cp2), &cp2);
        let id_a = amr_iden(&one);
        let cp2_a = amr_comp(&one, &one, &one, &id_a, &id_a);
        let cp4_a = amr_comp(&one, &one, &one, &cp2_a, &cp2_a);
        let amr = amr_comp(&one, &one, &one, &cp4_a, &cp2_a);
        eq(
            [cmr, amr, ihr_finalize(&cmr, &one, &one)],
            [
                "8a54101335ca2cf7e933d74cdb15f99becc4e540799ba5e2d19c00c9d7219e71",
                "74e868bd640c250bc45522085158a9723fc7e277bb16a8d582c4012ebbb1f6f1",
                "39b8f72bd1539de87d26673890603d6548cfc8b68571d996bdf9b1d8b557bd35",
            ],
        );

        // `assertl` and `assertr`
        let h = hex32("deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef");
        let (bit_l, bit_r) = (cmr_injl(&unit), cmr_injr(&unit));
        let cmr_l = cmr_comp(&cmr_pair(&bit_l, &bit_l), &cmr_case(&unit, &h));
        let ba_l = amr_injl(&one, &one, &one, &amr_unit(&one));
        let pl = amr_pair(&one, &two, &two, &ba_l, &ba_l);
        let al = amr_assertl(&one, &one, &two, &one, &amr_unit(&one_two), &h);
        eq(
            [
                cmr_l,
                amr_comp(&one, &four, &one, &pl, &al),
                ihr_finalize(&cmr_l, &one, &one),
            ],
            [
                "abdd773fc7a503908739b4a63198416fdd470948830cb5a6516b98fe0a3bfa85",
                "1362ee53ae75218ed51dc4bd46cdbfa585f934ac6c6c3ff787e27dce91ccd80b",
                "251c6778129e0f12da3f2388ab30184e815e9d9456b5931e54802a6715d9ca42",
            ],
        );
        let cmr_r = cmr_comp(&cmr_pair(&bit_r, &bit_r), &cmr_case(&h, &unit));
        let ba_r = amr_injr(&one, &one, &one, &amr_unit(&one));
        let pr = amr_pair(&one, &two, &two, &ba_r, &ba_r);
        let ar = amr_assertr(&one, &one, &two, &one, &h, &amr_unit(&one_two));
        eq(
            [
                cmr_r,
                amr_comp(&one, &four, &one, &pr, &ar),
                ihr_finalize(&cmr_r, &one, &one),
            ],
            [
                "f6c678dfb180b94567a9d524e05fbc893f6905e0e3db931ff01dc2701e783d4c",
                "212d4fa3dbe2b33db1e11bb6f4cc973be5de0896a3775387a06056483b8feb0f",
                "7a583edcc733b6bba66998110be403ac61fab2d93fc09ba3c84ab2509b538043",
            ],
        );

        // `disconnect`
        let t = tmr_prod(&two_two_n(8), &one);
        let tt = tmr_prod(&t, &t);
        let t_tt = tmr_prod(&t, &tt);
        let pr2 = cmr_pair(&cmr_iden(), &cmr_iden());
        let (cmr, imr) = (
            cmr_comp(&cmr_disconnect(&pr2), &unit),
            cmr_comp(&imr_disconnect(&pr2, &pr2), &unit),
        );
        let pr2_a = amr_pair(&t, &t, &t, &amr_iden(&t), &amr_iden(&t));
        let disc_a = amr_disconnect(&one, &t, &t, &tt, &pr2_a, &pr2_a);
        let amr = amr_comp(&one, &t_tt, &one, &disc_a, &amr_unit(&t_tt));
        eq(
            [cmr, amr, ihr_finalize(&imr, &one, &one)],
            [
                "afe8f5f8bd3f64bfa51d2f29ffa22523604d9654c0d9862dbf2dc67ba097cbb2",
                "15239708cb7b448cedc6a0b6401dce86ed74084056dd95831928860dd0c3ca67",
                "9cdacb48b16e108ccbd6bcbce459a64056df285c2dc6e02dca6d13c4b1530fb0",
            ],
        );

        // `decode_shared_witnesses`
        let eq32 = hex32("f5d6edc8b6164e125bbbef08c9e08a1e6fd492f5bdca6fdc8b5f5a6f05c5ab96");
        let (verify, w32, w64) = (verify_jet(), two_two_n(5), two_two_n(6));
        let vh = hash_bytes(&[0xde, 0xad, 0xbe, 0xef]);
        let (wit, wit_i, wit_a) = (
            cmr_witness(),
            imr_witness(&vh, &w32),
            amr_witness(&one, &w32, &vh),
        );
        let cmr = cmr_comp(&cmr_comp(&cmr_pair(&wit, &wit), &eq32), &verify);
        let imr = cmr_comp(&cmr_comp(&cmr_pair(&wit_i, &wit_i), &eq32), &verify);
        let wp = amr_pair(&one, &w32, &w32, &wit_a, &wit_a);
        let amr = amr_comp(
            &one,
            &two,
            &one,
            &amr_comp(&one, &w64, &two, &wp, &eq32),
            &verify,
        );
        eq(
            [cmr, amr, ihr_finalize(&imr, &one, &one)],
            [
                "ee2d966aeccfba7f1f1e54bc130237a6ae575db9c1132193d513aeb14b18151a",
                "1f98ab7a78af799dc2efd3f4288a5934f288a73502b79db581eaf7342798a415",
                "ce44dd4dfa9589ee67ad70fd1122421baf0b37b2b18d244702c93a9cf032dd17",
            ],
        );

        // `_into` constructors match pure ones.
        let (a, b, c) = (one, unit, cmr_iden());
        let (l, r, mut out) = (tmr_sum(&a, &b), tmr_prod(&b, &c), [0u8; 32]);
        tmr_sum_into::<Native>(&a, &b, &mut out);
        assert_eq!(out, tmr_sum(&a, &b));
        tmr_prod_into::<Native>(&a, &b, &mut out);
        assert_eq!(out, tmr_prod(&a, &b));
        cmr_comp_into::<Native>(&l, &r, &mut out);
        assert_eq!(out, cmr_comp(&l, &r));
        cmr_injl_into::<Native>(&c, &mut out);
        assert_eq!(out, cmr_injl(&c));
        ihr_finalize_into::<Native>(&a, &b, &c, &mut out);
        assert_eq!(out, ihr_finalize(&a, &b, &c));
        amr_comp_into::<Native>(&a, &b, &c, &l, &r, &mut out);
        assert_eq!(out, amr_comp(&a, &b, &c, &l, &r));
    }
}
