//! Elements commitments, transaction preparation and execution.
//! Local IDs share the Core execution order, but each profile has its own
//! prices and roots. Extension IDs follow the four Elements wire chapters.

pub use super::catalog::elements::*;
use super::catalog::{self, Extension, in_group};
use super::ctx8::{Sha256Ctx8, read_ctx8};
use super::tx::{
    self, BaseInputView, Hash, HeaderView, OptHash, TapCache, TapView, ctx8_append_bytes as append,
    finish, read_hash, stream, write_hash,
};
use super::{
    JetError, core, range_fits, read_bit, read_u32,
    word::{read_uint, write_uint},
    write_bit, write_u32,
};
use crate::node::{Node, NodeError, NodeRoots};
use crate::sha256::{self, hash_bytes};
use crate::types::TyEntry;

pub const ELEMENTS_JET_COUNT: usize = 471;

// rust-simplicity 2ed747435aae3702167828fd6d4f109751b44cf2, elements/primitiveJetNode.inc.
// Extension ID, source shape, target shape, input cells, output cells, mWU, CMR.
#[rustfmt::skip]
macro_rules! elements_rows {
    ($emit:ident, $costs:tt $roots:tt) => {
        $emit! { elements ELEMENTS_JET_COUNT ELEMENTS_JET_COSTS ELEMENTS_JET_CMRS 103 $costs $roots {
            JET_SIG_ALL_HASH                           = 368,  10,   8,    0, 256,   133, [0x6a,0xc5,0x3d,0x3f,0x93,0xb8,0xca,0xf3,0xea,0x85,0x34,0xae,0x61,0x2a,0xbd,0x32,0x32,0x5d,0x2b,0x0f,0xec,0x17,0xde,0x36,0xaf,0x0f,0x71,0xaa,0x97,0x8f,0x7c,0xde];
            JET_TX_HASH                                = 369,  10,   8,    0, 256,   143, [0xc3,0x61,0x02,0xae,0xda,0x8b,0xcf,0x62,0xa8,0x5e,0x71,0x4b,0x18,0xe4,0xc5,0x0c,0xd4,0x17,0xff,0xbf,0x86,0xd7,0x37,0x34,0xe0,0x2c,0xbf,0xcb,0x53,0x13,0xfc,0xcf];
            JET_TAP_ENV_HASH                           = 370,  10,   8,    0, 256,   162, [0x72,0x27,0x07,0x71,0x93,0xec,0x17,0x41,0x8e,0xbf,0x78,0x77,0xaf,0xdc,0x70,0x97,0xbd,0x5e,0xed,0x57,0xe8,0x26,0xdf,0x66,0x05,0xc6,0x48,0x69,0x1d,0x00,0x34,0x03];
            JET_OUTPUTS_HASH                           = 371,  10,   8,    0, 256,   135, [0x95,0xb3,0x51,0x1a,0xea,0x00,0xd0,0x43,0xa4,0xe0,0x28,0xb2,0x5a,0x17,0x1c,0x74,0x2e,0xc2,0xff,0x7a,0xd3,0xa7,0xdf,0x2f,0x1f,0x6e,0xda,0xd0,0x8b,0xad,0x2b,0x69];
            JET_INPUTS_HASH                            = 372,  10,   8,    0, 256,   154, [0x52,0x3c,0xd7,0x1c,0x57,0x89,0x88,0x2f,0x83,0x75,0xa5,0xa5,0x45,0x60,0xde,0xf8,0x46,0x3d,0x1c,0x51,0xe5,0x6b,0x7e,0x11,0x26,0x93,0xe7,0x7b,0x84,0x4f,0x47,0x40];
            JET_ISSUANCES_HASH                         = 373,  10,   8,    0, 256,   141, [0x58,0x65,0x9f,0x3f,0x7e,0x01,0x30,0xc4,0xfc,0x91,0x6f,0x49,0xbc,0x32,0xea,0xa0,0x88,0x3a,0xcb,0x90,0x22,0xfc,0xad,0x5e,0x78,0x05,0x83,0x9a,0x99,0xe5,0x0c,0xf9];
            JET_INPUT_UTXOS_HASH                       = 374,  10,   8,    0, 256,   140, [0x9c,0x48,0xab,0x31,0xc0,0x50,0xed,0x06,0x5a,0xed,0x51,0x68,0x66,0xc1,0x6c,0x1b,0x96,0xc1,0x95,0xea,0x8e,0x18,0xb0,0x24,0xbf,0xc0,0xb8,0x17,0x58,0x49,0xf0,0x4e];
            JET_OUTPUT_HASH                            = 375,   5,  75,   32, 257,  2849, [0x7c,0xb1,0x7f,0x8f,0xc7,0xa1,0xae,0x4e,0xfc,0xe3,0x0a,0x14,0x54,0xe5,0x2f,0x85,0x85,0x21,0x3c,0xd0,0xf3,0x67,0xa1,0x27,0xac,0x27,0xbb,0x97,0x66,0xea,0x9e,0xee];
            JET_OUTPUT_AMOUNTS_HASH                    = 376,  10,   8,    0, 256,   140, [0x40,0x23,0x69,0x63,0xe1,0x0e,0xf8,0xad,0x9c,0xb6,0xe0,0xa7,0xc7,0x9a,0xc8,0x66,0x0d,0x2f,0xc1,0xa5,0x7f,0xef,0xf8,0x85,0x15,0xa7,0x85,0x27,0x91,0xb1,0x86,0xcb];
            JET_OUTPUT_SCRIPTS_HASH                    = 377,  10,   8,    0, 256,   142, [0x21,0x33,0x3a,0xc9,0x58,0xa4,0xeb,0xfd,0x5e,0xab,0x79,0x56,0xdb,0x73,0xed,0x03,0x26,0x94,0x26,0xaf,0x8d,0x7d,0x24,0x98,0xde,0x57,0xee,0xf6,0x87,0x04,0xfb,0x0a];
            JET_OUTPUT_NONCES_HASH                     = 378,  10,   8,    0, 256,   151, [0x50,0xf1,0x87,0x66,0xde,0x98,0x28,0xdb,0x0a,0x8c,0x41,0xd7,0xbe,0xb8,0x40,0xf7,0x7b,0xc6,0xe1,0x21,0xff,0x12,0x3d,0x54,0x96,0xf1,0xea,0x0d,0x6a,0x78,0xb8,0x3a];
            JET_OUTPUT_RANGE_PROOFS_HASH               = 379,  10,   8,    0, 256,   136, [0x0d,0x7d,0x8a,0xc9,0x7a,0xf9,0x53,0x9a,0xbb,0xa6,0x4d,0x81,0x04,0xd1,0x7e,0x97,0x08,0x54,0x67,0x7c,0x27,0x46,0x1d,0x25,0xdf,0x21,0xa7,0xf6,0xb6,0x62,0x08,0x1e];
            JET_OUTPUT_SURJECTION_PROOFS_HASH          = 380,  10,   8,    0, 256,   138, [0x36,0x30,0xb5,0x20,0x83,0x02,0x64,0x1b,0xf1,0x9c,0x4b,0xf5,0xca,0x04,0x7a,0xc3,0xeb,0x7a,0xf5,0x4d,0x5d,0x3f,0x5b,0xf8,0xf1,0xd4,0x13,0x12,0x49,0x9d,0x63,0x84];
            JET_INPUT_HASH                             = 381,   5,  75,   32, 257,   965, [0x33,0x09,0xbb,0x46,0xb3,0x15,0x8d,0x23,0x12,0x4f,0x8c,0xed,0xaa,0xa1,0xed,0x3b,0x09,0xa8,0xae,0xfe,0x81,0x21,0x2e,0x11,0x33,0x55,0x23,0xb6,0xb2,0x07,0xc5,0x44];
            JET_INPUT_OUTPOINTS_HASH                   = 382,  10,   8,    0, 256,   142, [0x14,0x0a,0x2b,0xae,0xad,0x08,0x3b,0xaa,0xc8,0x06,0x12,0x8a,0xb6,0x49,0xe5,0x2b,0xbd,0x3c,0x64,0x56,0x70,0x0c,0xbc,0xfc,0x6d,0xbb,0x29,0x59,0x17,0x3a,0x4d,0xf2];
            JET_INPUT_SEQUENCES_HASH                   = 383,  10,   8,    0, 256,   142, [0xc8,0x88,0xc8,0x73,0x30,0x2b,0x92,0xb0,0x0f,0x20,0x68,0x52,0xc9,0xea,0xef,0x00,0x0b,0x40,0x10,0x9a,0x53,0xdd,0x68,0x6a,0x53,0xf1,0x1d,0xb5,0x07,0x4d,0x99,0x37];
            JET_INPUT_ANNEXES_HASH                     = 384,  10,   8,    0, 256,   155, [0xde,0xd1,0x52,0x2e,0xfa,0x5a,0x2b,0x37,0x61,0x73,0xe4,0x40,0xde,0x22,0x7a,0xd0,0xc9,0x2b,0xe2,0xed,0xce,0x7c,0x23,0xb5,0x14,0x80,0xe5,0x0a,0x77,0xfc,0x56,0x4b];
            JET_INPUT_SCRIPT_SIGS_HASH                 = 385,  10,   8,    0, 256,   138, [0x6c,0x74,0x81,0x42,0x01,0x24,0xb6,0x64,0x5d,0x32,0xff,0x9b,0x45,0x4a,0x1c,0x92,0xc6,0x71,0x86,0x41,0x0e,0x23,0xcf,0x60,0x99,0x15,0xdf,0x90,0x72,0x12,0x0f,0xc6];
            JET_ISSUANCE_HASH                          = 386,   5,  75,   32, 257,  3738, [0x6e,0x9f,0x8a,0xe8,0xc4,0x5b,0xfb,0x7e,0x4e,0x0c,0xf2,0xd0,0x0f,0x66,0x83,0x2b,0x47,0x9d,0xe7,0x58,0x2c,0xdb,0xc8,0x51,0xd0,0xb3,0x23,0x0f,0xdf,0xbb,0xb7,0x8d];
            JET_ISSUANCE_ASSET_AMOUNTS_HASH            = 387,  10,   8,    0, 256,   139, [0x70,0xf1,0x1c,0x3b,0x3b,0x5d,0x16,0x57,0xd3,0xb7,0xc7,0xee,0xec,0x85,0x0c,0x30,0xa3,0x2e,0xa9,0x6a,0xa3,0x64,0x26,0xfa,0x30,0xeb,0xf5,0x49,0x98,0x51,0xa8,0x80];
            JET_ISSUANCE_TOKEN_AMOUNTS_HASH            = 388,  10,   8,    0, 256,   138, [0x94,0xb5,0xa4,0x59,0x5b,0x67,0x4d,0xbf,0xc4,0x9c,0x4e,0x8e,0xa1,0xa9,0xab,0xc9,0x3e,0xd2,0xf7,0x70,0x7c,0x42,0x12,0xa3,0x2b,0x5b,0x86,0xac,0x13,0x18,0xc9,0xde];
            JET_ISSUANCE_RANGE_PROOFS_HASH             = 389,  10,   8,    0, 256,   129, [0x7e,0x97,0xf5,0x19,0x53,0x48,0x31,0xc7,0x7a,0xcf,0x73,0xa2,0x0f,0xd5,0x3c,0xb3,0x1d,0x1d,0x15,0x6c,0x9a,0xcb,0xbf,0x87,0x3d,0x14,0x92,0xd6,0x0d,0x13,0x67,0xd8];
            JET_ISSUANCE_BLINDING_ENTROPY_HASH         = 390,  10,   8,    0, 256,   129, [0xbf,0xb6,0xa9,0x34,0x44,0xe2,0xa0,0xb3,0xfb,0x7c,0x13,0xd1,0x58,0x9a,0x78,0x7b,0x66,0xe8,0x4b,0x69,0xb6,0x27,0x4c,0xea,0x20,0xad,0x99,0x99,0xeb,0x8c,0xa6,0x7c];
            JET_INPUT_UTXO_HASH                        = 391,   5,  75,   32, 257,  1996, [0x85,0x03,0xd0,0x52,0x6b,0xa9,0x5a,0x8f,0xba,0x8c,0xa1,0x35,0x1c,0x79,0x91,0xc2,0xa3,0x86,0xb7,0x2f,0xa8,0x14,0x31,0xea,0xdb,0xab,0x62,0xcc,0x1f,0x5d,0xc5,0x18];
            JET_INPUT_AMOUNTS_HASH                     = 392,  10,   8,    0, 256,   140, [0x2b,0x4d,0xf4,0x7e,0x75,0x8f,0xfe,0x88,0xe9,0xcd,0x5d,0x39,0x6d,0xf3,0xd7,0xf9,0xec,0x2f,0xbd,0x5a,0x53,0x95,0xa6,0xd8,0xc1,0xab,0x70,0x44,0x00,0xc6,0x4f,0x70];
            JET_INPUT_SCRIPTS_HASH                     = 393,  10,   8,    0, 256,   137, [0xdc,0x13,0x51,0x9e,0x75,0x3e,0x58,0x75,0x3c,0x70,0x98,0x85,0x41,0xad,0x8a,0x0b,0xb5,0x88,0x8d,0x08,0x46,0xe3,0x5e,0x4d,0x42,0x73,0xf6,0x56,0x85,0x32,0x2a,0xe9];
            JET_TAPLEAF_HASH                           = 394,  10,   8,    0, 256,   136, [0xd4,0x5a,0x66,0x1f,0xc9,0x10,0x0e,0x2e,0xa9,0xdf,0x78,0x9c,0xa2,0x34,0x6d,0xa8,0x42,0x71,0x7e,0xf6,0xa8,0xc8,0x24,0x18,0x4f,0x2d,0xa8,0xc7,0xfb,0x01,0x62,0x03];
            JET_TAPPATH_HASH                           = 395,  10,   8,    0, 256,   143, [0x9d,0xa9,0x06,0xe3,0xec,0x08,0x60,0x65,0xbe,0x14,0x41,0x36,0xb5,0x16,0x20,0xb6,0x6d,0xdf,0x4d,0x71,0x38,0x57,0x35,0x4e,0xba,0x3b,0x97,0xc7,0x75,0x85,0xf4,0x43];
            JET_OUTPOINT_HASH                          = 396, 108,  63, 1375, 830,   319, [0x8d,0x2a,0x5a,0xa0,0x6e,0x98,0xc4,0x1b,0x30,0xfd,0x07,0x03,0xe5,0xe5,0x4c,0x86,0xb4,0x2b,0xee,0x33,0xbc,0x89,0xcb,0x60,0x93,0xcd,0xb0,0x94,0x05,0xa7,0x2d,0x9d];
            JET_ASSET_AMOUNT_HASH                      = 397, 109,  63, 1346, 830,   308, [0xa8,0x64,0xd1,0xf1,0xf8,0x39,0x50,0xb6,0x31,0x96,0xfe,0x88,0xba,0xec,0x2e,0x42,0x28,0x95,0x32,0x30,0xbe,0x45,0xc8,0x8c,0x4e,0x0b,0x99,0x17,0x8b,0x33,0x8f,0x07];
            JET_NONCE_HASH                             = 398, 110,  63, 1089, 830,   317, [0xfb,0x1e,0x03,0x44,0xdc,0xda,0xf9,0xdb,0x91,0xb9,0x87,0xe8,0xf9,0x66,0x10,0x67,0x9f,0x05,0xde,0xb2,0x06,0xb4,0x01,0x05,0x75,0x02,0xa4,0x84,0xaa,0x87,0xf8,0xbf];
            JET_ANNEX_HASH                             = 399,  95,  63, 1087, 830,   241, [0xeb,0xa1,0xb7,0xfb,0x2e,0xa8,0xd5,0x7a,0xf3,0xb6,0x27,0x3e,0x51,0x82,0xfb,0x99,0xdb,0x17,0x08,0xb2,0xd0,0xaf,0xb9,0xc6,0xad,0x03,0x58,0xcc,0x3f,0x64,0x7d,0xc8];
            JET_BUILD_TAPLEAF_SIMPLICITY               = 400,   8,   8,  256, 256,  1843, [0x73,0x6e,0x9f,0xce,0xfb,0x5b,0x87,0x3e,0x09,0xf2,0x68,0x1e,0x74,0xe4,0x9f,0x5a,0x10,0x56,0xf9,0x0a,0xf5,0x2a,0xb3,0xec,0x5b,0x19,0x77,0x27,0xd3,0x98,0x34,0xbe];
            JET_BUILD_TAPBRANCH                        = 401,   9,   8,  512, 256,  2563, [0xcb,0xec,0xf9,0xbc,0xe1,0x72,0xc5,0x0f,0x58,0x59,0x51,0xdf,0xf0,0xe0,0x52,0x3d,0xb1,0x09,0xe5,0x70,0x25,0xec,0x37,0xde,0x2c,0x3a,0x74,0xd4,0xa6,0x73,0xf2,0x25];
            JET_BUILD_TAPTWEAK                         = 402,   9,   8,  512, 256, 92813, [0x38,0x74,0x1f,0x80,0xa2,0xbf,0x10,0xf8,0xf8,0x72,0x30,0x77,0xc6,0x74,0x1c,0xbe,0xae,0x2d,0xca,0xc8,0x57,0x90,0x1b,0x81,0x37,0x25,0x80,0x6f,0x21,0x89,0x8e,0xe3];
            JET_CHECK_LOCK_HEIGHT                      = 403,   5,  10,   32,   0,    77, [0x9e,0x78,0x98,0xd0,0x37,0x62,0x71,0x34,0xd2,0xbd,0x70,0xc7,0xfc,0xa9,0xcb,0xa4,0x5e,0xaf,0x26,0x7d,0x4d,0x09,0xad,0x50,0xa9,0xef,0x71,0x7a,0x8f,0x27,0x49,0xdb];
            JET_CHECK_LOCK_TIME                        = 404,   5,  10,   32,   0,    93, [0x68,0x67,0x3d,0x12,0xe2,0x73,0x2f,0xaa,0x1d,0x39,0xe2,0x13,0x6b,0x14,0x06,0xaf,0xa0,0x98,0xa8,0x4c,0x96,0xe8,0xd6,0x05,0x02,0xa2,0xdd,0x61,0xc5,0x95,0x70,0xbb];
            JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DISTANCE  = 405,   4,  10,   16,   0,   105, [0x7f,0x78,0xc7,0xa7,0x7a,0x25,0xad,0xa2,0x23,0x26,0x7d,0x23,0x9a,0x59,0x22,0xf7,0x64,0xb8,0xac,0x0c,0x2f,0xce,0xf6,0x8e,0xb9,0x3c,0x0d,0x92,0xda,0x4a,0xf5,0x15];
            JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DURATION  = 406,   4,  10,   16,   0,   102, [0x73,0xda,0xc8,0xe2,0x5d,0x87,0xea,0xf3,0x82,0xc2,0xa7,0x72,0x06,0xad,0x38,0xb9,0x38,0x43,0x61,0xe7,0xd0,0xdc,0x87,0xc0,0xfa,0x7a,0xf7,0xea,0x52,0x45,0x97,0xb7];
            JET_TX_LOCK_HEIGHT                         = 407,  10,   5,    0,  32,    80, [0xc2,0x02,0x57,0xf8,0xe7,0x6e,0xcd,0x0a,0xe7,0xad,0x63,0x4f,0x5d,0xfa,0x68,0xae,0x9a,0x5e,0xde,0xd0,0xe2,0xee,0xbe,0x4e,0xe5,0x2c,0xb4,0x7a,0xcf,0xb0,0x26,0x4c];
            JET_TX_LOCK_TIME                           = 408,  10,   5,    0,  32,    80, [0x3e,0xe1,0x90,0x05,0x42,0xd0,0x1e,0xfd,0x4e,0x9a,0x01,0xd4,0xef,0xb1,0xf9,0xdd,0x99,0x2c,0xed,0x35,0xb7,0xa7,0x52,0xf8,0x3d,0xa5,0x93,0x38,0x15,0x38,0xde,0xa4];
            JET_BROKEN_DO_NOT_USE_TX_LOCK_DISTANCE     = 409,  10,   4,    0,  16,    91, [0x4c,0x77,0x73,0xb8,0x18,0xcb,0x7e,0xe5,0xf5,0x4f,0x92,0x5a,0xad,0x01,0x56,0x77,0xa0,0x43,0xa7,0x2f,0x31,0x6a,0x18,0x7c,0xc2,0x8c,0x69,0x6c,0xfc,0xb9,0x08,0x07];
            JET_BROKEN_DO_NOT_USE_TX_LOCK_DURATION     = 410,  10,   4,    0,  16,    84, [0xcc,0x9c,0x64,0xc8,0xb6,0xeb,0x4b,0xf0,0x96,0x94,0xaf,0x5a,0x35,0xd9,0x57,0xa4,0x05,0xe6,0x6c,0x1b,0x35,0x22,0x4e,0xd6,0x75,0x87,0x89,0x18,0x45,0x24,0x40,0xb2];
            JET_TX_IS_FINAL                            = 411,  10,   0,    0,   1,    71, [0x8b,0x31,0x45,0x72,0x24,0x70,0xa0,0x7d,0xe9,0x0a,0x28,0xba,0x89,0xf3,0xf8,0x86,0x42,0x61,0x00,0x96,0x54,0xce,0x86,0x6c,0xd8,0xea,0xf7,0x6c,0x5d,0x86,0x26,0xeb];
            JET_ISSUANCE                               = 412,   5,  98,   32,   3,    91, [0x5c,0x64,0x63,0x12,0xc1,0x69,0xc6,0x80,0x27,0x97,0x9e,0x1b,0xc3,0x26,0xc5,0xdc,0x95,0xe5,0xc5,0x16,0x8d,0x00,0xd9,0x8e,0x9d,0x50,0x4a,0x7c,0xde,0x21,0xd7,0x68];
            JET_ISSUANCE_ASSET                         = 413,   5,  94,   32, 258,   151, [0x69,0x0b,0xf9,0x18,0xe1,0x52,0x77,0x56,0xcf,0xbb,0xf5,0x1c,0x83,0x13,0x62,0x14,0x37,0x56,0xd5,0x2d,0x04,0xe1,0x29,0x4f,0x12,0x64,0x95,0x0c,0x62,0x67,0xe5,0xc9];
            JET_ISSUANCE_TOKEN                         = 414,   5,  94,   32, 258,   149, [0xbc,0x2c,0xb7,0xe9,0x64,0xb2,0xa2,0xae,0xd7,0x9b,0x75,0xc5,0xf4,0x40,0x8f,0xe8,0x4a,0x6d,0xc9,0xb9,0xe8,0xcd,0x2c,0x69,0x4d,0x57,0xc5,0xf9,0xb6,0x12,0x05,0xb9];
            JET_ISSUANCE_ENTROPY                       = 415,   5,  94,   32, 258,   153, [0x6d,0xdf,0x99,0xf2,0x8c,0x70,0x19,0x8d,0x65,0x41,0x7a,0x83,0x60,0x74,0xf1,0xb9,0xb6,0x10,0xf2,0x1f,0x51,0x19,0xfd,0x55,0x0f,0x60,0xb6,0xf8,0xe9,0x95,0xbb,0xf3];
            JET_CALCULATE_ISSUANCE_ENTROPY             = 416, 107,   8,  544, 256,  2095, [0xa6,0xe7,0xc4,0x34,0xae,0xe5,0xa7,0x33,0x0c,0x1f,0xc2,0x46,0xf7,0x1d,0xcf,0x05,0x1c,0xe5,0x4b,0xde,0xe7,0xb8,0xe6,0x39,0x57,0xbe,0x18,0xc2,0xd7,0x51,0xc6,0x53];
            JET_CALCULATE_ASSET                        = 417,   8,   8,  256, 256,   807, [0x67,0x6f,0x98,0x8e,0x54,0x72,0x51,0xe7,0xa0,0x9e,0xed,0xe1,0x92,0x0a,0x9c,0x5d,0x35,0xe7,0x57,0x59,0xe6,0xd8,0xd4,0x9b,0x58,0x0c,0xeb,0x3e,0x14,0x6b,0xcf,0x7e];
            JET_CALCULATE_EXPLICIT_TOKEN               = 418,   8,   8,  256, 256,   771, [0x87,0x52,0x28,0x02,0x0b,0x45,0x6c,0x99,0x8a,0xad,0x3a,0xc5,0xc4,0x83,0x6f,0x71,0x94,0x45,0xdc,0xbe,0x6b,0xd2,0x74,0xe8,0xca,0x14,0x5d,0x82,0x79,0x7e,0x1b,0x92];
            JET_CALCULATE_CONFIDENTIAL_TOKEN           = 419,   8,   8,  256, 256,   707, [0x8e,0x40,0x29,0x05,0x60,0x74,0x33,0x98,0x40,0xc0,0xe7,0x00,0x9b,0x66,0xf3,0x82,0xbb,0x98,0xd7,0xdd,0xe7,0x19,0xdd,0x2c,0x9f,0x2f,0xd3,0xac,0xd9,0x32,0x5a,0xc6];
            JET_LBTC_ASSET                             = 420,  10,   8,    0, 256,   145, [0x2a,0xf7,0xf7,0x3a,0xe3,0xfb,0xbf,0xa2,0xd2,0x3a,0x87,0x74,0xe6,0xe3,0xca,0x09,0x32,0x54,0xda,0x2f,0xd2,0xa9,0xf3,0x97,0xa6,0xae,0x0a,0x30,0xbb,0x48,0xf0,0xd7];
            JET_SCRIPT_CMR                             = 421,  10,   8,    0, 256,   136, [0xec,0x15,0xf5,0x9c,0x52,0x4d,0x94,0x14,0x69,0x81,0x19,0x54,0x65,0x4f,0x63,0x58,0x30,0xec,0xd7,0xde,0x51,0x76,0x62,0xb2,0x5c,0xa4,0xe8,0xd0,0x5c,0x2c,0xce,0x89];
            JET_INTERNAL_KEY                           = 422,  10,   8,    0, 256,   152, [0x9b,0x74,0x2e,0x47,0x1b,0x0e,0x59,0x1a,0x97,0x2b,0x0d,0x44,0x21,0xf9,0xc9,0x65,0x93,0x97,0xf5,0xda,0xba,0x2c,0x14,0xda,0xc6,0x2c,0x4a,0x33,0x9c,0xc3,0xe7,0xec];
            JET_CURRENT_INDEX                          = 423,  10,   5,    0,  32,    88, [0x15,0xe1,0x05,0x1f,0xf2,0x3f,0x85,0x1c,0x19,0x13,0x1f,0x0d,0xe6,0xed,0xc4,0x88,0x23,0x76,0xa2,0x57,0x90,0xdb,0xd9,0x10,0x28,0x24,0xaa,0x22,0xa8,0x89,0xae,0x84];
            JET_NUM_INPUTS                             = 424,  10,   5,    0,  32,    86, [0xb2,0x28,0x8e,0xba,0xad,0xcb,0xcf,0xce,0x1c,0x63,0x19,0x64,0xc8,0x6b,0x12,0x7d,0x6f,0x91,0xdc,0x65,0x7c,0x59,0xa7,0xfb,0x45,0x3e,0x91,0x11,0xd8,0x74,0x81,0xf5];
            JET_NUM_OUTPUTS                            = 425,  10,   5,    0,  32,    79, [0x26,0x7d,0x41,0x65,0x44,0x93,0x90,0x3e,0x02,0x57,0x75,0x1a,0xe6,0xd4,0x2d,0x9c,0xe1,0xbb,0x92,0x24,0x6d,0x0e,0xf7,0x67,0xc3,0x37,0xb0,0xc3,0x2b,0x19,0x72,0xfd];
            JET_LOCK_TIME                              = 426,  10,   5,    0,  32,    85, [0xa1,0x68,0x97,0xc5,0xdb,0x49,0x27,0xc6,0xcb,0x07,0xb1,0x65,0xbd,0x2c,0xc3,0x8b,0x36,0xa6,0x02,0x68,0x6c,0x74,0xa1,0x90,0x34,0xaa,0x37,0x87,0xac,0x58,0x2a,0x0b];
            JET_OUTPUT_ASSET                           = 427,   5, 100,   32, 259,   170, [0x57,0x5a,0x49,0xba,0xb2,0x1f,0xfe,0xe8,0xe5,0xbd,0x00,0xed,0xce,0x32,0x40,0x61,0x04,0xa0,0x5d,0xde,0xf5,0xfc,0x31,0xa1,0xa6,0x45,0xb1,0x29,0x54,0x8c,0x8f,0x3e];
            JET_OUTPUT_AMOUNT                          = 428,   5, 105,   32, 517,   298, [0x55,0xe4,0x13,0x99,0x21,0x69,0x40,0x8e,0x33,0x8e,0x11,0xa8,0xd7,0xbe,0x60,0x2b,0x3e,0xc9,0x51,0x1e,0x7e,0xb6,0x91,0xdf,0x32,0xd9,0x79,0x7a,0x63,0x95,0xa1,0xa1];
            JET_OUTPUT_NONCE                           = 429,   5, 101,   32, 260,   196, [0x71,0x75,0xfd,0x99,0xa2,0xba,0xa1,0xc3,0xaf,0xaa,0xf7,0xfa,0xbd,0xaa,0x67,0xc2,0xc8,0x27,0x48,0x3b,0xc8,0xa0,0xb9,0x76,0x50,0xcb,0x79,0x42,0xea,0x29,0x5a,0x18];
            JET_OUTPUT_SCRIPT_HASH                     = 430,   5,  75,   32, 257,   151, [0x2f,0x51,0x39,0x26,0x6f,0x14,0x3a,0x33,0xe1,0x66,0x8e,0x59,0x4f,0x43,0xe8,0xd1,0x39,0x44,0x07,0xe3,0xa9,0xb8,0xb8,0x02,0xb3,0x9a,0x5e,0x1e,0xdc,0x54,0xe8,0x51];
            JET_OUTPUT_NULL_DATUM                      = 431,   6, 106,   64, 261,    87, [0x38,0xa5,0xa7,0xe8,0x61,0xb3,0xb3,0x6c,0xce,0x68,0x3a,0x77,0x2d,0xb0,0xc8,0x62,0x8b,0x7f,0xd3,0xb4,0xcf,0x8e,0x7b,0xce,0x70,0x75,0x8f,0xa6,0xf6,0xf1,0x47,0xbf];
            JET_OUTPUT_IS_FEE                          = 432,   5,  97,   32,   2,    92, [0x9f,0xbb,0xe8,0xae,0xbd,0xed,0xd5,0x77,0xae,0x46,0x62,0x80,0xa9,0x9b,0x67,0xb7,0x34,0x32,0x87,0xef,0x34,0x06,0x92,0x53,0x4a,0x00,0x98,0x03,0x15,0xe5,0x17,0x72];
            JET_OUTPUT_SURJECTION_PROOF                = 433,   5,  75,   32, 257,   151, [0x09,0x16,0x60,0x08,0x1d,0x52,0xc3,0x3f,0x17,0xa9,0x56,0xbd,0xda,0xc6,0x2a,0xa2,0xd2,0xed,0x92,0x8f,0x8c,0xff,0xef,0x4c,0xf8,0xdb,0xb6,0x97,0xb1,0x53,0xaa,0x65];
            JET_OUTPUT_RANGE_PROOF                     = 434,   5,  75,   32, 257,   154, [0x6f,0xf9,0xef,0x3d,0xac,0x50,0x43,0x10,0xdf,0xbc,0x60,0x56,0x1d,0x2a,0xdd,0xeb,0x44,0x93,0x2f,0x77,0x7e,0x7f,0x13,0xad,0xf0,0x77,0x4e,0xb6,0xb1,0x4d,0xf9,0x66];
            JET_TOTAL_FEE                              = 435,   8,   6,  256,  64,   230, [0x4e,0xba,0x3f,0x22,0xba,0xc0,0xa4,0x65,0xe4,0xd0,0x8a,0x9a,0xc4,0x05,0x18,0xef,0x97,0x2c,0x2e,0x86,0x12,0x09,0x0a,0x51,0xe3,0x20,0x3f,0xcb,0xd2,0xf4,0xed,0xbe];
            JET_CURRENT_PEGIN                          = 436,  10,  75,    0, 257,   147, [0x36,0x9a,0xd5,0xf6,0xd7,0x60,0x48,0x1c,0xb3,0x53,0xa9,0xba,0xcf,0x90,0x0f,0xf1,0x62,0xb7,0x60,0x40,0xc0,0x7a,0xd0,0xa8,0x3e,0x52,0xfc,0xce,0xf1,0x29,0x57,0x90];
            JET_CURRENT_PREV_OUTPOINT                  = 437,  10,  90,    0, 288,   156, [0xa1,0xec,0x90,0x9c,0x81,0xe5,0x08,0xe8,0x6e,0x13,0x61,0xba,0x82,0xe5,0xfb,0x47,0xa2,0xc7,0x6b,0xff,0xba,0x73,0x21,0xa6,0xfc,0x13,0xcb,0x12,0xaf,0x7f,0x69,0x7c];
            JET_CURRENT_ASSET                          = 438,  10,  99,    0, 258,   171, [0x03,0xc8,0x44,0x59,0xa5,0xec,0xdf,0xdb,0x46,0xe3,0xd3,0x8e,0xcb,0x79,0xff,0x22,0x24,0x3f,0xdc,0xf7,0x0d,0x80,0xda,0x1b,0xa4,0x56,0x99,0xe7,0x00,0x8e,0xec,0xfe];
            JET_CURRENT_AMOUNT                         = 439,  10, 104,    0, 516,   225, [0x9e,0x7b,0xc9,0x6d,0x06,0xc1,0xf4,0xa4,0xd2,0xbd,0x43,0x33,0xd5,0x56,0x43,0xcb,0xa6,0x86,0x3d,0x3a,0x33,0x8e,0x31,0xdc,0x0d,0x17,0x95,0x58,0x41,0x56,0xea,0x69];
            JET_CURRENT_SCRIPT_HASH                    = 440,  10,   8,    0, 256,   134, [0xbf,0xaf,0x85,0x84,0x43,0xce,0xc8,0x33,0x7e,0x37,0x83,0x9d,0xc4,0x11,0x35,0x02,0x71,0x84,0x58,0x0c,0x89,0x21,0x57,0xce,0x73,0x04,0x18,0xc0,0x8d,0x5e,0xd8,0x38];
            JET_CURRENT_SEQUENCE                       = 441,  10,   5,    0,  32,    89, [0x0f,0x42,0x24,0xf9,0xaa,0x86,0x44,0xf5,0xc0,0xf7,0x91,0x0f,0x17,0x39,0x04,0x1a,0xec,0x8e,0x7a,0xf7,0x7b,0x5f,0x38,0xcf,0xdc,0xa0,0xfd,0xf4,0x82,0x67,0xa6,0xc3];
            JET_CURRENT_ANNEX_HASH                     = 442,  10,  75,    0, 257,    79, [0x5f,0x68,0xbd,0xaf,0xd4,0x17,0xfe,0xbb,0x10,0xde,0xe1,0x6b,0x1d,0x47,0xc2,0x1f,0xa9,0x7e,0xfc,0x91,0x91,0x57,0xc7,0xf7,0xbc,0x54,0xa6,0x1d,0xc4,0xf9,0xf7,0xd6];
            JET_CURRENT_SCRIPT_SIG_HASH                = 443,  10,   8,    0, 256,   139, [0x8b,0xaa,0x9d,0xf8,0x54,0xfe,0x33,0xee,0xea,0x66,0x19,0x5c,0x97,0xce,0x18,0xed,0x70,0x1e,0x10,0x7e,0xea,0x7e,0x02,0xfb,0x26,0x03,0xb2,0xc1,0x21,0x57,0x50,0x66];
            JET_CURRENT_REISSUANCE_BLINDING            = 444,  10,  75,    0, 257,    94, [0xb7,0x15,0x50,0xc8,0xf6,0x2e,0x7a,0xac,0xff,0x13,0xe8,0xd3,0xc0,0xae,0x05,0x4e,0xf0,0x36,0x40,0x9d,0x76,0xc0,0x65,0x79,0xc0,0x26,0xad,0x68,0xa1,0xb5,0x61,0xf8];
            JET_CURRENT_NEW_ISSUANCE_CONTRACT          = 445,  10,  75,    0, 257,   145, [0x23,0x78,0x15,0x67,0x5e,0x9e,0x9c,0xf4,0xd8,0x54,0x85,0x60,0xc7,0x61,0xe3,0xba,0x7f,0x64,0xdc,0xf2,0x5c,0x99,0x52,0x1b,0xe9,0xd8,0x57,0xe4,0xea,0x41,0xd8,0x68];
            JET_CURRENT_REISSUANCE_ENTROPY             = 446,  10,  75,    0, 257,    85, [0x8b,0x27,0x15,0x32,0x7a,0x0a,0xc6,0xb0,0xd1,0x8a,0x2e,0x51,0xfb,0xda,0x46,0xc4,0xb1,0x18,0xee,0x06,0x37,0xd1,0x14,0xae,0x3e,0x58,0xa2,0x3b,0x45,0xd6,0x7f,0xf8];
            JET_CURRENT_ISSUANCE_ASSET_AMOUNT          = 447,  10, 102,    0, 259,   165, [0xdc,0x41,0x0e,0xc6,0x99,0x46,0xf0,0x8b,0x9c,0x4a,0x40,0xcf,0x38,0x81,0x9c,0xbb,0x01,0x4e,0x98,0xfc,0xe0,0xa9,0xb1,0x96,0x51,0x45,0x57,0x47,0x7f,0xe1,0xc2,0xa7];
            JET_CURRENT_ISSUANCE_TOKEN_AMOUNT          = 448,  10, 102,    0, 259,   188, [0xe3,0xea,0x9c,0x61,0x70,0x95,0x5f,0x27,0xb0,0x1b,0x12,0x0c,0xd6,0x3a,0x36,0x08,0x50,0xcc,0x70,0x0f,0x47,0x25,0x19,0x3b,0xdf,0xf8,0x8e,0x01,0xdf,0xb0,0x4e,0xad];
            JET_CURRENT_ISSUANCE_ASSET_PROOF           = 449,  10,   8,    0, 256,   140, [0xe5,0xc1,0xc6,0xf7,0xea,0x02,0x96,0x14,0x8e,0x76,0xf8,0xb1,0x79,0xd4,0x15,0x19,0x82,0x73,0xdc,0xc8,0xe1,0xfd,0x89,0x1f,0x83,0xef,0x2b,0xdf,0xb0,0x69,0x29,0x36];
            JET_CURRENT_ISSUANCE_TOKEN_PROOF           = 450,  10,   8,    0, 256,   144, [0x92,0xe7,0xd9,0xdd,0xbf,0x75,0x6e,0x3e,0x62,0x2a,0x44,0xd4,0xd0,0x0e,0x84,0x23,0x6b,0xcc,0xe4,0x2f,0x16,0xf3,0x20,0x0e,0x8b,0x89,0xc0,0x3c,0x44,0x1e,0x45,0x8a];
            JET_INPUT_PEGIN                            = 451,   5,  94,   32, 258,   151, [0xdb,0x37,0x6f,0x4a,0xe8,0x4e,0xc0,0x51,0xa4,0x94,0xd7,0x66,0x80,0x39,0x72,0x7b,0x53,0x35,0x3b,0xe5,0xae,0x04,0x5b,0xe7,0x6c,0x4b,0x04,0xda,0xbd,0x5b,0xbf,0xbb];
            JET_INPUT_PREV_OUTPOINT                    = 452,   5,  91,   32, 289,   160, [0x91,0xf4,0xd6,0xec,0x48,0x4f,0x60,0xca,0xe9,0x29,0x78,0x58,0xca,0xc4,0x7d,0xad,0x50,0xdb,0x07,0xdc,0x1f,0x93,0x7a,0xc6,0x14,0x4c,0x9c,0xb4,0xa9,0xef,0x79,0xd2];
            JET_INPUT_ASSET                            = 453,   5, 100,   32, 259,   162, [0x87,0x2b,0x36,0x53,0xd6,0x5a,0xe7,0xf9,0x16,0x6c,0xbf,0x70,0xd4,0xfd,0x31,0x40,0x47,0x98,0x88,0x4d,0x61,0x1b,0x64,0x7f,0xb9,0xf4,0xa3,0x07,0xc4,0x80,0x11,0xb8];
            JET_INPUT_AMOUNT                           = 454,   5, 105,   32, 517,   285, [0xdd,0x65,0xac,0x32,0xc8,0x7d,0x99,0x6b,0x40,0x72,0x00,0xfe,0xef,0xc4,0x79,0xa9,0x11,0x9c,0x1f,0x28,0xca,0xa4,0x88,0xb0,0xaa,0xc3,0xac,0xf5,0x93,0x78,0xd6,0xba];
            JET_INPUT_SCRIPT_HASH                      = 455,   5,  75,   32, 257,   147, [0xc3,0x16,0xdf,0x21,0x77,0x8e,0x62,0x41,0x05,0xca,0x59,0x90,0x4b,0x92,0x08,0xe2,0xd4,0x23,0x22,0x8b,0x3e,0xb1,0xcf,0x68,0xb8,0xec,0xa4,0x7b,0xbc,0x7b,0x2f,0xf3];
            JET_INPUT_SEQUENCE                         = 456,   5,  92,   32,  33,    99, [0x3c,0x6e,0x4a,0x3c,0x21,0xce,0xd5,0x24,0x73,0x6c,0x54,0x5c,0x20,0xe4,0xe2,0xde,0xf7,0x67,0x8f,0x08,0x4c,0xd1,0x2b,0xcd,0x65,0x06,0xa5,0x20,0x0b,0x5c,0x17,0x38];
            JET_INPUT_ANNEX_HASH                       = 457,   5,  94,   32, 258,    90, [0x0f,0xd9,0xe4,0xc6,0x31,0x6b,0x37,0x28,0x6e,0x88,0x54,0x43,0x0e,0x7d,0x74,0x18,0x21,0xdc,0x89,0x54,0x4a,0x3a,0x59,0xf0,0x3d,0xfa,0x40,0xe5,0x32,0xb8,0x10,0x7f];
            JET_INPUT_SCRIPT_SIG_HASH                  = 458,   5,  75,   32, 257,   153, [0x94,0x1f,0x2b,0x4f,0x3b,0x7f,0x20,0x97,0xd6,0xea,0x00,0xe9,0x7c,0x1e,0x2b,0xa0,0x1c,0xb2,0x64,0x87,0xc5,0xd2,0xf4,0x72,0x37,0x38,0xb3,0x7c,0x73,0x2c,0x05,0xc4];
            JET_REISSUANCE_BLINDING                    = 459,   5,  94,   32, 258,    91, [0xeb,0x6e,0x58,0x1e,0x20,0xba,0x0b,0xab,0xe9,0x04,0xc8,0xda,0x71,0xa8,0x1f,0x7c,0x88,0xb9,0xcf,0x4f,0x42,0xd7,0x8b,0x54,0x0c,0x1b,0x39,0x8c,0x3f,0x10,0x5c,0xcc];
            JET_NEW_ISSUANCE_CONTRACT                  = 460,   5,  94,   32, 258,   157, [0xdb,0x64,0x80,0x8c,0x3f,0xf4,0x48,0x80,0xd7,0x2b,0xc2,0x95,0xd9,0xac,0x06,0x43,0xe5,0x14,0x04,0xde,0x53,0x98,0xad,0x9e,0x93,0x1b,0xd3,0xd2,0xad,0xbc,0xa6,0xc4];
            JET_REISSUANCE_ENTROPY                     = 461,   5,  94,   32, 258,    93, [0xd1,0xd2,0x2c,0x49,0x7f,0x12,0x9c,0x6d,0x6f,0xdb,0xe4,0x91,0x36,0x4a,0x35,0x13,0xbc,0xd6,0x6e,0x15,0x61,0x8c,0xbb,0xe2,0xe5,0x07,0x39,0xbd,0x83,0x4d,0xb7,0xf8];
            JET_ISSUANCE_ASSET_AMOUNT                  = 462,   5, 103,   32, 260,   162, [0x83,0x60,0x51,0x46,0xff,0x26,0xa4,0x9c,0xa1,0x6f,0x1c,0x4a,0x6e,0x0c,0xe0,0xb7,0xc2,0x14,0xdf,0x12,0xc3,0x77,0xf5,0x22,0x52,0x3d,0xeb,0x6d,0x5d,0x0e,0xe4,0x4d];
            JET_ISSUANCE_TOKEN_AMOUNT                  = 463,   5, 103,   32, 260,   196, [0x7e,0x10,0x64,0x64,0xa1,0x3b,0x67,0x64,0xce,0x74,0xd3,0xfe,0x6b,0xa1,0xcb,0xd5,0xf4,0xae,0xb8,0x6b,0xbb,0xdf,0x58,0x88,0xdd,0xf9,0x90,0x1d,0xd8,0xb6,0x19,0xaa];
            JET_ISSUANCE_ASSET_PROOF                   = 464,   5,  75,   32, 257,   150, [0x0b,0x06,0x1f,0x9f,0x67,0x0c,0x05,0xdc,0x39,0xf4,0x38,0x31,0x3c,0x13,0x79,0xd9,0xbf,0x63,0xf4,0x4f,0x98,0x76,0xb9,0x56,0x69,0x3b,0x41,0xb7,0xf9,0x4c,0x6c,0x9d];
            JET_ISSUANCE_TOKEN_PROOF                   = 465,   5,  75,   32, 257,   150, [0x46,0xed,0x52,0x75,0xf5,0x5a,0xb3,0x41,0xf5,0x7c,0x35,0x19,0xff,0xed,0xf4,0xe3,0x7f,0x3f,0x59,0xc9,0x7c,0xe9,0xb8,0xe1,0x7f,0xff,0xae,0x16,0xc6,0xcc,0x1c,0x0e];
            JET_TAPLEAF_VERSION                        = 466,  10,   3,    0,   8,   105, [0xdd,0xb0,0xed,0xd6,0xce,0x1e,0x07,0x98,0x3d,0x1a,0x62,0x26,0xf0,0x0b,0x12,0x51,0x89,0xaf,0x13,0xbd,0x5c,0xd0,0x68,0x12,0x3a,0xd4,0x3f,0x48,0x20,0x1b,0x00,0x6f];
            JET_TAPPATH                                = 467,   3,  75,    8, 257,    83, [0x42,0xc0,0xc1,0xf2,0xef,0x0e,0x28,0xae,0x7d,0xef,0xa1,0x5e,0x84,0xa0,0x6f,0x35,0xfb,0xf6,0xfc,0x89,0x7b,0x29,0xf6,0x83,0xfe,0x1a,0x24,0xe3,0x0d,0xc5,0x8b,0xaf];
            JET_VERSION                                = 468,  10,   5,    0,  32,    93, [0x08,0x7f,0xc9,0x5c,0x41,0x00,0x33,0x48,0x75,0x9f,0xd8,0x40,0x37,0x2c,0x6f,0x91,0x2d,0x9b,0xe4,0xe6,0x1e,0xee,0x3c,0x6a,0x7a,0x40,0xdc,0x13,0xc9,0xc1,0xbc,0x70];
            JET_GENESIS_BLOCK_HASH                     = 469,  10,   8,    0, 256,   148, [0x00,0x60,0xb6,0x0d,0x02,0xb1,0x33,0x60,0x72,0x84,0x6a,0xcf,0xf4,0x4d,0xd0,0xf4,0x34,0x6c,0x74,0xa3,0x5e,0x7b,0x56,0x42,0x3f,0x95,0x19,0xc4,0x42,0xd1,0x5d,0xaf];
            JET_TRANSACTION_ID                         = 470,  10,   8,    0, 256,   139, [0x08,0xb8,0xeb,0x3c,0x2d,0x2d,0x95,0x84,0x58,0xe1,0x63,0xe9,0x43,0x34,0x95,0x0c,0x0b,0xb9,0x14,0xa0,0xb9,0xd2,0x14,0xfc,0x5e,0x9d,0xe8,0xf7,0x0a,0x17,0xa0,0xd4];
        } }
    };
}
pub(super) use elements_rows;
// Midstates after the doubled TapLeaf/elements, TapBranch/elements and TapTweak/elements tag hashes.
const TAPLEAF_MIDSTATE: [u32; 8] = [
    0xb9a55d5f, 0xf0ec2205, 0x24e8c2f5, 0xdcc34e13, 0xac003276, 0xf752b6d3, 0x5b436b9c, 0xa52debb7,
];
const TAPBRANCH_MIDSTATE: [u32; 8] = [
    0xfc9ef587, 0x3467b07f, 0xeb39397e, 0x55de9721, 0xf468adc7, 0x3a2077fc, 0xa057d593, 0xb988b48c,
];
const TAPTWEAK_MIDSTATE: [u32; 8] = [
    0x07b73f79, 0x8a2e07f5, 0xfb42ad28, 0xc9ae6d9d, 0x1b20006b, 0x902108cb, 0xc630d50d, 0xfc0cfb09,
];

const LBTC_ASSET: Hash = [
    0x6d, 0x52, 0x1c, 0x38, 0xec, 0x1e, 0xa1, 0x57, 0x34, 0xae, 0x22, 0xb7, 0xc4, 0x60, 0x64, 0x41,
    0x28, 0x29, 0xc0, 0xd0, 0x57, 0x9f, 0x0a, 0x71, 0x3d, 0x1c, 0x04, 0xed, 0xe9, 0x79, 0x02, 0x6f,
];

/// Asset or nonce, with the parity bit before the x-coordinate.
#[derive(Clone, Copy)]
pub enum Confidential {
    None,
    Explicit(Hash),
    Blinded(bool, Hash),
}

/// Preserve absence until issuance and fee membership have been decided.
#[derive(Clone, Copy)]
pub enum Amount {
    None,
    Explicit(u64),
    Blinded(bool, Hash),
}

fn normalize(a: Amount) -> Amount {
    match a {
        Amount::None => Amount::Explicit(0),
        _ => a,
    }
}

fn explicit_asset(a: Confidential) -> bool {
    matches!(a, Confidential::Explicit(_))
}
fn blinded_asset(a: Confidential) -> bool {
    matches!(a, Confidential::Blinded(..))
}
fn explicit_amount(a: Amount) -> bool {
    matches!(a, Amount::Explicit(_))
}
fn absent(a: Amount) -> bool {
    matches!(a, Amount::None)
}

fn blinded(a: Amount) -> bool {
    matches!(a, Amount::Blinded(..))
}

fn proof(confidential: bool, bytes: &[u8]) -> Hash {
    if confidential {
        hash_bytes(bytes)
    } else {
        hash_bytes(&[])
    }
}

fn append_conf(ctx: &mut Sha256Ctx8, value: Confidential, even: u8) {
    match value {
        Confidential::None => append(ctx, &[0]),
        Confidential::Explicit(x) => {
            append(ctx, &[1]);
            append(ctx, &x);
        }
        Confidential::Blinded(odd, x) => {
            append(ctx, &[even | odd as u8]);
            append(ctx, &x);
        }
    }
}

fn append_amount(ctx: &mut Sha256Ctx8, value: Amount) {
    match value {
        Amount::Blinded(odd, x) => append_conf(ctx, Confidential::Blinded(odd, x), 8),
        Amount::Explicit(n) => {
            append(ctx, &[1]);
            append(ctx, &n.to_be_bytes());
        }
        Amount::None => append(ctx, &[0]),
    }
}

fn append_value(ctx: &mut Sha256Ctx8, asset: Confidential, amount: Amount) {
    append_conf(ctx, asset, 10);
    append_amount(ctx, amount);
}

/// Only the entropy preimage uses little-endian vout. The last compression
/// here and the one defining the asset and token IDs have no SHA padding.
pub fn calculate_issuance_entropy(txid: &Hash, vout: u32, contract: &Hash) -> Hash {
    let mut ctx = stream();
    append(&mut ctx, txid);
    append(&mut ctx, &vout.to_le_bytes());
    let prev = hash_bytes(&finish(ctx));
    sha256::state_to_bytes(sha256::compress_2x32(sha256::IV, &prev, contract))
}

fn identifier(entropy: &Hash, kind: u8) -> Hash {
    let mut block = [0; 32];
    block[0] = kind;
    sha256::state_to_bytes(sha256::compress_2x32(sha256::IV, entropy, &block))
}

pub struct RawIssuance<'a> {
    pub blinding_nonce: Hash,
    /// Contract for new issuance, entropy for reissuance.
    pub asset_entropy: Hash,
    pub amount: Amount,
    pub inflation_keys: Amount,
    pub amount_range_proof: &'a [u8],
    pub inflation_keys_range_proof: &'a [u8],
}

#[derive(Clone, Copy)]
struct Issuance {
    present: bool,
    reissue: bool,
    nonce: Hash,
    field: Hash,
    entropy: Hash,
    asset_id: Hash,
    token_id: Hash,
    asset: Amount,
    token: Amount,
    asset_proof: Hash,
    token_proof: Hash,
}

fn issuance_fields(
    base: &BaseInputView,
    present: bool,
    reissue: bool,
    field: Hash,
    asset: Amount,
    keys: Amount,
) -> (Hash, Amount, Hash, Hash) {
    if !present {
        return ([0; 32], Amount::Explicit(0), [0; 32], [0; 32]);
    }
    let kind = if blinded(asset) { 2 } else { 1 };
    if reissue {
        return (
            field,
            Amount::Explicit(0),
            identifier(&field, 0),
            identifier(&field, kind),
        );
    }
    let entropy = calculate_issuance_entropy(&base.prev_txid, base.vout, &field);
    (
        entropy,
        normalize(keys),
        identifier(&entropy, 0),
        identifier(&entropy, kind),
    )
}

fn issuance(base: &BaseInputView, raw: &RawIssuance) -> Issuance {
    let amount = raw.amount;
    let keys = raw.inflation_keys;
    let present = !absent(amount) | !absent(keys);
    let reissue = present & (tx::compare(&raw.blinding_nonce, &[0; 32]) != 0);
    let asset = normalize(amount);
    let (entropy, token, asset_id, token_id) =
        issuance_fields(base, present, reissue, raw.asset_entropy, asset, keys);
    Issuance {
        present,
        reissue,
        nonce: raw.blinding_nonce,
        field: raw.asset_entropy,
        entropy,
        asset_id,
        token_id,
        asset,
        token,
        asset_proof: proof(blinded(asset), raw.amount_range_proof),
        token_proof: proof(blinded(token), raw.inflation_keys_range_proof),
    }
}

#[derive(Clone, Copy)]
pub struct ElementsInputView {
    base: BaseInputView,
    pegin: OptHash,
    asset: Confidential,
    amount: Amount,
    issuance: Issuance,
}

/// Bind normalized issuance data to the outpoint that determines its IDs.
/// The base view already contains the script and optional annex hashes.
pub fn prepare_input(
    base: BaseInputView,
    pegin: OptHash,
    asset: Confidential,
    amount: Amount,
    raw: &RawIssuance,
) -> ElementsInputView {
    ElementsInputView {
        base,
        pegin,
        asset,
        amount: normalize(amount),
        issuance: issuance(&base, raw),
    }
}

/// One cached null-data instruction. Codes 0..3 denote immediate pushes
/// and PUSHDATA1/2/4. Numeric constants retain the script opcode.
#[derive(Clone, Copy)]
pub struct Datum {
    code: u8,
    hash: Hash,
}
pub const EMPTY_DATUM: Datum = Datum {
    code: 0,
    hash: [0; 32],
};

fn push_length(script: &[u8], pos: usize, op: u8) -> Option<(usize, usize)> {
    if op < 0x4c {
        return Some((pos, op as usize));
    }
    if op > 0x60 {
        return None;
    }
    if op >= 0x4f {
        return Some((pos, 0));
    }
    if pos >= script.len() {
        return None;
    }
    let mut n = script[pos] as usize;
    let mut next = pos.wrapping_add(1);
    if op >= 0x4d {
        if next >= script.len() {
            return None;
        }
        n |= (script[next] as usize) << 8u32;
        next = next.wrapping_add(1);
    }
    if op == 0x4e {
        if next >= script.len() {
            return None;
        }
        n |= (script[next] as usize) << 16u32;
        next = next.wrapping_add(1);
        if next >= script.len() {
            return None;
        }
        n |= (script[next] as usize) << 24u32;
        next = next.wrapping_add(1);
    }
    Some((next, n))
}

fn datum(op: u8, bytes: &[u8]) -> Datum {
    if op >= 0x4f {
        return Datum {
            code: op,
            hash: [0; 32],
        };
    }
    let code = if op < 0x4c { 0 } else { op.wrapping_sub(0x4b) };
    Datum {
        code,
        hash: hash_bytes(bytes),
    }
}

fn parse_datum(script: &[u8], pos: usize) -> Option<(Datum, usize)> {
    if pos >= script.len() {
        return None;
    }
    let op = script[pos];
    let (start, n) = match push_length(script, pos.wrapping_add(1), op) {
        None => return None,
        Some(v) => v,
    };
    if start > script.len() {
        return None;
    }
    let (_, tail) = script.split_at(start);
    if n > tail.len() {
        return None;
    }
    let (bytes, _) = tail.split_at(n);
    Some((datum(op, bytes), start.wrapping_add(n)))
}

// Keep checking the suffix even when scratch fills up. Malformed scripts
// are ordinary outputs and consume no datum slots.
fn parse_null_data(script: &[u8], data: &mut [Datum], base: usize) -> Option<usize> {
    if script.is_empty() || script[0] != 0x6a {
        return None;
    }
    let mut pos = 1;
    let mut count = 0usize;
    while count < script.len() {
        if pos >= script.len() {
            break;
        }
        let (d, next) = match parse_datum(script, pos) {
            Some(v) => v,
            None => return None,
        };
        let index = base.wrapping_add(count);
        if index >= base && index < data.len() {
            data[index] = d;
        }
        pos = next;
        count += 1;
    }
    Some(count)
}

#[derive(Clone, Copy)]
pub struct ElementsOutputView {
    asset: Confidential,
    amount: Amount,
    nonce: Confidential,
    script: Hash,
    empty_script: bool,
    raw_fee: bool,
    range: Hash,
    surjection: Hash,
    null_data: bool,
    start: usize,
    count: usize,
}

/// Use one scratch entry per instruction of a valid null-data script.
/// For all other scripts an empty slice suffices.
#[allow(
    clippy::too_many_arguments,
    reason = "separate output fields and caller-owned storage"
)]
pub fn prepare_output(
    asset: Confidential,
    amount: Amount,
    nonce: Confidential,
    script: &[u8],
    range_proof: &[u8],
    surjection_proof: &[u8],
    data: &mut [Datum],
    used: &mut usize,
) -> Result<ElementsOutputView, JetError> {
    let start = *used;
    if start > data.len() {
        return Err(JetError::OutOfBounds);
    }
    let (null_data, count) = match parse_null_data(script, data, start) {
        None => (false, 0),
        Some(n) => (true, n),
    };
    if count > data.len().wrapping_sub(start) {
        return Err(JetError::OutOfBounds);
    }
    *used = start.wrapping_add(count);
    let raw_fee = script.is_empty() & explicit_asset(asset) & explicit_amount(amount);
    Ok(ElementsOutputView {
        asset,
        amount: normalize(amount),
        nonce,
        script: hash_bytes(script),
        empty_script: script.is_empty(),
        raw_fee,
        range: proof(blinded(amount), range_proof),
        surjection: proof(blinded_asset(asset), surjection_proof),
        null_data,
        start,
        count,
    })
}

#[derive(Clone, Copy)]
pub struct Fee {
    asset: Hash,
    amount: u64,
}
pub const EMPTY_FEE: Fee = Fee {
    asset: [0; 32],
    amount: 0,
};

#[allow(
    clippy::manual_swap,
    reason = "extract only guarded slice reads and writes"
)]
fn swap_fees(fees: &mut [Fee], a: usize, b: usize) {
    if a < fees.len() && b < fees.len() {
        let tmp = fees[a];
        fees[a] = fees[b];
        fees[b] = tmp;
    }
}

fn larger_child(fees: &[Fee], left: usize, end: usize) -> usize {
    let right = left.wrapping_add(1);
    if left < fees.len()
        && right < end
        && right < fees.len()
        && tx::compare(&fees[left].asset, &fees[right].asset) < 0
    {
        right
    } else {
        left
    }
}

// Heap order gives a bounded stack and O(n log n) worst-case preparation.
fn sift(fees: &mut [Fee], mut root: usize, end: usize) {
    let mut levels = 64u32;
    while levels > 0 {
        levels -= 1;
        if root >= end / 2 || root >= fees.len() {
            break;
        }
        let child = root.wrapping_mul(2).wrapping_add(1);
        let child = larger_child(fees, child, end);
        if child >= fees.len() {
            break;
        }
        if tx::compare(&fees[root].asset, &fees[child].asset) >= 0 {
            break;
        }
        swap_fees(fees, root, child);
        root = child;
    }
}

fn sort_fees(fees: &mut [Fee], count: usize) {
    let mut parent = count / 2;
    while parent > 0 {
        parent -= 1;
        sift(fees, parent, count);
    }
    let mut end = count;
    while end > 1 {
        end -= 1;
        swap_fees(fees, 0, end);
        sift(fees, 0, end);
    }
}

fn aggregate(fees: &mut [Fee], count: usize) -> usize {
    let mut used = 0usize;
    let mut i = 0;
    while i < count {
        if i >= fees.len() {
            break;
        }
        let row = fees[i];
        let last = used.wrapping_sub(1);
        if last < fees.len() && tx::compare(&fees[last].asset, &row.asset) == 0 {
            fees[last].amount = fees[last].amount.wrapping_add(row.amount);
        } else if used < fees.len() {
            fees[used] = row;
            used = used.wrapping_add(1);
        }
        i += 1;
    }
    used
}

fn fee_row(o: ElementsOutputView) -> Fee {
    match (o.asset, o.amount) {
        (Confidential::Explicit(asset), Amount::Explicit(amount)) => Fee { asset, amount },
        _ => EMPTY_FEE,
    }
}

fn prepare_fees(outputs: &[ElementsOutputView], fees: &mut [Fee]) -> Result<usize, JetError> {
    let mut count = 0usize;
    let mut i = 0;
    while i < outputs.len() {
        let o = outputs[i];
        if o.raw_fee {
            if count >= fees.len() {
                return Err(JetError::OutOfBounds);
            }
            fees[count] = fee_row(o);
            count = count.wrapping_add(1);
        }
        i += 1;
    }
    sort_fees(fees, count);
    Ok(aggregate(fees, count))
}

fn total_fee(fees: &[Fee], count: usize, asset: &Hash) -> u64 {
    let mut lo = 0usize;
    let mut hi = count;
    let mut steps = 64u32;
    while steps > 0 {
        if lo >= hi {
            break;
        }
        steps -= 1;
        let mid = lo.wrapping_add(hi.wrapping_sub(lo) / 2);
        if mid >= fees.len() {
            break;
        }
        let cmp = tx::compare(asset, &fees[mid].asset);
        if cmp == 0 {
            return fees[mid].amount;
        }
        if cmp < 0 {
            hi = mid;
        } else {
            lo = mid.wrapping_add(1);
        }
    }
    0
}

/// Every output must refer to its original instructions in `data`. Prepare
/// all outputs with [prepare_output] using one buffer and a shared cursor.
/// Cache construction checks each range but cannot detect substitution of
/// a different buffer of the same length.
#[derive(Clone, Copy)]
pub struct ElementsTxView<'a> {
    pub header: HeaderView,
    pub inputs: &'a [ElementsInputView],
    pub outputs: &'a [ElementsOutputView],
    /// The same instruction buffer used to prepare all outputs.
    pub data: &'a [Datum],
}

struct Inputs {
    outpoints: Hash,
    sequences: Hash,
    annexes: Hash,
    script_sigs: Hash,
    amounts: Hash,
    scripts: Hash,
    is_final: bool,
    distance: u32,
    duration: u32,
}

struct Issuances {
    assets: Hash,
    tokens: Hash,
    proofs: Hash,
    blinding: Hash,
}

struct Outputs {
    amounts: Hash,
    nonces: Hash,
    scripts: Hash,
    ranges: Hash,
    surjections: Hash,
}

pub struct ElementsCache<'a> {
    tx: ElementsTxView<'a>,
    fees: &'a [Fee],
    num_fees: usize,
    inputs: Inputs,
    issuances: Issuances,
    outputs: Outputs,
    inputs_hash: Hash,
    input_utxos_hash: Hash,
    issuances_hash: Hash,
    outputs_hash: Hash,
    tx_hash: Hash,
}

pub struct ElementsRun<'a> {
    cache: &'a ElementsCache<'a>,
    tap: TapView<'a>,
    tap_cache: TapCache,
    ix: u32,
    genesis: Hash,
    sig_all_hash: Hash,
}

fn append_point(ctx: &mut Sha256Ctx8, row: &ElementsInputView) {
    tx::append_opt(ctx, &row.pegin);
    tx::append_outpoint(ctx, &row.base.prev_txid, row.base.vout);
}

fn input_hash(row: &ElementsInputView) -> Hash {
    let mut ctx = stream();
    append_point(&mut ctx, row);
    append(&mut ctx, &row.base.sequence.to_be_bytes());
    tx::append_opt(&mut ctx, &row.base.annex_hash);
    finish(ctx)
}

fn input_utxo_hash(row: &ElementsInputView) -> Hash {
    let mut ctx = stream();
    append_value(&mut ctx, row.asset, row.amount);
    append(&mut ctx, &row.base.spent_script_hash);
    finish(ctx)
}

fn hash_inputs(rows: &[ElementsInputView], version: u32) -> Inputs {
    let mut points = stream();
    let mut sequences = stream();
    let mut annexes = stream();
    let mut sigs = stream();
    let mut scripts = stream();
    let mut amounts = stream();
    let mut is_final = true;
    let mut distance = 0;
    let mut duration = 0;
    let mut i = 0;
    while i < rows.len() {
        let row = rows[i];
        let b = row.base;
        append_point(&mut points, &row);
        append(&mut sequences, &b.sequence.to_be_bytes());
        tx::append_opt(&mut annexes, &b.annex_hash);
        append(&mut sigs, &b.script_sig_hash);
        append(&mut scripts, &b.spent_script_hash);
        append_value(&mut amounts, row.asset, row.amount);
        if b.sequence != u32::MAX {
            is_final = false;
        }
        // The four historical relative-lock jets take maxima across inputs.
        if version >= 2 && b.sequence < 0x8000_0000 {
            let n = b.sequence & 0xffff;
            if b.sequence & (1 << 22) != 0 {
                if n > duration {
                    duration = n;
                }
            } else if n > distance {
                distance = n;
            }
        }
        i += 1;
    }
    Inputs {
        outpoints: finish(points),
        sequences: finish(sequences),
        annexes: finish(annexes),
        script_sigs: finish(sigs),
        amounts: finish(amounts),
        scripts: finish(scripts),
        is_final,
        distance,
        duration,
    }
}

fn append_issued(ctx: &mut Sha256Ctx8, present: bool, id: Hash, amount: Amount) {
    if present {
        append_value(ctx, Confidential::Explicit(id), amount);
    } else {
        append(ctx, &[0, 0]);
    }
}

fn append_proofs(ctx: &mut Sha256Ctx8, x: &Issuance) {
    append(ctx, &x.asset_proof);
    append(ctx, &x.token_proof);
}

fn append_blinding(ctx: &mut Sha256Ctx8, x: &Issuance) {
    append(ctx, &[x.present as u8]);
    if x.present {
        append(ctx, &x.nonce);
        append(ctx, &x.field);
    }
}

fn issuance_hash(x: &Issuance) -> Hash {
    let mut ctx = stream();
    append_issued(&mut ctx, x.present, x.asset_id, x.asset);
    append_issued(&mut ctx, x.present, x.token_id, x.token);
    append_proofs(&mut ctx, x);
    append_blinding(&mut ctx, x);
    finish(ctx)
}

fn hash_issuances(rows: &[ElementsInputView]) -> Issuances {
    let mut assets = stream();
    let mut tokens = stream();
    let mut proofs = stream();
    let mut blinding = stream();
    let mut i = 0;
    while i < rows.len() {
        let x = &rows[i].issuance;
        append_issued(&mut assets, x.present, x.asset_id, x.asset);
        append_issued(&mut tokens, x.present, x.token_id, x.token);
        append_proofs(&mut proofs, x);
        append_blinding(&mut blinding, x);
        i += 1;
    }
    Issuances {
        assets: finish(assets),
        tokens: finish(tokens),
        proofs: finish(proofs),
        blinding: finish(blinding),
    }
}

fn output_hash(o: &ElementsOutputView) -> Hash {
    let mut ctx = stream();
    append_value(&mut ctx, o.asset, o.amount);
    append_conf(&mut ctx, o.nonce, 2);
    append(&mut ctx, &o.script);
    append(&mut ctx, &o.range);
    finish(ctx)
}

fn hash_outputs(rows: &[ElementsOutputView]) -> Outputs {
    let mut amounts = stream();
    let mut nonces = stream();
    let mut scripts = stream();
    let mut ranges = stream();
    let mut surjections = stream();
    let mut i = 0;
    while i < rows.len() {
        let o = rows[i];
        append_value(&mut amounts, o.asset, o.amount);
        append_conf(&mut nonces, o.nonce, 2);
        append(&mut scripts, &o.script);
        append(&mut ranges, &o.range);
        append(&mut surjections, &o.surjection);
        i += 1;
    }
    Outputs {
        amounts: finish(amounts),
        nonces: finish(nonces),
        scripts: finish(scripts),
        ranges: finish(ranges),
        surjections: finish(surjections),
    }
}

fn four(a: &Hash, b: &Hash, c: &Hash, d: &Hash) -> Hash {
    let mut ctx = stream();
    append(&mut ctx, a);
    append(&mut ctx, b);
    append(&mut ctx, c);
    append(&mut ctx, d);
    finish(ctx)
}

fn output_ranges_fit(outputs: &[ElementsOutputView], len: usize) -> bool {
    let mut left = outputs.len();
    while left > 0 {
        left -= 1;
        let o = outputs[left];
        if o.start > len || o.count > len - o.start {
            return false;
        }
    }
    true
}

/// Bind the transaction and its digest cache. Supply one fee slot per raw
/// fee output, including duplicate asset IDs. The sorted prefix stays
/// borrowed by the cache for logarithmic lookups.
pub fn prepare_elements_cache<'a>(
    tx: &ElementsTxView<'a>,
    fees: &'a mut [Fee],
) -> Result<ElementsCache<'a>, JetError> {
    if tx.inputs.len() > u32::MAX as usize || tx.outputs.len() > u32::MAX as usize {
        return Err(JetError::Failed);
    }
    if !output_ranges_fit(tx.outputs, tx.data.len()) {
        return Err(JetError::OutOfBounds);
    }
    let num_fees = match prepare_fees(tx.outputs, fees) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let inputs = hash_inputs(tx.inputs, tx.header.version);
    let issuances = hash_issuances(tx.inputs);
    let outputs = hash_outputs(tx.outputs);
    let inputs_hash = tx::triple(&inputs.outpoints, &inputs.sequences, &inputs.annexes);
    let input_utxos_hash = tx::pair(&inputs.amounts, &inputs.scripts);
    let issuances_hash = four(
        &issuances.assets,
        &issuances.tokens,
        &issuances.proofs,
        &issuances.blinding,
    );
    let outputs_hash = four(
        &outputs.amounts,
        &outputs.nonces,
        &outputs.scripts,
        &outputs.ranges,
    );
    let mut ctx = stream();
    append(&mut ctx, &tx.header.version.to_be_bytes());
    append(&mut ctx, &tx.header.lock_time.to_be_bytes());
    append(&mut ctx, &inputs_hash);
    append(&mut ctx, &outputs_hash);
    append(&mut ctx, &issuances_hash);
    append(&mut ctx, &outputs.surjections);
    append(&mut ctx, &input_utxos_hash);
    Ok(ElementsCache {
        tx: *tx,
        fees,
        num_fees,
        inputs,
        issuances,
        outputs,
        inputs_hash,
        input_utxos_hash,
        issuances_hash,
        outputs_hash,
        tx_hash: finish(ctx),
    })
}

impl<'a> ElementsCache<'a> {
    /// Prepare one spend against this transaction and genesis block.
    pub fn run(
        &'a self,
        tap: &TapView<'a>,
        genesis: Hash,
        ix: u32,
    ) -> Result<ElementsRun<'a>, JetError> {
        if ix as usize >= self.tx.inputs.len() || tap.path.len() > 128 {
            return Err(JetError::Failed);
        }
        let tap_cache = tx::compute_tap_cache(tap, &TAPLEAF_MIDSTATE);
        let mut ctx = stream();
        append(&mut ctx, &genesis);
        append(&mut ctx, &genesis);
        append(&mut ctx, &self.tx_hash);
        append(&mut ctx, &tap_cache.tap_env_hash);
        append(&mut ctx, &ix.to_be_bytes());
        Ok(ElementsRun {
            cache: self,
            tap: *tap,
            tap_cache,
            ix,
            genesis,
            sig_all_hash: finish(ctx),
        })
    }
}

// Every call to execute has already checked both complete cell ranges.
// Propagate errors explicitly so all reads precede any overlapping write.
macro_rules! checked {
    ($call:expr) => {
        match $call {
            Ok(value) => value,
            Err(e) => return Err(e),
        }
    };
}

fn read_conf(cells: &[u8], r: u32) -> Result<Confidential, JetError> {
    let explicit = checked!(read_bit(cells, r));
    let odd = checked!(read_bit(cells, r.wrapping_add(1)));
    let body = checked!(read_hash(cells, r.wrapping_add(2)));
    if explicit != 0 {
        Ok(Confidential::Explicit(body))
    } else {
        Ok(Confidential::Blinded(odd != 0, body))
    }
}

fn read_amount(cells: &[u8], r: u32) -> Result<Amount, JetError> {
    if checked!(read_bit(cells, r)) != 0 {
        return Ok(Amount::Explicit(checked!(read_uint(
            cells,
            r.wrapping_add(194),
            64
        ))));
    }
    let odd = checked!(read_bit(cells, r.wrapping_add(1)));
    let x = checked!(read_hash(cells, r.wrapping_add(2)));
    Ok(Amount::Blinded(odd != 0, x))
}

fn update_context(id: u32, cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let mut ctx = checked!(read_ctx8(cells, r));
    let p = r.wrapping_add(830);
    match id {
        JET_OUTPOINT_HASH => {
            let present = checked!(read_bit(cells, p)) != 0;
            let digest = checked!(read_hash(cells, p.wrapping_add(1)));
            let txid = checked!(read_hash(cells, p.wrapping_add(257)));
            let vout = checked!(read_u32(cells, p.wrapping_add(513)));
            tx::append_opt(&mut ctx, &OptHash { present, digest });
            tx::append_outpoint(&mut ctx, &txid, vout);
        }
        JET_ASSET_AMOUNT_HASH => {
            let asset = checked!(read_conf(cells, p));
            let amount = checked!(read_amount(cells, p.wrapping_add(258)));
            append_value(&mut ctx, asset, amount);
        }
        JET_NONCE_HASH => {
            let nonce = if checked!(read_bit(cells, p)) == 0 {
                Confidential::None
            } else {
                checked!(read_conf(cells, p.wrapping_add(1)))
            };
            append_conf(&mut ctx, nonce, 2);
        }
        _ => return Err(JetError::Unsupported),
    }
    tx::publish_ctx8(cells, w, &ctx)
}

fn build_hash(id: u32, cells: &[u8], r: u32) -> Result<Hash, JetError> {
    let a = checked!(read_hash(cells, r));
    let p = r.wrapping_add(256);
    match id {
        JET_BUILD_TAPLEAF_SIMPLICITY => Ok(tx::build_tapleaf_simplicity(&TAPLEAF_MIDSTATE, &a)),
        JET_BUILD_TAPBRANCH => Ok(tx::build_tapbranch(
            &TAPBRANCH_MIDSTATE,
            &a,
            &checked!(read_hash(cells, p)),
        )),
        JET_BUILD_TAPTWEAK => {
            tx::build_taptweak(&TAPTWEAK_MIDSTATE, &a, &checked!(read_hash(cells, p)))
        }
        JET_CALCULATE_ISSUANCE_ENTROPY => {
            let vout = checked!(read_u32(cells, p));
            let contract = checked!(read_hash(cells, p.wrapping_add(32)));
            Ok(calculate_issuance_entropy(&a, vout, &contract))
        }
        JET_CALCULATE_ASSET => Ok(identifier(&a, 0)),
        JET_CALCULATE_EXPLICIT_TOKEN => Ok(identifier(&a, 1)),
        JET_CALCULATE_CONFIDENTIAL_TOKEN => Ok(identifier(&a, 2)),
        _ => Err(JetError::Unsupported),
    }
}

fn write_pair(cells: &mut [u8], w: u32, n: u8) -> Result<(), JetError> {
    checked!(write_bit(cells, w, n >> 1u32));
    write_bit(cells, w.wrapping_add(1), n)
}

fn write_conf(cells: &mut [u8], w: u32, conf: Confidential) -> Result<(), JetError> {
    let body = match conf {
        Confidential::Explicit(x) => {
            checked!(write_bit(cells, w, 1));
            x
        }
        Confidential::Blinded(odd, x) => {
            checked!(write_pair(cells, w, odd as u8));
            x
        }
        // The asset arrow has no absent branch. C uses a zeroed point.
        Confidential::None => {
            checked!(write_pair(cells, w, 0));
            [0; 32]
        }
    };
    write_hash(cells, w.wrapping_add(2), &body)
}

fn write_amount(cells: &mut [u8], w: u32, amt: Amount) -> Result<(), JetError> {
    match amt {
        Amount::Explicit(n) => {
            checked!(write_bit(cells, w, 1));
            write_uint(cells, w.wrapping_add(194), 64, n)
        }
        Amount::Blinded(odd, x) => write_conf(cells, w, Confidential::Blinded(odd, x)),
        Amount::None => Err(JetError::Failed),
    }
}

fn write_value(cells: &mut [u8], w: u32, asset: Confidential, amt: Amount) -> Result<(), JetError> {
    checked!(write_conf(cells, w, asset));
    write_amount(cells, w.wrapping_add(258), amt)
}

fn write_issuance(id: u32, cells: &mut [u8], w: u32, x: &Issuance) -> Result<(), JetError> {
    match id {
        JET_ISSUANCE_ASSET_PROOF => return write_hash(cells, w, &x.asset_proof),
        JET_ISSUANCE_TOKEN_PROOF => return write_hash(cells, w, &x.token_proof),
        JET_ISSUANCE_HASH => return write_hash(cells, w, &issuance_hash(x)),
        _ => {}
    }
    let present = match id {
        JET_REISSUANCE_BLINDING | JET_REISSUANCE_ENTROPY => x.reissue,
        JET_NEW_ISSUANCE_CONTRACT => x.present && !x.reissue,
        _ => x.present,
    };
    if !present {
        return write_bit(cells, w, 0);
    }
    checked!(write_bit(cells, w, 1));
    let p = w.wrapping_add(1);
    match id {
        JET_ISSUANCE => write_bit(cells, p, x.reissue as u8),
        JET_ISSUANCE_ASSET => write_hash(cells, p, &x.asset_id),
        JET_ISSUANCE_TOKEN => write_hash(cells, p, &x.token_id),
        JET_ISSUANCE_ENTROPY => write_hash(cells, p, &x.entropy),
        JET_REISSUANCE_BLINDING => write_hash(cells, p, &x.nonce),
        JET_NEW_ISSUANCE_CONTRACT | JET_REISSUANCE_ENTROPY => write_hash(cells, p, &x.field),
        JET_ISSUANCE_ASSET_AMOUNT => write_amount(cells, p, x.asset),
        JET_ISSUANCE_TOKEN_AMOUNT => write_amount(cells, p, x.token),
        _ => Err(JetError::Unsupported),
    }
}

fn write_input(id: u32, cells: &mut [u8], w: u32, row: &ElementsInputView) -> Result<(), JetError> {
    let b = &row.base;
    match id {
        JET_INPUT_HASH => write_hash(cells, w, &input_hash(row)),
        JET_INPUT_UTXO_HASH => write_hash(cells, w, &input_utxo_hash(row)),
        JET_INPUT_PEGIN => tx::write_opt(cells, w, &row.pegin),
        JET_INPUT_PREV_OUTPOINT => {
            checked!(write_hash(cells, w, &b.prev_txid));
            write_u32(cells, w.wrapping_add(256), b.vout)
        }
        JET_INPUT_ASSET => write_conf(cells, w, row.asset),
        JET_INPUT_AMOUNT => write_value(cells, w, row.asset, row.amount),
        JET_INPUT_SCRIPT_HASH => write_hash(cells, w, &b.spent_script_hash),
        JET_INPUT_SEQUENCE => write_u32(cells, w, b.sequence),
        JET_INPUT_ANNEX_HASH => tx::write_opt(cells, w, &b.annex_hash),
        JET_INPUT_SCRIPT_SIG_HASH => write_hash(cells, w, &b.script_sig_hash),
        _ => write_issuance(id, cells, w, &row.issuance),
    }
}

// The outer option covers both an invalid output index and a script
// outside the null-data grammar. Only a missing opcode clears the inner tag.
fn write_datum(
    cells: &mut [u8],
    w: u32,
    o: &ElementsOutputView,
    data: &[Datum],
    j: usize,
) -> Result<(), JetError> {
    if !o.null_data {
        return write_bit(cells, w, 0);
    }
    checked!(write_bit(cells, w, 1));
    let ix = o.start.wrapping_add(j);
    if j >= o.count || ix >= data.len() {
        return write_bit(cells, w.wrapping_add(1), 0);
    }
    checked!(write_bit(cells, w.wrapping_add(1), 1));
    let d = data[ix];
    checked!(write_bit(cells, w.wrapping_add(2), (d.code >= 0x4f) as u8));
    if d.code < 0x4f {
        checked!(write_pair(cells, w.wrapping_add(3), d.code));
        return write_hash(cells, w.wrapping_add(5), &d.hash);
    }
    checked!(write_bit(
        cells,
        w.wrapping_add(256),
        (d.code >= 0x51) as u8
    ));
    if d.code < 0x51 {
        return write_bit(cells, w.wrapping_add(260), (d.code == 0x50) as u8);
    }
    let n = d.code.wrapping_sub(0x51);
    checked!(write_pair(cells, w.wrapping_add(257), n >> 2u32));
    write_pair(cells, w.wrapping_add(259), n)
}

fn write_output(id: u32, cells: &mut [u8], w: u32, o: &ElementsOutputView) -> Result<(), JetError> {
    match id {
        JET_OUTPUT_HASH => write_hash(cells, w, &output_hash(o)),
        JET_OUTPUT_ASSET => write_conf(cells, w, o.asset),
        JET_OUTPUT_AMOUNT => write_value(cells, w, o.asset, o.amount),
        JET_OUTPUT_NONCE => {
            if let Confidential::None = o.nonce {
                return write_bit(cells, w, 0);
            }
            checked!(write_bit(cells, w, 1));
            write_conf(cells, w.wrapping_add(1), o.nonce)
        }
        JET_OUTPUT_SCRIPT_HASH => write_hash(cells, w, &o.script),
        JET_OUTPUT_IS_FEE => {
            let fee = o.empty_script && explicit_asset(o.asset) && explicit_amount(o.amount);
            write_bit(cells, w, fee as u8)
        }
        JET_OUTPUT_SURJECTION_PROOF => write_hash(cells, w, &o.surjection),
        JET_OUTPUT_RANGE_PROOF => write_hash(cells, w, &o.range),
        _ => Err(JetError::Unsupported),
    }
}

fn indexed(
    id: u32,
    cells: &mut [u8],
    w: u32,
    run: &ElementsRun,
    i: usize,
    j: usize,
) -> Result<(), JetError> {
    let tx = &run.cache.tx;
    let p = w.wrapping_add(1);
    match id {
        JET_TAPPATH => {
            if i >= run.tap.path.len() {
                return write_bit(cells, w, 0);
            }
            checked!(write_bit(cells, w, 1));
            write_hash(cells, p, &run.tap.path[i])
        }
        JET_OUTPUT_HASH | JET_OUTPUT_ASSET..=JET_OUTPUT_RANGE_PROOF => {
            if i >= tx.outputs.len() {
                return write_bit(cells, w, 0);
            }
            let o = &tx.outputs[i];
            if id == JET_OUTPUT_NULL_DATUM {
                return write_datum(cells, w, o, tx.data, j);
            }
            checked!(write_bit(cells, w, 1));
            write_output(id, cells, p, o)
        }
        _ => {
            if i >= tx.inputs.len() {
                return write_bit(cells, w, 0);
            }
            checked!(write_bit(cells, w, 1));
            write_input(id, cells, p, &tx.inputs[i])
        }
    }
}

fn scalar(id: u32, cells: &mut [u8], w: u32, x: u32, run: &ElementsRun) -> Result<(), JetError> {
    let c = run.cache;
    let h = c.tx.header;
    let lock = h.lock_time;
    let f = c.inputs.is_final;
    match id {
        JET_CHECK_LOCK_HEIGHT => tx::check_lock_height(x, lock, f),
        JET_CHECK_LOCK_TIME => tx::check_lock_time(x, lock, f),
        JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DISTANCE => tx::check_lock(x, c.inputs.distance),
        JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DURATION => tx::check_lock(x, c.inputs.duration),
        JET_TX_LOCK_HEIGHT => write_u32(cells, w, tx::tx_lock_height(lock, f)),
        JET_TX_LOCK_TIME => write_u32(cells, w, tx::tx_lock_time(lock, f)),
        JET_BROKEN_DO_NOT_USE_TX_LOCK_DISTANCE => {
            write_uint(cells, w, 16, c.inputs.distance as u64)
        }
        JET_BROKEN_DO_NOT_USE_TX_LOCK_DURATION => {
            write_uint(cells, w, 16, c.inputs.duration as u64)
        }
        JET_TX_IS_FINAL => write_bit(cells, w, f as u8),
        JET_CURRENT_INDEX => write_u32(cells, w, run.ix),
        JET_NUM_INPUTS => write_u32(cells, w, c.tx.inputs.len() as u32),
        JET_NUM_OUTPUTS => write_u32(cells, w, c.tx.outputs.len() as u32),
        JET_LOCK_TIME => write_u32(cells, w, lock),
        JET_TAPLEAF_VERSION => write_uint(cells, w, 8, run.tap.leaf_version as u64),
        JET_VERSION => write_u32(cells, w, h.version),
        _ => Err(JetError::Unsupported),
    }
}

fn cached_hash(id: u32, run: &ElementsRun) -> Result<Hash, JetError> {
    let c = run.cache;
    Ok(match id {
        JET_SIG_ALL_HASH => run.sig_all_hash,
        JET_TX_HASH => c.tx_hash,
        JET_TAP_ENV_HASH => run.tap_cache.tap_env_hash,
        JET_OUTPUTS_HASH => c.outputs_hash,
        JET_INPUTS_HASH => c.inputs_hash,
        JET_ISSUANCES_HASH => c.issuances_hash,
        JET_INPUT_UTXOS_HASH => c.input_utxos_hash,
        JET_OUTPUT_AMOUNTS_HASH => c.outputs.amounts,
        JET_OUTPUT_SCRIPTS_HASH => c.outputs.scripts,
        JET_OUTPUT_NONCES_HASH => c.outputs.nonces,
        JET_OUTPUT_RANGE_PROOFS_HASH => c.outputs.ranges,
        JET_OUTPUT_SURJECTION_PROOFS_HASH => c.outputs.surjections,
        JET_INPUT_OUTPOINTS_HASH => c.inputs.outpoints,
        JET_INPUT_SEQUENCES_HASH => c.inputs.sequences,
        JET_INPUT_ANNEXES_HASH => c.inputs.annexes,
        JET_INPUT_SCRIPT_SIGS_HASH => c.inputs.script_sigs,
        JET_ISSUANCE_ASSET_AMOUNTS_HASH => c.issuances.assets,
        JET_ISSUANCE_TOKEN_AMOUNTS_HASH => c.issuances.tokens,
        JET_ISSUANCE_RANGE_PROOFS_HASH => c.issuances.proofs,
        JET_ISSUANCE_BLINDING_ENTROPY_HASH => c.issuances.blinding,
        JET_INPUT_AMOUNTS_HASH => c.inputs.amounts,
        JET_INPUT_SCRIPTS_HASH => c.inputs.scripts,
        JET_TAPLEAF_HASH => run.tap_cache.tapleaf_hash,
        JET_TAPPATH_HASH => run.tap_cache.tappath_hash,
        JET_LBTC_ASSET => LBTC_ASSET,
        JET_SCRIPT_CMR => run.tap.script_cmr,
        JET_INTERNAL_KEY => run.tap.internal_key,
        JET_GENESIS_BLOCK_HASH => run.genesis,
        JET_TRANSACTION_ID => c.tx.header.txid,
        _ => return Err(JetError::Unsupported),
    })
}

fn execute(
    id: u32,
    d: Extension,
    cells: &mut [u8],
    r: u32,
    w: u32,
    run: &ElementsRun,
) -> Result<(), JetError> {
    if in_group(id, JET_OUTPOINT_HASH, JET_NONCE_HASH) {
        return update_context(id, cells, r, w);
    }
    if id == JET_ANNEX_HASH {
        return tx::annex_hash(cells, r, w);
    }
    if in_group(id, JET_BUILD_TAPLEAF_SIMPLICITY, JET_BUILD_TAPTWEAK)
        || in_group(
            id,
            JET_CALCULATE_ISSUANCE_ENTROPY,
            JET_CALCULATE_CONFIDENTIAL_TOKEN,
        )
    {
        let h = checked!(build_hash(id, cells, r));
        return write_hash(cells, w, &h);
    }
    if id == JET_TOTAL_FEE {
        let key = checked!(read_hash(cells, r));
        return write_uint(
            cells,
            w,
            64,
            total_fee(run.cache.fees, run.cache.num_fees, &key),
        );
    }
    if in_group(id, JET_CURRENT_PEGIN, JET_CURRENT_ISSUANCE_TOKEN_PROOF) {
        let i = run.ix as usize;
        if i >= run.cache.tx.inputs.len() {
            return Err(JetError::Failed);
        }
        // The indexed chapter repeats the same fifteen fields in order.
        let field = id.wrapping_add(JET_INPUT_PEGIN - JET_CURRENT_PEGIN);
        return write_input(field, cells, w, &run.cache.tx.inputs[i]);
    }
    if in_group(
        id,
        JET_CHECK_LOCK_HEIGHT,
        JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DURATION,
    ) {
        let x = checked!(read_uint(cells, r, d.input));
        return scalar(id, cells, w, x as u32, run);
    }
    if in_group(id, JET_TX_LOCK_HEIGHT, JET_TX_IS_FINAL)
        || in_group(id, JET_CURRENT_INDEX, JET_LOCK_TIME)
        || id == JET_TAPLEAF_VERSION
        || id == JET_VERSION
    {
        return scalar(id, cells, w, 0, run);
    }
    if id == JET_OUTPUT_NULL_DATUM {
        let i = checked!(read_u32(cells, r));
        let j = checked!(read_u32(cells, r.wrapping_add(32)));
        return indexed(id, cells, w, run, i as usize, j as usize);
    }
    if d.input != 0 {
        let i = checked!(read_uint(cells, r, d.input));
        indexed(id, cells, w, run, i as usize, 0)
    } else {
        let h = checked!(cached_hash(id, run));
        write_hash(cells, w, &h)
    }
}

/// Check the exact Elements arrow and append its catalog commitment.
/// Unknown IDs and type mismatches return [`NodeError::InvalidType`] before any write.
#[allow(
    clippy::too_many_arguments,
    reason = "same flat arenas as node_push_jet"
)]
pub fn node_push_elements_jet(
    tys: &[TyEntry],
    tmrs: &[Hash],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    src_ty: u32,
    tgt_ty: u32,
    jet_id: u32,
) -> Result<u32, NodeError> {
    core::node_push_network_jet(
        tys,
        tmrs,
        ty_len,
        nodes,
        roots,
        node_len,
        src_ty,
        tgt_ty,
        jet_id,
        &EXTENSIONS,
        &ELEMENTS_JET_CMRS,
    )
}

pub(crate) fn extension(id: u32) -> Result<Extension, JetError> {
    catalog::extension_at(&EXTENSIONS, id)
}

pub fn elements_jet_in_bits(id: u32) -> Result<u32, JetError> {
    catalog::network_in_bits(&EXTENSIONS, id)
}

pub fn elements_jet_out_bits(id: u32) -> Result<u32, JetError> {
    catalog::network_out_bits(&EXTENSIONS, id)
}

/// Execute one Elements jet. Both ranges are checked before any writes.
/// Unused option payloads and CTX8 padding retain the previous cells.
pub fn exec_elements_jet(
    id: u32,
    cells: &mut [u8],
    r: u32,
    w: u32,
    run: &ElementsRun,
) -> Result<u32, JetError> {
    if id < core::CORE_JET_COUNT as u32 {
        return core::exec_core_jet(id, cells, r, w);
    }
    let d = match extension(id) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    if !range_fits(cells.len(), r, d.input) || !range_fits(cells.len(), w, d.output) {
        return Err(JetError::OutOfBounds);
    }
    match execute(id, d, cells, r, w, run) {
        Ok(()) => Ok(d.output),
        Err(e) => Err(e),
    }
}

#[cfg(test)]
mod tests;
