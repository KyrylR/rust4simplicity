// SPDX-License-Identifier: MIT OR Apache-2.0

//! Merkle roots for Simplicity types, commitments and redemption data.

pub mod amr;
pub mod cmr;
pub mod ihr;
pub mod tmr;

use std::fmt;

use simplicity_core::sha256;

use crate::{BitCollector, Value};

/// A type with a commitment Merkle root.
pub trait HasCmr {
    /// Return the commitment Merkle root.
    fn cmr(&self) -> cmr::Cmr;
}

/// The 512 bits of entropy committed to by a fail node.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct FailEntropy([u8; 64]);

impl FailEntropy {
    /// Entropy with every bit set to zero.
    pub const ZERO: Self = FailEntropy([0; 64]);

    /// Construct entropy from its raw bytes.
    pub const fn from_byte_array(data: [u8; 64]) -> Self {
        Self(data)
    }

    /// Extract the raw bytes from a [`FailEntropy`].
    pub const fn to_byte_array(self) -> [u8; 64] {
        self.0
    }

    pub(super) fn halves(&self) -> (&[u8; 32], &[u8; 32]) {
        let (halves, _) = self.0.as_chunks::<32>();
        (&halves[0], &halves[1])
    }
}

impl fmt::Display for FailEntropy {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Display::fmt(&hex::DisplayHex::as_hex(&self.0[..]), f)
    }
}

impl AsRef<[u8]> for FailEntropy {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

/// SHA-256 hash of a value's compact bit encoding, used in IHRs and AMRs.
fn compact_value(value: &Value) -> [u8; 32] {
    let (mut bytes, len) = value.iter_compact().collect_bits();
    if len.is_multiple_of(8) {
        return sha256::hash_bytes(&bytes);
    }

    // SHA-256 padding starts immediately after the last compact bit.
    // The length field excludes padding and the unselected arm.
    bytes[len / 8] |= 0x80 >> (len % 8);
    bytes.resize((bytes.len() + 8).next_multiple_of(64) - 8, 0);
    bytes.extend_from_slice(&(len as u64).to_be_bytes());

    let (blocks, _) = bytes.as_chunks::<64>();
    sha256::state_to_bytes(blocks.iter().fold(sha256::IV, sha256::compress))
}

// Const constructors expose the core IVs in the public byte representation.
const fn iv(words: [u32; 8]) -> [u8; 32] {
    let mut bytes = [0; 32];
    let (chunks, _) = bytes.as_chunks_mut::<4>();
    let mut i = 0;

    while i < words.len() {
        chunks[i] = words[i].to_be_bytes();
        i += 1;
    }

    bytes
}

macro_rules! impl_mr_type {
    {
        $(#[$attr:meta])*
        pub struct $wrapper:ident([u8; 32]) $(from [$($from:ty),*])?;
    } => {
        $(#[$attr])*
        #[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $wrapper([u8; 32]);

        impl AsRef<[u8]> for $wrapper {
            fn as_ref(&self) -> &[u8] { &self.0 }
        }

        impl std::fmt::Debug for $wrapper {
            fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                std::fmt::Display::fmt(&hex::DisplayHex::as_hex(self.as_ref()), f)
            }
        }
        impl_fmt_delegate!(Display => Debug for $wrapper);

        impl std::str::FromStr for $wrapper {
            type Err = hex::error::DecodeFixedLengthBytesError;

            fn from_str(s: &str) -> Result<Self, Self::Err> {
                hex::decode_to_array(s).map($wrapper)
            }
        }

        impl $wrapper {
            /// Converts the given byte array into a Merkle root.
            pub const fn from_byte_array(data: [u8; 32]) -> Self { Self(data) }

            /// Converts the Merkle root into a byte array.
            pub const fn to_byte_array(self) -> [u8; 32] { self.0 }

            /// Borrows the Merkle root as a byte array.
            pub const fn as_byte_array(&self) -> &[u8; 32] { &self.0 }
        }

        $($(impl From<$from> for $wrapper {
            fn from(v: $from) -> Self { Self(v.to_byte_array()) }
        })*)?

        impl_serde_string!($wrapper);
    };
}
use impl_mr_type;

macro_rules! impl_mr_ops {
    (iv: $($name:ident => $iv:ident),*) => {$(
        pub const fn $name() -> Self {
            Self(super::iv(simplicity_core::merkle::$iv))
        }
    )*};
    (un: $($name:ident => $hash:ident),*) => {$(
        pub fn $name(child: Self) -> Self {
            Self(simplicity_core::merkle::$hash(&child.0))
        }
    )*};
    (bin: $($name:ident => $hash:ident),*) => {$(
        pub fn $name(left: Self, right: Self) -> Self {
            Self(simplicity_core::merkle::$hash(&left.0, &right.0))
        }
    )*};
}
use impl_mr_ops;

macro_rules! impl_cmr_common {
    ($wrapper:ident) => {
        impl $wrapper {
            super::impl_mr_ops!(iv: iden => CMR_IDEN_IV, unit => CMR_UNIT_IV);
            super::impl_mr_ops!(un: injl => cmr_injl, injr => cmr_injr, take => cmr_take, drop => cmr_drop);
            super::impl_mr_ops!(bin: comp => cmr_comp, case => cmr_case, pair => cmr_pair);

            pub fn fail(entropy: super::FailEntropy) -> Self {
                let (a, b) = entropy.halves();
                Self(simplicity_core::merkle::cmr_fail(a, b))
            }

            pub fn jet(jet: &dyn crate::jet::Jet) -> Self {
                jet.cmr().into()
            }
        }
    };
}
use impl_cmr_common;

#[cfg(test)]
pub(super) fn check_ivs(prefix: &str, cases: &[([u32; 8], &str)]) {
    for &(iv, name) in cases {
        let tag = format!("Simplicity\x1f{prefix}{name}");
        assert_eq!(iv, sha256::bip340_tag(tag.as_bytes()));
    }
}

#[cfg(test)]
mod tests {
    use simplicity_core::merkle;

    use super::*;
    use crate::{
        Amr, BitIter, Imr,
        types::{Final, FinalArrow},
    };

    #[test]
    fn sparse_witness_uses_only_the_selected_tag() {
        let wide = Final::two_two_n(23).unwrap();
        let arrow = FinalArrow {
            source: Final::unit(),
            target: Final::sum(Final::unit(), wide.clone()),
        };
        let value = Value::left(Value::unit(), wide);
        let mut bits = BitIter::from(vec![0x40]);

        assert_eq!(
            Value::from_compact_bits(&mut bits, &arrow.target).unwrap(),
            value
        );
        assert_eq!(bits.next(), Some(true));

        let bit = Value::u1(0);
        assert_eq!(value.prune(bit.ty()), Some(bit.clone()));
        assert_eq!(value.prune(&Final::unit()), Some(Value::unit()));

        let digest = compact_value(&bit);
        let target = arrow.target.tmr();
        assert_eq!(
            Imr::witness(&arrow, &value).to_byte_array(),
            merkle::imr_witness(&digest, target.as_byte_array())
        );
        assert_eq!(
            Amr::witness(&arrow, &value).to_byte_array(),
            merkle::amr_witness(
                arrow.source.tmr().as_byte_array(),
                target.as_byte_array(),
                &digest
            )
        );
    }
}
