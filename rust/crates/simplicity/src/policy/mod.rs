// SPDX-License-Identifier: MIT OR Apache-2.0

//! Compile Miniscript-style spending policies to Simplicity programs.
//!
//! A [`Policy`] can use abstract keys such as derivation paths until a wallet translates them into concrete keys.

mod ast;
mod satisfy;
mod serialize;
pub mod sighash;

use std::fmt::{self, Debug, Display};
use std::hash::Hash;

use bitcoin_miniscript::bitcoin::hashes::sha256;
use bitcoin_miniscript::{MiniscriptKey, ToPublicKey};
use elements::bitcoin::key::XOnlyPublicKey;

pub use self::ast::Policy;
pub use self::satisfy::{Preimage32, Satisfier, SatisfierError};

/// A spending condition is unsupported or cannot be satisfied.
pub enum Error {
    InvalidSequence,
    PublicKeyHash,
    Sha256d,
    Ripemd160,
    Multisig,
    Extensions,
    CouldNotSatisfy,
}

impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidSequence => "Sequence does not encode relative locktime\n",
            Self::PublicKeyHash => "Public key hashes are not supported\n",
            Self::Sha256d => "Sha256d is not supported\n",
            Self::Ripemd160 => "Ripemd160 is not supported\n",
            Self::Multisig => "Multisig is not supported\n",
            Self::Extensions => "Extensions are not supported\n",
            Self::CouldNotSatisfy => "Could not satisfy the given policy\n",
        })
    }
}

impl_fmt_delegate!(Display => Debug for Error);

impl std::error::Error for Error {}

/// A policy key and its associated hash type.
pub trait SimplicityKey: Clone + Eq + Ord + Debug + Display + Hash {
    /// The hash type used by SHA-256 conditions.
    type Sha256: Clone + Eq + Ord + Display + Debug + Hash;
}

impl<Pk: MiniscriptKey> SimplicityKey for Pk {
    type Sha256 = <Pk as MiniscriptKey>::Sha256;
}

/// A policy key that can be compiled into a Simplicity program.
pub trait ToXOnlyPubkey: SimplicityKey {
    /// Convert the key to an x-only public key.
    fn to_x_only_pubkey(&self) -> XOnlyPublicKey;

    /// Convert the generic associated [`SimplicityKey::Sha256`] to [`sha256::Hash`].
    fn to_sha256(hash: &Self::Sha256) -> sha256::Hash;
}

impl<Pk: ToPublicKey> ToXOnlyPubkey for Pk {
    fn to_x_only_pubkey(&self) -> XOnlyPublicKey {
        <Pk as ToPublicKey>::to_x_only_pubkey(self)
    }

    fn to_sha256(hash: &Self::Sha256) -> sha256::Hash {
        <Pk as ToPublicKey>::to_sha256(hash)
    }
}

/// Translate a policy between key and hash representations.
pub trait Translator<P, Q, E>
where
    P: SimplicityKey,
    Q: SimplicityKey,
{
    /// Translate a public key.
    fn pk(&mut self, pk: &P) -> Result<Q, E>;

    /// Translate a SHA-256 hash.
    fn sha256(&mut self, sha256: &P::Sha256) -> Result<Q::Sha256, E>;
}

#[cfg(test)]
mod test_utils {
    use super::{Policy, XOnlyPublicKey};

    pub(super) type P = Policy<XOnlyPublicKey>;

    pub(super) fn and(left: P, right: P) -> P {
        P::And {
            left: left.into(),
            right: right.into(),
        }
    }

    pub(super) fn or(left: P, right: P) -> P {
        P::Or {
            left: left.into(),
            right: right.into(),
        }
    }
}
