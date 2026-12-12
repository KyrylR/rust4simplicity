// SPDX-License-Identifier: MIT OR Apache-2.0

//! # Function-like Expression Language
//! This language is similar to policy language in miniscript, but
//! whose target is Simplicity instead of Bitcoin Script.
//!
//! # Simplicity Script Policies
//!
//! Tools for representing simplicity programs as spending policies.
//! These may be compiled to Simplicity programs.
//!
//! The format represents public keys abstractly to allow wallets to replace
//! these with BIP32 paths, pay-to-contract instructions, etc.
//!

mod ast;
mod satisfy;
mod serialize;
pub mod sighash;

pub use ast::Policy;
pub use satisfy::{Preimage32, Satisfier, SatisfierError};

use bitcoin_miniscript::bitcoin::hashes::sha256;
use bitcoin_miniscript::{MiniscriptKey, ToPublicKey};
use elements::bitcoin::key::XOnlyPublicKey;
use std::fmt::{self, Debug, Display};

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
            Error::InvalidSequence => "Sequence does not encode relative locktime\n",
            Error::PublicKeyHash => "Public key hashes are not suppored\n",
            Error::Sha256d => "Sha256d is not supported\n",
            Error::Ripemd160 => "Ripemd160 is not supported\n",
            Error::Multisig => "Multisig is not supported\n",
            Error::Extensions => "Extensions are not supported\n",
            Error::CouldNotSatisfy => "Could not satisfy the given policy\n",
        })
    }
}

impl_fmt_delegate!(Display => Debug for Error);

impl std::error::Error for Error {}

/// Public key which can be converted to a hash type.
pub trait SimplicityKey: Clone + Eq + Ord + Debug + Display + std::hash::Hash {
    /// SHA 256 hash associated with this key, used in the sha256 fragment.
    type Sha256: Clone + Eq + Ord + Display + Debug + std::hash::Hash;
}

impl<Pk: MiniscriptKey> SimplicityKey for Pk {
    type Sha256 = <Pk as MiniscriptKey>::Sha256;
}

/// Public key which can be converted to a (x-only) public key which can be used in Simplicity.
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

/// Object which can translate one key type to another, including all associated hashes.
pub trait Translator<P, Q, E>
where
    P: SimplicityKey,
    Q: SimplicityKey,
{
    /// Translates public keys `P` → `Q`.
    fn pk(&mut self, pk: &P) -> Result<Q, E>;

    /// Translates SHA 256 hashes `P::Sha256` → `Q::Sha256`.
    fn sha256(&mut self, sha256: &P::Sha256) -> Result<Q::Sha256, E>;
}
