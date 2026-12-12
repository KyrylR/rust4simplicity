// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt;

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

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}

impl std::error::Error for Error {}
