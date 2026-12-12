// SPDX-License-Identifier: MIT OR Apache-2.0

//! Bit Iterator functionality
//!
//! Wraps a bytewise iterator to yield big-endian bits (MSB first) with helpers
//! for reading Simplicity wire primitives.

use crate::{Cmr, FailEntropy};
use std::collections::VecDeque;
use std::{error, fmt};

/// Attempted to read from a bit iterator, but there was no more data.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EarlyEndOfStreamError;

impl fmt::Display for EarlyEndOfStreamError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("bitstream ended early")
    }
}

impl error::Error for EarlyEndOfStreamError {}

/// Failed to decode a natural number from a bitstream.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DecodeNaturalError {
    /// Natural was a backreference pointing past the beginning of the program.
    BadIndex {
        /// The number we read.
        got: usize,
        /// The maximum value.
        max: usize,
    },
    /// Ran out of bits to read.
    EndOfStream(EarlyEndOfStreamError),
    /// Read a natural that exceeded the maximum value (2^31).
    Overflow,
}

impl fmt::Display for DecodeNaturalError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            Self::BadIndex { got, max } => {
                write!(
                    f,
                    "backreference {got} exceeds current program length {max}"
                )
            }
            Self::EndOfStream(ref e) => e.fmt(f),
            Self::Overflow => f.write_str("encoded number exceeded 31 bits"),
        }
    }
}

impl error::Error for DecodeNaturalError {
    fn source(&self) -> Option<&(dyn error::Error + 'static)> {
        match self {
            Self::EndOfStream(e) => Some(e),
            _ => None,
        }
    }
}

/// Closed out a bit iterator and there was remaining data.
#[derive(Copy, Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub enum CloseError {
    /// The underlying byte iterator still yielded data.
    TrailingBytes {
        /// The first unused byte from the iterator.
        first_byte: u8,
    },
    /// Non-zero padding bits remained in the final byte.
    IllegalPadding { masked_padding: u8, n_bits: usize },
}

impl fmt::Display for CloseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::TrailingBytes { first_byte } => {
                write!(f, "bitstream had trailing bytes 0x{first_byte:02x}...")
            }
            Self::IllegalPadding {
                masked_padding,
                n_bits,
            } => write!(
                f,
                "bitstream had {n_bits} bits in its last byte 0x{masked_padding:02x}, not all zero"
            ),
        }
    }
}

impl error::Error for CloseError {}

/// Two-bit type used during decoding.
#[derive(Copy, Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
#[allow(non_camel_case_types)]
pub enum u2 {
    _0,
    _1,
    _2,
    _3,
}

impl From<u2> for u8 {
    fn from(s: u2) -> u8 {
        s as u8
    }
}

/// Bitwise iterator wrapping a bytewise iterator (big-endian, MSB first).
#[derive(Debug, Clone)]
pub struct BitIter<I: Iterator<Item = u8>> {
    iter: I,
    buffered: VecDeque<u8>,
    cached_byte: u8,
    read_bits: usize,
    total_read: usize,
    limit: Option<usize>,
}

impl From<Vec<u8>> for BitIter<std::vec::IntoIter<u8>> {
    fn from(v: Vec<u8>) -> Self {
        Self::from(v.into_iter())
    }
}

impl<'a> From<&'a [u8]> for BitIter<std::iter::Copied<std::slice::Iter<'a, u8>>> {
    fn from(sl: &'a [u8]) -> Self {
        Self::from(sl.iter().copied())
    }
}

impl<I: Iterator<Item = u8>> From<I> for BitIter<I> {
    fn from(iter: I) -> Self {
        BitIter {
            iter,
            buffered: VecDeque::new(),
            cached_byte: 0,
            read_bits: 8,
            total_read: 0,
            limit: None,
        }
    }
}

impl<I: Iterator<Item = u8>> Iterator for BitIter<I> {
    type Item = bool;

    fn next(&mut self) -> Option<bool> {
        if self.limit == Some(self.total_read) {
            return None;
        }
        if self.read_bits == 8 {
            self.cached_byte = self.next_byte()?;
            self.read_bits = 0;
        }
        self.read_bits += 1;
        self.total_read += 1;
        Some(self.cached_byte & (1 << (8 - self.read_bits as u8)) != 0)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lo, hi) = self.iter.size_hint();
        let adj = |n: usize| {
            (8 - self.read_bits)
                .saturating_add(n.saturating_add(self.buffered.len()).saturating_mul(8))
        };
        if let Some(limit) = self.limit {
            let left = limit - self.total_read;
            return (left, Some(left));
        }
        (adj(lo), hi.map(adj))
    }
}

impl<I: Iterator<Item = u8> + core::iter::FusedIterator> core::iter::FusedIterator for BitIter<I> {}

impl<I: Iterator<Item = u8> + core::iter::ExactSizeIterator> core::iter::ExactSizeIterator
    for BitIter<I>
{
}

impl<'a> BitIter<std::iter::Copied<std::slice::Iter<'a, u8>>> {
    /// Creates a new bitwise iterator over the bit range `[start, end)` of `sl`.
    pub fn byte_slice_window(sl: &'a [u8], start: usize, end: usize) -> Self {
        assert!(start <= end && end <= sl.len() * 8);
        let mut iter = BitIter::from(&sl[start / 8..end.div_ceil(8)]);
        if let Some(skip) = (start % 8).checked_sub(1) {
            iter.nth(skip);
            iter.total_read = 0;
        }
        iter.limit = Some(end - start);
        iter
    }
}

impl<I: Iterator<Item = u8>> BitIter<I> {
    fn next_byte(&mut self) -> Option<u8> {
        self.buffered.pop_front().or_else(|| self.iter.next())
    }

    /// Creates a new bitwise iterator from a bytewise one.
    pub fn new(iter: I) -> Self {
        Self::from(iter)
    }

    /// Peek at a prefix for the slice-based codec, retaining unread bytes.
    pub(crate) fn prefix(&mut self, size: usize) -> (Vec<u8>, usize) {
        let need = size.saturating_sub(self.buffered.len());
        self.buffered.extend(self.iter.by_ref().take(need));
        let limit = self.limit.map(|end| end - self.total_read);
        if self.read_bits == 8 && limit.is_none() {
            let n = self.buffered.len().min(size);
            (self.buffered.iter().take(n).copied().collect(), n * 8)
        } else {
            BitIter {
                iter: self.buffered.iter().take(size).copied(),
                cached_byte: self.cached_byte,
                read_bits: self.read_bits,
                total_read: 0,
                limit,
                buffered: VecDeque::new(),
            }
            .take(size * 8)
            .collect_bits()
        }
    }

    /// Reads a single bit from the iterator.
    pub fn read_bit(&mut self) -> Result<bool, EarlyEndOfStreamError> {
        self.next().ok_or(EarlyEndOfStreamError)
    }

    /// Reads two bits from the iterator.
    pub fn read_u2(&mut self) -> Result<u2, EarlyEndOfStreamError> {
        Ok(match (self.read_bit()?, self.read_bit()?) {
            (false, false) => u2::_0,
            (false, true) => u2::_1,
            (true, false) => u2::_2,
            (true, true) => u2::_3,
        })
    }

    /// Reads a byte from the iterator.
    pub fn read_u8(&mut self) -> Result<u8, EarlyEndOfStreamError> {
        if self.limit.is_some_and(|n| n - self.total_read < 8) {
            return Err(EarlyEndOfStreamError);
        }
        debug_assert!(self.read_bits > 0);
        let cached = self.cached_byte;
        self.cached_byte = self.next_byte().ok_or(EarlyEndOfStreamError)?;
        self.total_read += 8;
        Ok(cached.checked_shl(self.read_bits as u32).unwrap_or(0)
            + (self.cached_byte >> (8 - self.read_bits)))
    }

    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], EarlyEndOfStreamError> {
        let mut ret = [0; N];
        for byte in &mut ret {
            *byte = self.read_u8()?;
        }
        Ok(ret)
    }

    /// Reads a 256-bit CMR from the iterator.
    pub fn read_cmr(&mut self) -> Result<Cmr, EarlyEndOfStreamError> {
        self.read_array().map(Cmr::from_byte_array)
    }

    /// Reads a 512-bit fail-combinator entropy from the iterator.
    pub fn read_fail_entropy(&mut self) -> Result<FailEntropy, EarlyEndOfStreamError> {
        self.read_array().map(FailEntropy::from_byte_array)
    }

    /// Decode a natural number from bits, optionally rejecting values above `bound`.
    pub fn read_natural<N>(&mut self, bound: Option<N>) -> Result<N, DecodeNaturalError>
    where
        N: TryFrom<u32> + PartialOrd,
        u32: TryFrom<N>,
        usize: TryFrom<N>,
    {
        let n = self
            .read_code(|r, buf| {
                use simplicity_core::codec;
                let mut probe = *r;
                if probe.read(buf, 1) == Ok(1) && codec::decode_natural(&mut probe, buf) == Ok(31) {
                    return probe.read(buf, 31).map(|v| v | (1 << 31));
                }
                codec::decode_natural(r, buf)
            })
            .map_err(|e| match e {
                simplicity_core::codec::CodecError::Eof => {
                    DecodeNaturalError::EndOfStream(EarlyEndOfStreamError)
                }
                _ => DecodeNaturalError::Overflow,
            })?;
        let ret = N::try_from(n).map_err(|_| DecodeNaturalError::Overflow)?;
        if let Some(bound) = bound
            && ret > bound
        {
            return Err(DecodeNaturalError::BadIndex {
                got: n as usize,
                max: bound.try_into().unwrap_or(usize::MAX),
            });
        }
        Ok(ret)
    }

    // Right-align each prefix so the core cursor sees exactly the available bits.
    pub(crate) fn read_code(
        &mut self,
        decode: impl Fn(
            &mut simplicity_core::codec::BitReader,
            &[u8],
        ) -> Result<u32, simplicity_core::codec::CodecError>,
    ) -> Result<u32, simplicity_core::codec::CodecError> {
        use simplicity_core::codec::{BitReader, CodecError};
        let mut prefix = 0u64;
        for start in (0..64).rev() {
            prefix = (prefix << 1) | u64::from(self.next().ok_or(CodecError::Eof)?);
            match decode(&mut BitReader::new(start), &prefix.to_be_bytes()) {
                Err(CodecError::Eof) => continue,
                result => return result,
            }
        }
        Err(CodecError::Range)
    }

    /// Accessor for the total number of bits read from this iterator.
    pub fn n_total_read(&self) -> usize {
        self.total_read
    }

    /// Consumes the bit iterator, checking that no bytes remain and unread padding bits are zero.
    pub fn close(mut self) -> Result<(), CloseError> {
        if let Some(end) = self.limit {
            if let Ok(first_byte) = self.read_u8() {
                return Err(CloseError::TrailingBytes { first_byte });
            }
            let n_bits = end - self.total_read;
            let masked_padding = self.fold(0u8, |a, b| (a << 1) | u8::from(b));
            return if masked_padding == 0 {
                Ok(())
            } else {
                Err(CloseError::IllegalPadding {
                    masked_padding,
                    n_bits,
                })
            };
        }
        if let Some(first_byte) = self.next_byte() {
            return Err(CloseError::TrailingBytes { first_byte });
        }
        debug_assert!((1..=8).contains(&self.read_bits));
        let n_bits = 8 - self.read_bits;
        let masked_padding = self.cached_byte & ((1u8 << n_bits) - 1);
        if masked_padding != 0 {
            Err(CloseError::IllegalPadding {
                masked_padding,
                n_bits,
            })
        } else {
            Ok(())
        }
    }
}

/// Functionality for Boolean iterators to collect their bits or bytes.
pub trait BitCollector: Sized {
    /// Collect the bits of the iterator into a byte vector and a bit length.
    fn collect_bits(self) -> (Vec<u8>, usize);

    /// Try to collect the bits of the iterator into a byte vector (requires multiple of 8 bits).
    fn try_collect_bytes(self) -> Result<Vec<u8>, &'static str> {
        let (bytes, bit_length) = self.collect_bits();
        if bit_length.is_multiple_of(8) {
            Ok(bytes)
        } else {
            Err("Number of collected bits is not divisible by 8")
        }
    }
}

impl<I: Iterator<Item = bool>> BitCollector for I {
    fn collect_bits(self) -> (Vec<u8>, usize) {
        let (mut bytes, mut byte, mut bits) = (Vec::new(), 0u8, 0usize);
        for bit in self {
            byte = (byte << 1) | u8::from(bit);
            bits += 1;
            if bits.is_multiple_of(8) {
                bytes.push(byte);
                byte = 0;
            }
        }
        if !bits.is_multiple_of(8) {
            bytes.push(byte << (8 - bits % 8));
        }
        (bytes, bits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn window_ends_before_trailing_bits() {
        let bytes = [0xff, 0xff, 0xff];
        for start in 0..=8 {
            for len in 0..=16 {
                let mut w = BitIter::byte_slice_window(&bytes, start, start + len);
                assert_eq!(w.len(), len);
                assert_eq!(w.prefix(3).1, len);
                assert_eq!(w.clone().count(), len);
                for _ in 0..len / 8 {
                    assert_eq!(w.read_u8(), Ok(0xff));
                }
                assert!(w.read_u8().is_err());
                assert_eq!(w.by_ref().count(), len % 8);
                assert_eq!(w.next(), None);
                assert_eq!(w.close(), Ok(()));
            }
        }
    }

    #[test]
    fn empty_iter() {
        let mut iter = BitIter::from([].iter().cloned());
        assert_eq!(iter.len(), 0);
        assert!(iter.next().is_none());
        assert!(iter.next().is_none());
        assert_eq!(iter.read_bit(), Err(EarlyEndOfStreamError));
        assert_eq!(iter.read_u2(), Err(EarlyEndOfStreamError));
        assert_eq!(iter.read_u8(), Err(EarlyEndOfStreamError));
        assert_eq!(iter.read_cmr(), Err(EarlyEndOfStreamError));
        assert_eq!(iter.n_total_read(), 0);
    }

    #[test]
    fn one_bit_iter() {
        let mut iter = BitIter::from([0x80].iter().cloned());
        assert_eq!(iter.len(), 8);
        assert_eq!(iter.read_bit(), Ok(true));
        assert_eq!(iter.len(), 7);
        assert_eq!(iter.read_bit(), Ok(false));
        assert_eq!(iter.len(), 6);
        assert_eq!(iter.read_u8(), Err(EarlyEndOfStreamError));
        assert_eq!(iter.n_total_read(), 2);
    }

    #[test]
    fn bit_by_bit() {
        let mut iter = BitIter::from([0x0f, 0xaa].iter().cloned());
        assert_eq!(iter.len(), 16);
        for _ in 0..4 {
            assert_eq!(iter.next(), Some(false));
        }
        assert_eq!(iter.len(), 12);
        for _ in 0..4 {
            assert_eq!(iter.next(), Some(true));
        }
        assert_eq!(iter.len(), 8);
        for _ in 0..4 {
            assert_eq!(iter.next(), Some(true));
            assert_eq!(iter.next(), Some(false));
        }
        assert_eq!(iter.len(), 0);
        assert_eq!(iter.next(), None);
        assert_eq!(iter.len(), 0);
    }

    #[test]
    fn byte_by_byte() {
        let mut iter = BitIter::from([0x0f, 0xaa].iter().cloned());
        assert_eq!(iter.read_u8(), Ok(0x0f));
        assert_eq!(iter.read_u8(), Ok(0xaa));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn regression_1() {
        let mut iter = BitIter::from([0x34, 0x90].iter().cloned());
        assert_eq!(iter.read_u2(), Ok(u2::_0)); // 0011
        assert_eq!(iter.read_u2(), Ok(u2::_3)); // 0011
        assert_eq!(iter.next(), Some(false)); // 0
        assert_eq!(iter.read_u2(), Ok(u2::_2)); // 10
        assert_eq!(iter.read_u2(), Ok(u2::_1)); // 01
        assert_eq!(iter.n_total_read(), 9);
    }

    #[test]
    fn byte_slice_window() {
        let data = [0x12, 0x23, 0x34];

        let mut full = BitIter::byte_slice_window(&data, 0, 24);
        assert_eq!(full.len(), 24);
        assert_eq!(full.read_u8(), Ok(0x12));
        assert_eq!(full.len(), 16);
        assert_eq!(full.n_total_read(), 8);
        assert_eq!(full.read_u8(), Ok(0x23));
        assert_eq!(full.n_total_read(), 16);
        assert_eq!(full.read_u8(), Ok(0x34));
        assert_eq!(full.n_total_read(), 24);
        assert_eq!(full.read_u8(), Err(EarlyEndOfStreamError));

        let mut mid = BitIter::byte_slice_window(&data, 8, 16);
        assert_eq!(mid.len(), 8);
        assert_eq!(mid.read_u8(), Ok(0x23));
        assert_eq!(mid.len(), 0);
        assert_eq!(mid.read_u8(), Err(EarlyEndOfStreamError));

        let mut offs = BitIter::byte_slice_window(&data, 4, 20);
        assert_eq!(offs.read_u8(), Ok(0x22));
        assert_eq!(offs.read_u8(), Ok(0x33));
        assert_eq!(offs.read_u8(), Err(EarlyEndOfStreamError));

        let mut shift1 = BitIter::byte_slice_window(&data, 1, 24);
        assert_eq!(shift1.len(), 23);
        assert_eq!(shift1.read_u8(), Ok(0x24));
        assert_eq!(shift1.len(), 15);
        assert_eq!(shift1.read_u8(), Ok(0x46));
        assert_eq!(shift1.len(), 7);
        assert_eq!(shift1.read_u8(), Err(EarlyEndOfStreamError));
        assert_eq!(shift1.len(), 7);

        let mut shift7 = BitIter::byte_slice_window(&data, 7, 24);
        assert_eq!(shift7.len(), 17);
        assert_eq!(shift7.read_u8(), Ok(0x11));
        assert_eq!(shift7.len(), 9);
        assert_eq!(shift7.read_u8(), Ok(0x9a));
        assert_eq!(shift7.len(), 1);
        assert_eq!(shift7.read_u8(), Err(EarlyEndOfStreamError));
        assert_eq!(shift7.len(), 1);
    }
}
