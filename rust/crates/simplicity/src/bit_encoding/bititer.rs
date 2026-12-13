// SPDX-License-Identifier: MIT OR Apache-2.0

//! Read Simplicity wire values from a byte iterator, most significant bit first.

use std::{
    collections::VecDeque,
    error, fmt,
    iter::{Copied, FusedIterator},
    slice,
};

use simplicity_core::codec::{self, BitReader, CodecError};

use crate::{Cmr, FailEntropy};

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

impl<'a> BitIter<Copied<slice::Iter<'a, u8>>> {
    /// Creates a new bitwise iterator over the bit range `[start, end)` of `sl`.
    pub fn byte_slice_window(sl: &'a [u8], start: usize, end: usize) -> Self {
        assert!(start <= end && end <= sl.len() * 8);

        let mut window = Self::from(&sl[start.div_ceil(8)..end.div_ceil(8)]);
        let offset = start % 8;
        if offset != 0 {
            window.cached_byte = sl[start / 8];
            window.read_bits = offset;
        }

        window.limit = Some(end - start);
        window
    }
}

impl<I: Iterator<Item = u8>> BitIter<I> {
    /// Creates a new bitwise iterator from a bytewise one.
    pub fn new(iter: I) -> Self {
        Self::from(iter)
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

        let pair = u16::from_be_bytes([cached, self.cached_byte]);
        Ok((pair >> (8 - self.read_bits)) as u8)
    }

    /// Reads a 256-bit CMR from the iterator.
    pub fn read_cmr(&mut self) -> Result<Cmr, EarlyEndOfStreamError> {
        self.read_array().map(Cmr::from_byte_array)
    }

    /// Read the 512 bits of entropy carried by a fail node.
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
                // The core decoder stops at 31 bits, but this API also accepts full-width u32 values.
                let mut probe = *r;
                if probe.read(buf, 1) == Ok(1) && codec::decode_natural(&mut probe, buf) == Ok(31) {
                    return probe.read(buf, 31).map(|v| v | (1 << 31));
                }
                codec::decode_natural(r, buf)
            })
            .map_err(|e| match e {
                CodecError::Eof => DecodeNaturalError::EndOfStream(EarlyEndOfStreamError),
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

    /// Return the number of bits read since the start of this iterator or window.
    pub fn n_total_read(&self) -> usize {
        self.total_read
    }

    /// Consumes the bit iterator, checking that no bytes remain and unread padding bits are zero.
    pub fn close(mut self) -> Result<(), CloseError> {
        let (masked_padding, n_bits) = match self.limit {
            Some(end) => {
                if let Ok(first_byte) = self.read_u8() {
                    return Err(CloseError::TrailingBytes { first_byte });
                }
                let remaining = end - self.total_read;
                let padding = self.fold(0u8, |acc, bit| (acc << 1) | u8::from(bit));
                (padding, remaining)
            }
            None => {
                if let Some(first_byte) = self.next_byte() {
                    return Err(CloseError::TrailingBytes { first_byte });
                }
                debug_assert!((1..=8).contains(&self.read_bits));
                let remaining = 8 - self.read_bits;
                (self.cached_byte & ((1 << remaining) - 1), remaining)
            }
        };

        match masked_padding {
            0 => Ok(()),
            _ => Err(CloseError::IllegalPadding {
                masked_padding,
                n_bits,
            }),
        }
    }

    /// Peek at a prefix for the slice-based codec, retaining unread bytes.
    pub(crate) fn prefix(&mut self, size: usize) -> (Vec<u8>, usize) {
        let need = size.saturating_sub(self.buffered.len());
        self.buffered.extend(self.iter.by_ref().take(need));

        let limit = self.limit.map(|end| end - self.total_read);
        let bytes = self.buffered.iter().take(size).copied();
        if self.read_bits == 8 && limit.is_none() {
            let bits = bytes.len() * 8;
            return (bytes.collect(), bits);
        }

        BitIter {
            iter: bytes,
            cached_byte: self.cached_byte,
            read_bits: self.read_bits,
            limit,
            total_read: 0,
            buffered: VecDeque::new(),
        }
        .take(size * 8)
        .collect_bits()
    }

    // Right-align each prefix so the core cursor sees exactly the available bits.
    pub(crate) fn read_code(
        &mut self,
        decode: impl Fn(&mut BitReader, &[u8]) -> Result<u32, CodecError>,
    ) -> Result<u32, CodecError> {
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

    fn next_byte(&mut self) -> Option<u8> {
        self.buffered.pop_front().or_else(|| self.iter.next())
    }

    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], EarlyEndOfStreamError> {
        let mut ret = [0; N];
        for byte in &mut ret {
            *byte = self.read_u8()?;
        }
        Ok(ret)
    }
}

impl From<Vec<u8>> for BitIter<std::vec::IntoIter<u8>> {
    fn from(v: Vec<u8>) -> Self {
        Self::from(v.into_iter())
    }
}

impl<'a> From<&'a [u8]> for BitIter<Copied<slice::Iter<'a, u8>>> {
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
        Some(self.cached_byte & (1 << (8 - self.read_bits)) != 0)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        if let Some(limit) = self.limit {
            let remaining = limit - self.total_read;
            return (remaining, Some(remaining));
        }

        let (lo, hi) = self.iter.size_hint();
        let bits = |bytes: usize| {
            let total = bytes.saturating_add(self.buffered.len());
            total.saturating_mul(8).saturating_add(8 - self.read_bits)
        };
        (bits(lo), hi.map(bits))
    }
}

impl<I: FusedIterator<Item = u8>> FusedIterator for BitIter<I> {}

impl<I: ExactSizeIterator<Item = u8>> ExactSizeIterator for BitIter<I> {}

/// Pack bits into bytes, most significant bit first.
pub trait BitCollector: Sized {
    /// Return the zero-padded bytes and the bit length before padding.
    fn collect_bits(self) -> (Vec<u8>, usize);

    /// Collect whole bytes, rejecting an incomplete final byte.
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

/// The bitstream ended before the requested value was complete.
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
    /// A backreference points before the start of the program.
    BadIndex {
        /// The number we read.
        got: usize,
        /// The maximum value.
        max: usize,
    },
    /// Ran out of bits to read.
    EndOfStream(EarlyEndOfStreamError),
    /// The number exceeds the encoding range or the requested integer type.
    Overflow,
}

impl fmt::Display for DecodeNaturalError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::BadIndex { got, max } => {
                write!(
                    f,
                    "backreference {got} exceeds current program length {max}"
                )
            }
            Self::EndOfStream(e) => e.fmt(f),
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

/// Closing the iterator revealed trailing data or nonzero padding.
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn close_checks_only_the_remaining_bits() {
        let bytes = [0xab, 0xcd];
        let mut stream = BitIter::from(bytes.as_slice());

        assert_eq!(stream.read_u8(), Ok(0xab));
        assert_eq!(stream.read_u2(), Ok(u2::_3));

        let window = BitIter::byte_slice_window(&bytes, 10, 16);
        let padding = Err(CloseError::IllegalPadding {
            masked_padding: 0x0d,
            n_bits: 6,
        });

        assert_eq!(stream.close(), padding);
        assert_eq!(window.close(), padding);
        assert_eq!(BitIter::byte_slice_window(&bytes, 10, 12).close(), Ok(()));
        assert_eq!(
            BitIter::byte_slice_window(&bytes, 4, 12).close(),
            Err(CloseError::TrailingBytes { first_byte: 0xbc })
        );
    }

    #[test]
    fn bititer_reads_and_windows() {
        let mut e = BitIter::from([].as_slice());
        assert_eq!(
            (e.len(), e.next(), e.next(), e.n_total_read()),
            (0, None, None, 0)
        );
        assert!(e.read_bit().is_err() && e.read_u2().is_err() && e.read_u8().is_err());
        assert_eq!(e.read_cmr(), Err(EarlyEndOfStreamError));

        let mut one = BitIter::from([0x80].as_slice());
        assert_eq!((one.len(), one.read_bit(), one.len()), (8, Ok(true), 7));
        assert_eq!(
            (one.read_bit(), one.len(), one.n_total_read()),
            (Ok(false), 6, 2)
        );
        assert_eq!(one.read_u8(), Err(EarlyEndOfStreamError));

        let mut bits = BitIter::from([0x0f, 0xaa].as_slice());
        let pat = 0x0faau16;
        for i in 0..16 {
            let b = (pat >> (15 - i)) & 1 != 0;
            assert_eq!((bits.len(), bits.next()), (16 - i, Some(b)));
        }
        assert_eq!((bits.len(), bits.next(), bits.len()), (0, None, 0));

        let mut by = BitIter::from([0x0f, 0xaa].as_slice());
        assert_eq!(
            (by.read_u8(), by.read_u8(), by.next()),
            (Ok(0x0f), Ok(0xaa), None)
        );

        let mut reg = BitIter::from([0x34, 0x90].as_slice());
        assert_eq!(
            (reg.read_u2(), reg.read_u2(), reg.next()),
            (Ok(u2::_0), Ok(u2::_3), Some(false))
        );
        assert_eq!(
            (reg.read_u2(), reg.read_u2(), reg.n_total_read()),
            (Ok(u2::_2), Ok(u2::_1), 9)
        );

        let data = [0x12, 0x23, 0x34];
        for (start, end, bytes, rem) in [
            (0, 24, [0x12, 0x23, 0x34].as_slice(), 0),
            (8, 16, &[0x23], 0),
            (4, 20, &[0x22, 0x33], 0),
            (1, 24, &[0x24, 0x46], 7),
            (7, 24, &[0x11, 0x9a], 1),
        ] {
            let mut w = BitIter::byte_slice_window(&data, start, end);
            assert_eq!(w.len(), end - start);

            for (i, &b) in bytes.iter().enumerate() {
                assert_eq!(w.read_u8(), Ok(b));
                let read = (i + 1) * 8;
                assert_eq!((w.n_total_read(), w.len()), (read, end - start - read));
            }

            assert_eq!((w.read_u8(), w.len()), (Err(EarlyEndOfStreamError), rem));
        }

        let ones = [0xff; 3];
        for start in 0..=8 {
            for len in 0..=16 {
                let mut w = BitIter::byte_slice_window(&ones, start, start + len);
                assert_eq!((w.len(), w.prefix(3).1, w.clone().count()), (len, len, len));

                for _ in 0..len / 8 {
                    assert_eq!(w.read_u8(), Ok(0xff));
                }

                assert!(w.read_u8().is_err());
                assert_eq!(
                    (w.by_ref().count(), w.next(), w.close()),
                    (len % 8, None, Ok(()))
                );
            }
        }
    }
}
