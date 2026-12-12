// SPDX-License-Identifier: MIT OR Apache-2.0

//! # Simplicity values
//!
//! Simplicity processes data in terms of [`Value`]s,
//! i.e., inputs, intermediate results and outputs.

use crate::dag::Dag;
use crate::types::Final;
use crate::{BitCollector, BitIter, EarlyEndOfStreamError};

use hashes::sha256;
use simplicity_core::bit_machine as machine;

use core::{cmp, fmt, iter};
use std::hash::Hash;
use std::sync::Arc;

/// A Simplicity value.
#[derive(Clone)]
pub struct Value {
    /// Padded bit-encoded data, MSB-first (e.g. right(unit) is 0x80).
    inner: Arc<[u8]>,
    /// Bit offset at which the value starts inside `inner`.
    bit_offset: usize,
    /// The Simplicity type of the value.
    ty: Arc<Final>,
}

/// Reference to a value, or to a sub-value of a value.
#[derive(Debug, Clone, Copy)]
pub struct ValueRef<'v> {
    inner: &'v Arc<[u8]>,
    bit_offset: usize,
    ty: &'v Arc<Final>,
}

impl_ord_by!(
    Value,
    |a, b| eq: a.ty == b.ty && a.raw_byte_iter().eq(b.raw_byte_iter()),
    cmp: a.ty.cmp(&b.ty).then_with(|| a.raw_byte_iter().cmp(b.raw_byte_iter())),
    hash: |s, h| {
        b"Simplicity\x1fValue".hash(h);
        s.ty.hash(h);
        for val in s.raw_byte_iter() {
            val.hash(h);
        }
    }
);

impl_dag_like!(impl [] ValueRef<'_> => Self {
    self => self;
    if let Some((l, r)) = self.as_product() {
        Dag::Binary(l, r)
    } else if let Some(c) = self.as_left().or_else(|| self.as_right()) {
        Dag::Unary(c)
    } else {
        assert!(self.ty.is_unit());
        Dag::Nullary
    }
});

impl<'v> ValueRef<'v> {
    fn sub(&self, delta: usize, ty: &'v Arc<Final>) -> Self {
        Self {
            inner: self.inner,
            bit_offset: self.bit_offset + delta,
            ty,
        }
    }

    /// Check if the value is a unit.
    pub fn is_unit(&self) -> bool {
        self.ty.is_unit()
    }

    fn first_bit(&self) -> Option<bool> {
        let mask = 0x80 >> (self.bit_offset % 8);
        self.inner.get(self.bit_offset / 8).map(|x| x & mask != 0)
    }

    fn as_sum(&self, right: bool) -> Option<Self> {
        let (lty, rty) = (self.first_bit() == Some(right)).then(|| self.ty.as_sum())??;
        let ty = if right { rty } else { lty };
        let delta = 1 + cmp::max(lty.bit_width(), rty.bit_width()) - ty.bit_width();
        Some(self.sub(delta, ty))
    }

    /// Access the inner value of a left sum value.
    pub fn as_left(&self) -> Option<Self> {
        self.as_sum(false)
    }

    /// Access the inner value of a right sum value.
    pub fn as_right(&self) -> Option<Self> {
        self.as_sum(true)
    }

    /// Access the inner values of a product value.
    pub fn as_product(&self) -> Option<(Self, Self)> {
        let (lty, rty) = self.ty.as_product()?;
        Some((self.sub(0, lty), self.sub(lty.bit_width(), rty)))
    }

    /// Convert the reference back to a value.
    pub fn to_value(&self) -> Value {
        Value::raw(Arc::clone(self.inner), self.bit_offset, Arc::clone(self.ty))
    }

    /// Try to convert the value into a word.
    pub fn to_word(&self) -> Option<Word> {
        self.ty.as_word().map(|n| Word {
            value: self.to_value(),
            n,
        })
    }

    /// Yields an iterator over the "raw bytes" of the value.
    pub fn raw_byte_iter(&self) -> RawByteIter<'v> {
        RawByteIter {
            value: *self,
            yielded_bytes: 0,
        }
    }

    /// Return an iterator over the compact bit encoding of the value.
    pub fn iter_compact(&self) -> CompactBitsIter<'v> {
        CompactBitsIter { stack: vec![*self] }
    }

    /// Return an iterator over the padded bit encoding of the value.
    pub fn iter_padded(&self) -> PreOrderIter<'v> {
        PreOrderIter {
            inner: BitIter::new(self.raw_byte_iter()).take(self.ty.bit_width()),
        }
    }
}

pub struct RawByteIter<'v> {
    value: ValueRef<'v>,
    yielded_bytes: usize,
}

impl Iterator for RawByteIter<'_> {
    type Item = u8;
    fn next(&mut self) -> Option<Self::Item> {
        let rem = self
            .value
            .ty
            .bit_width()
            .saturating_sub(8 * self.yielded_bytes);
        if rem == 0 {
            return None;
        }
        let idx = self.value.bit_offset / 8 + self.yielded_bytes;
        self.yielded_bytes += 1;
        let shift = self.value.bit_offset % 8;
        let hi = self.value.inner[idx];
        let byte = if shift == 0 {
            hi
        } else {
            let lo = self.value.inner.get(idx + 1).copied().unwrap_or(0);
            (hi << shift) | (lo >> (8 - shift))
        };
        Some(byte & (0xff << 8usize.saturating_sub(rem)))
    }
}

pub struct PreOrderIter<'v> {
    inner: iter::Take<BitIter<RawByteIter<'v>>>,
}

impl Iterator for PreOrderIter<'_> {
    type Item = bool;
    fn next(&mut self) -> Option<Self::Item> {
        self.inner.next()
    }
}

/// Right-shift a value by one bit, inserting `new_bit` at the front.
fn right_shift_1(inner: &Arc<[u8]>, bit_offset: usize, new_bit: bool) -> (Arc<[u8]>, usize) {
    if let Some(off) = bit_offset.checked_sub(1) {
        let mask = 0x80u8 >> (off % 8);
        if (inner[off / 8] & mask != 0) == new_bit {
            return (Arc::clone(inner), off);
        }
        let mut bx: Box<[u8]> = inner.as_ref().into();
        bx[off / 8] ^= mask;
        (bx.into(), off)
    } else {
        let mut new = Vec::with_capacity(inner.len() + 1);
        new.push(u8::from(new_bit));
        new.extend_from_slice(inner);
        (new.into(), 7)
    }
}

fn span_or_zero(span: Option<(&Arc<[u8]>, usize)>, len: usize) -> (Arc<[u8]>, usize) {
    span.map_or_else(
        || (vec![0; len.div_ceil(8)].into(), 0),
        |(d, o)| (Arc::clone(d), o),
    )
}

/// Concatenate two optional bit spans (missing spans are zero-padding).
fn product(
    left: Option<(&Arc<[u8]>, usize)>,
    left_len: usize,
    right: Option<(&Arc<[u8]>, usize)>,
    right_len: usize,
) -> (Arc<[u8]>, usize) {
    match (left_len, right_len) {
        (0, 0) => (Arc::new([]), 0),
        (0, n) => span_or_zero(right, n),
        (n, 0) => span_or_zero(left, n),
        (l, r) => {
            let width = l.checked_add(r).expect("value exceeds address space");
            let mut buf = vec![0; width.div_ceil(8)];
            for (span, dst, len) in [(left, 0, l), (right, l, r)] {
                if let Some((d, o)) = span {
                    for i in 0..len {
                        let bit = (d[(o + i) / 8] >> (7 - (o + i) % 8)) & 1;
                        buf[(dst + i) / 8] |= bit << (7 - (dst + i) % 8);
                    }
                }
            }
            (buf.into(), 0)
        }
    }
}

fn fmt_bits(f: &mut fmt::Formatter, bits: impl Iterator<Item = bool>) -> fmt::Result {
    f.write_str("0b")?;
    for bit in bits {
        f.write_str(if bit { "1" } else { "0" })?;
    }
    Ok(())
}

macro_rules! forward_ref {
    ($($(#[$m:meta])* $name:ident -> $ret:ty;)*) => {
        $($(#[$m])* pub fn $name(&self) -> $ret { self.as_ref().$name() })*
    };
}

impl Value {
    fn raw(inner: Arc<[u8]>, bit_offset: usize, ty: Arc<Final>) -> Self {
        Self {
            inner,
            bit_offset,
            ty,
        }
    }

    /// Make a cheap copy of the value.
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }

    /// Access the type of the value.
    pub fn ty(&self) -> &Final {
        &self.ty
    }

    /// Create the unit value.
    pub fn unit() -> Self {
        Self::raw(Arc::new([]), 0, Final::unit())
    }

    fn inject(inner: Self, other: Arc<Final>, is_right: bool) -> Self {
        let w = inner.ty.bit_width();
        let pad = cmp::max(w, other.bit_width()) - w;
        let (concat, off) = product(None, pad, Some((&inner.inner, inner.bit_offset)), w);
        let (data, bit_offset) = right_shift_1(&concat, off, is_right);
        let ty = if is_right {
            Final::sum(other, inner.ty)
        } else {
            Final::sum(inner.ty, other)
        };
        Self::raw(data, bit_offset, ty)
    }

    /// Create a left value that wraps the given `inner` value.
    pub fn left(inner: Self, right: Arc<Final>) -> Self {
        Self::inject(inner, right, false)
    }

    /// Create a right value that wraps the given `inner` value.
    pub fn right(left: Arc<Final>, inner: Self) -> Self {
        Self::inject(inner, left, true)
    }

    /// Create a product value that wraps the given `left` and `right` values.
    pub fn product(left: Self, right: Self) -> Self {
        let (inner, bit_offset) = product(
            Some((&left.inner, left.bit_offset)),
            left.ty.bit_width(),
            Some((&right.inner, right.bit_offset)),
            right.ty.bit_width(),
        );
        Self::raw(inner, bit_offset, Final::product(left.ty, right.ty))
    }

    /// Create a none value.
    pub fn none(right: Arc<Final>) -> Self {
        Self::left(Value::unit(), right)
    }

    /// Create a some value.
    pub fn some(inner: Self) -> Self {
        Self::right(Final::unit(), inner)
    }

    /// Create a value of the type `(TWO^8)^<2^(n+1)` populated with `data`.
    pub fn buffer8_two_n_plus_one(n: usize, mut data: &[u8]) -> Result<Self, Buffer8Error> {
        let ty = Final::buffer8_two_n_plus_one(n).map_err(Buffer8Error::NTooLarge)?;
        if data.len() > (2 << n) - 1 {
            return Err(Buffer8Error::SliceTooLarge {
                length: data.len(),
                n,
            });
        }
        let mut dest = vec![0; ty.bit_width().div_ceil(8)];
        let mut off = 0u32;
        for k in (0..=n).rev() {
            let n_bytes = 1 << k;
            if data.len() & n_bytes != 0 {
                let (first, rest) = data.split_at(n_bytes);
                machine::set_bit(&mut dest, off, 1).unwrap();
                machine::write_bytes_bits(&mut dest, off + 1, first).unwrap();
                data = rest;
            }
            off += 1 + 8 * n_bytes as u32;
        }
        debug_assert_eq!(off as usize, ty.bit_width());
        Ok(Self::raw(dest.into(), 0, ty))
    }

    /// Constructs a `Ctx8` from raw parts.
    pub fn ctx8(
        midstate: [u8; 32],
        bytes_hashed: u64,
        buffer: &[u8],
    ) -> Result<Self, Buffer8Error> {
        Ok(Self::product(
            Self::buffer8_two_n_plus_one(5, buffer)?,
            Self::product(Self::u64(bytes_hashed), Self::u256(midstate)),
        ))
    }

    /// Converts a SHA256 midstate into a Simplicity value.
    pub fn ctx8_from_midstate(midstate: sha256::Midstate) -> Self {
        let (hash, n) = midstate.to_parts();
        Self::ctx8(hash, n, &[]).expect("0 < 64")
    }

    /// Converts a SHA256 engine into a Simplicity value.
    pub fn ctx8_from_hash_engine(engine: &sha256::HashEngine) -> Self {
        let res = engine.midstate();
        let ((hash, n), buf) = match &res {
            Ok(m) => (m.to_parts(), &[][..]),
            Err(e) => (e.midstate().to_parts(), e.unprocessed_bytes()),
        };
        Self::ctx8(hash, n, buf).expect("< 64")
    }

    /// Return the bit length of the value in compact encoding.
    pub fn compact_len(&self) -> usize {
        self.iter_compact().count()
    }

    /// Return the bit length of the value in padded encoding.
    pub fn padded_len(&self) -> usize {
        self.ty.bit_width()
    }

    /// Check if the value is a nested product of units.
    pub fn is_empty(&self) -> bool {
        self.ty.bit_width() == 0
    }

    /// A reference to this value, which can be recursed over.
    pub fn as_ref(&self) -> ValueRef<'_> {
        ValueRef {
            inner: &self.inner,
            bit_offset: self.bit_offset,
            ty: &self.ty,
        }
    }

    forward_ref! {
        /// Check if the value is a unit.
        is_unit -> bool;
        /// Access the inner value of a left sum value.
        as_left -> Option<ValueRef<'_>>;
        /// Access the inner value of a right sum value.
        as_right -> Option<ValueRef<'_>>;
        /// Access the inner values of a product value.
        as_product -> Option<(ValueRef<'_>, ValueRef<'_>)>;
        /// Yields an iterator over the "raw bytes" of the value.
        raw_byte_iter -> RawByteIter<'_>;
        /// Return an iterator over the compact bit encoding of the value.
        iter_compact -> CompactBitsIter<'_>;
        /// Return an iterator over the padded bit encoding of the value.
        iter_padded -> PreOrderIter<'_>;
        /// Try to convert the value into a word.
        to_word -> Option<Word>;
    }

    /// Create a value from a power-of-two byte array. Panics if `N` is not a power of two.
    pub fn from_byte_array<const N: usize>(bytes: [u8; N]) -> Self {
        assert!(N.is_power_of_two(), "Array length must be a power of two");
        Self::raw(
            Arc::from(bytes),
            0,
            Self::byte_array_type(N.trailing_zeros() as usize + 3),
        )
    }

    fn byte_array_type(n: usize) -> Arc<Final> {
        Final::two_two_n(n).unwrap_or_else(|_| {
            let half = Self::byte_array_type(n - 1);
            Final::product(Arc::clone(&half), half)
        })
    }

    /// Check if the value is of the given type.
    pub fn is_of_type(&self, ty: &Final) -> bool {
        self.ty.as_ref() == ty
    }

    /// Get the zero value for the given type.
    pub fn zero(ty: &Final) -> Self {
        Self::raw(
            vec![0; ty.bit_width().div_ceil(8)].into(),
            0,
            Arc::new(ty.clone()),
        )
    }

    /// Prune the value down to the given smaller-or-equal type.
    pub fn prune(&self, pruned_ty: &Final) -> Option<Self> {
        if self.ty() == pruned_ty {
            return Some(self.shallow_clone());
        }
        Self::materialize(pruned_ty, Some(self.as_ref()), || None)
    }

    /// Decode a value of the given type from its compact bit encoding.
    pub fn from_compact_bits<I: Iterator<Item = u8>>(
        bits: &mut BitIter<I>,
        ty: &Final,
    ) -> Result<Self, EarlyEndOfStreamError> {
        if !ty.has_padding() {
            return Self::from_padded_bits(bits, ty);
        }
        Self::materialize(ty, None, || bits.next()).ok_or(EarlyEndOfStreamError)
    }

    fn materialize(
        ty: &Final,
        source: Option<ValueRef<'_>>,
        mut next: impl FnMut() -> Option<bool>,
    ) -> Option<Self> {
        let mut bytes = Vec::new();
        let len = ty.bit_width().div_ceil(8);
        bytes.try_reserve_exact(len).ok()?;
        bytes.resize(len, 0);
        let mut stack = vec![(ty, source, 0usize)];
        let mut empty = std::collections::HashSet::new();
        while let Some((t, value, offset)) = stack.pop() {
            let (t, value) = match (t.type_skip(), value) {
                (Some(skip), None) => (skip.as_ref(), None),
                (Some(skip), Some(v)) if v.ty.as_ref() == t => {
                    (skip.as_ref(), Some(v.sub(0, skip)))
                }
                _ => (t, value),
            };
            if t.is_unit()
                || (t.is_empty() && value.is_none_or(|v| !empty.insert((v.ty.tmr(), t.tmr()))))
            {
                continue;
            }
            if let Some((left, right)) = t.as_product() {
                let (a, b) = match value {
                    None => (None, None),
                    Some(v) => {
                        let (a, b) = v.as_product()?;
                        (Some(a), Some(b))
                    }
                };
                stack.extend([
                    (right.as_ref(), b, offset.checked_add(left.bit_width())?),
                    (left.as_ref(), a, offset),
                ]);
            } else {
                let (left, right) = t.as_sum()?;
                let (tag, inner) = match value {
                    None => (next()?, None),
                    Some(v) => {
                        let tag = v.first_bit()?;
                        (tag, Some(v.as_sum(tag)?))
                    }
                };
                if tag {
                    *bytes.get_mut(offset / 8)? |= 0x80 >> (offset % 8);
                }
                let child = if tag { right } else { left };
                let skip = t.bit_width() - child.bit_width();
                stack.push((child, inner, offset.checked_add(skip)?));
            }
        }
        Some(Self::raw(bytes.into(), 0, Arc::new(ty.clone())))
    }

    /// Decode a value of the given type from its padded bit encoding.
    pub fn from_padded_bits<I: Iterator<Item = u8>>(
        bits: &mut BitIter<I>,
        ty: &Final,
    ) -> Result<Self, EarlyEndOfStreamError> {
        let w = ty.bit_width();
        let mut blob: Vec<u8> = (0..w / 8)
            .map(|_| bits.read_u8())
            .collect::<Result<_, _>>()?;
        if !w.is_multiple_of(8) {
            blob.push(
                (0..w % 8).try_fold(0u8, |b, i| Ok(b | (u8::from(bits.read_bit()?) << (7 - i))))?,
            );
        }
        Ok(Self::raw(blob.into(), 0, Arc::new(ty.clone())))
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.debug_struct("Value")
            .field("value", &format_args!("{self}"))
            .field("ty", &self.ty)
            .field("raw_value", &self.inner)
            .field("raw_bit_offset", &self.bit_offset)
            .finish()
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        enum S<'v> {
            Val(ValueRef<'v>),
            Ch(char),
        }
        let mut stack = vec![S::Val(self.as_ref())];
        while let Some(next) = stack.pop() {
            let value = match next {
                S::Val(v) => v,
                S::Ch(ch) => {
                    write!(f, "{ch}")?;
                    continue;
                }
            };
            if value.is_unit() {
                f.write_str("ε")?;
            } else if value.ty.as_word().is_some() {
                match value.ty.bit_width() {
                    0..4 => fmt_bits(f, value.iter_padded())?,
                    4 => write!(f, "0x{:x}", value.raw_byte_iter().next().unwrap() >> 4)?,
                    _ => {
                        f.write_str("0x")?;
                        for b in value.raw_byte_iter() {
                            write!(f, "{b:02x}")?;
                        }
                    }
                }
            } else if let Some(l) = value.as_left() {
                f.write_str("L(")?;
                stack.extend([S::Ch(')'), S::Val(l)]);
            } else if let Some(r) = value.as_right() {
                f.write_str("R(")?;
                stack.extend([S::Ch(')'), S::Val(r)]);
            } else if let Some((l, r)) = value.as_product() {
                stack.extend([S::Ch(')'), S::Val(r), S::Ch(','), S::Val(l), S::Ch('(')]);
            } else {
                unreachable!()
            }
        }
        Ok(())
    }
}

/// An iterator over the bits of the compact encoding of a [`Value`].
#[derive(Debug, Clone)]
pub struct CompactBitsIter<'v> {
    stack: Vec<ValueRef<'v>>,
}

impl Iterator for CompactBitsIter<'_> {
    type Item = bool;
    fn next(&mut self) -> Option<Self::Item> {
        while let Some(mut v) = self.stack.pop() {
            if let Some(skip) = v.ty.type_skip() {
                v.ty = skip;
            }
            if v.ty.is_empty() {
                continue;
            } else if let Some(l) = v.as_left() {
                self.stack.push(l);
                return Some(false);
            } else if let Some(r) = v.as_right() {
                self.stack.push(r);
                return Some(true);
            } else if let Some((l, r)) = v.as_product() {
                self.stack.extend([r, l]);
            }
        }
        None
    }
}

/// A Simplicity word. A value of type `TWO^(2^n)` for some `0 ≤ n < 32`.
#[derive(Clone, Eq, PartialEq, PartialOrd, Ord, Hash)]
pub struct Word {
    value: Value,
    n: u8,
}

macro_rules! word_constructors {
    ($($(#[$m:meta])* $name:ident($a:ident: $ty:ty) => $n:literal, $off:literal, $bytes:expr $(, max=$max:literal)?;)*) => {
        impl Value {$(
            $(#[$m])*
            pub fn $name($a: $ty) -> Self {
                $(assert!($a <= $max, "{} out of range for Value::{}", $a, stringify!($name));)?
                Self::raw(Arc::new($bytes), $off, Final::two_two_n_fixed::<$n>())
            }
        )*}
        impl Word {$(
            $(#[$m])*
            pub fn $name($a: $ty) -> Self { Self { value: Value::$name($a), n: $n } }
        )*}
    };
}

word_constructors! {
    /// Create a 1-bit integer. Panics if out of range.
    u1(v: u8) => 0, 7, [v], max=1;
    /// Create a 2-bit integer. Panics if out of range.
    u2(v: u8) => 1, 6, [v], max=3;
    /// Create a 4-bit integer. Panics if out of range.
    u4(v: u8) => 2, 4, [v], max=15;
    /// Create an 8-bit integer.
    u8(v: u8) => 3, 0, [v];
    /// Create a 16-bit integer.
    u16(b: u16) => 4, 0, b.to_be_bytes();
    /// Create a 32-bit integer.
    u32(b: u32) => 5, 0, b.to_be_bytes();
    /// Create a 64-bit integer.
    u64(b: u64) => 6, 0, b.to_be_bytes();
    /// Create a 128-bit integer.
    u128(b: u128) => 7, 0, b.to_be_bytes();
    /// Create a 256-bit integer.
    u256(b: [u8; 32]) => 8, 0, b;
    /// Create a 512-bit integer.
    u512(b: [u8; 64]) => 9, 0, b;
}

impl Word {
    /// Concatenate two words of equal length `< 2^30` bits into a word of twice the length.
    pub fn product(self, right: Self) -> Option<Self> {
        (self.n == right.n && self.n < 30).then(|| Self {
            value: Value::product(self.value, right.value),
            n: self.n + 1,
        })
    }
    /// Make a cheap copy of the word.
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }
    /// Access the value of the word.
    pub fn as_value(&self) -> &Value {
        &self.value
    }
    /// The word is of type `TWO^(2^n)`. Return `n`.
    pub fn n(&self) -> usize {
        usize::from(self.n)
    }
    /// Return the bit length `2^n` of the word.
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        1usize << self.n
    }
    /// Return an iterator over the bit encoding of the word.
    pub fn iter(&self) -> impl Iterator<Item = bool> + '_ {
        self.value.iter_compact()
    }

    /// Decode a word of type `TWO^(2^n)` from bits. Panics if `n > 31`.
    pub fn from_bits<I: Iterator<Item = u8>>(
        bits: &mut BitIter<I>,
        n: u32,
    ) -> Result<Self, EarlyEndOfStreamError> {
        let n8 = u8::try_from(n).unwrap_or(u8::MAX);
        let Ok(ty) = Final::two_two_n(usize::from(n8)) else {
            panic!("TWO^(2^{n}) is not supported as a word type");
        };
        Ok(Self {
            value: Value::from_compact_bits(bits, &ty)?,
            n: n8,
        })
    }
}

impl_fmt_delegate!(Debug => Display for Word);

impl fmt::Display for Word {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use hex::DisplayHex;
        match self.iter().try_collect_bytes() {
            Ok(hex) => write!(f, "0x{}", hex.as_hex()),
            Err(_) => fmt_bits(f, self.iter()),
        }
    }
}

/// Slice exceeded the maximum capacity of the buffer type in [`Value::buffer8_two_n_plus_one`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Buffer8Error {
    NTooLarge(crate::types::TypeTooLargeError),
    SliceTooLarge { length: usize, n: usize },
}

impl fmt::Display for Buffer8Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NTooLarge(_) => f.write_str("failed to construct (sub)type of buffer"),
            Self::SliceTooLarge { length, n } => write!(
                f,
                "slice of length {length} too long for type (TWO^8)^<2^({n}+1) (maximum {})",
                (1 << (n + 1)) - 1,
            ),
        }
    }
}

impl std::error::Error for Buffer8Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::NTooLarge(e) => Some(e),
            Self::SliceTooLarge { .. } => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Tmr;
    use crate::bit_encoding::{BitCollector as _, BitIter};
    use crate::jet::type_name::TypeName;
    use Final as F;
    use Value as V;

    #[test]
    fn subvalues_and_dirty_buffer_tags() {
        let pair = V::product(V::u1(1), V::u1(1));
        assert_eq!(pair.as_product().unwrap().0.to_value(), V::u1(1));
        let nested = V::product(V::u1(0), pair);
        let right = nested.as_product().unwrap().1;
        assert_eq!(right.as_product().unwrap().0.to_value(), V::u1(1));

        let prod = V::product(V::right(F::u1(), V::u1(1)), V::right(F::u1(), V::u1(0)));
        let left = V::left(prod.as_product().unwrap().1.to_value(), F::unit());
        assert!(left.as_left().is_some() && left.as_right().is_none());
        assert_eq!(left.iter_padded().next(), Some(false));

        let orig = V::left(prod, F::unit());
        let pty = F::sum(F::product(F::unit(), F::sum(F::u1(), F::u1())), F::unit());
        assert!(orig.prune(&pty).unwrap().as_left().is_some());
    }

    #[test]
    fn lengths_display_types_and_zero() {
        let v = V::u4(6);
        let (s_v, n_v) = (V::some(v.shallow_clone()), V::none(F::u4()));
        assert_eq!((v.compact_len(), v.padded_len()), (4, 4));
        assert_eq!((s_v.compact_len(), s_v.padded_len()), (5, 5));
        assert_eq!((n_v.compact_len(), n_v.padded_len()), (1, 5));
        for (val, s) in [(V::u1(0), "0b0"), (V::u1(1), "0b1"), (V::u4(6), "0x6")] {
            assert_eq!(val.to_string(), s);
        }
        for (val, tn) in [
            (V::unit(), b"1".as_slice()),
            (V::left(V::unit(), F::unit()), b"+11"),
            (V::right(F::unit(), V::unit()), b"+11"),
            (V::left(V::unit(), F::u256()), b"+1h"),
            (V::right(F::u256(), V::unit()), b"+h1"),
            (V::product(V::unit(), V::unit()), b"*11"),
            (V::u8(u8::MAX), b"c"),
            (V::u64(u64::MAX), b"l"),
        ] {
            assert!(val.is_of_type(TypeName(tn).to_final().as_ref()));
        }
        for (ty, exp) in [
            (F::unit(), V::unit()),
            (F::u8(), V::u8(0)),
            (F::u64(), V::u64(0)),
            (
                F::product(F::u16(), F::u32()),
                V::product(V::u16(0), V::u32(0)),
            ),
            (F::sum(F::unit(), F::u64()), V::left(V::unit(), F::u64())),
            (
                F::product(F::unit(), F::unit()),
                V::product(V::unit(), V::unit()),
            ),
        ] {
            assert_eq!(V::zero(&ty), exp);
        }
    }

    #[test]
    fn prune() {
        let reg = V::product(V::right(F::u16(), V::u16(0)), V::u8(0));
        let _ = format!("{reg}");
        assert_eq!(reg.prune(reg.ty()), Some(reg));
        let (a, b) = (V::u64(42), V::u64(1337));
        for (v, exp) in [
            (V::unit(), V::unit()),
            (a.clone(), V::unit()),
            (V::left(a.clone(), F::u64()), V::left(a.clone(), F::unit())),
            (
                V::right(F::u64(), b.clone()),
                V::right(F::unit(), b.clone()),
            ),
            (V::product(a.clone(), b.clone()), V::product(a, V::unit())),
            (V::product(V::u64(42), b.clone()), V::product(V::unit(), b)),
        ] {
            assert_eq!(v.prune(exp.ty()), Some(exp));
        }
        let (uu, su) = (
            F::product(F::unit(), F::unit()),
            F::sum(F::unit(), F::unit()),
        );
        for (v, ty) in [
            (V::unit(), F::u1()),
            (V::product(V::unit(), V::unit()), su),
            (V::left(V::unit(), F::unit()), uu.clone()),
            (V::right(F::unit(), V::unit()), uu),
        ] {
            assert_eq!(v.prune(&ty), None);
        }
    }

    #[test]
    fn compact_and_padded_round_trips() {
        let mut ty = F::sum(F::u1(), F::unit());
        for _ in 0..100 {
            ty = F::product(F::product(F::unit(), ty), F::unit());
        }
        let v = V::from_compact_bits(&mut BitIter::from(vec![0x80]), &ty).unwrap();
        assert_eq!(v.iter_compact().collect_bits(), (vec![0x80], 1));
        assert_eq!(v.iter_padded().collect_bits(), (vec![0x80], 2));

        let values = [
            V::none(F::two_two_n_fixed::<8>()),
            V::some(V::u8(0xd3)),
            V::some(V::from_byte_array([0xa5; 128])),
            V::none(F::two_two_n_fixed::<3>()),
            V::u64(0xff00_00ff_ff00_00ff),
        ];
        let (bytes, used) = values.iter().flat_map(V::iter_compact).collect_bits();
        let mut stream = BitIter::from(bytes);
        for val in values {
            assert_eq!(V::from_compact_bits(&mut stream, val.ty()).unwrap(), val);
        }
        assert_eq!(stream.n_total_read(), used);
        stream.close().unwrap();

        let mut bits = BitIter::from(vec![0xff]);
        bits.next();
        assert!(V::from_compact_bits(&mut bits, &F::two_two_n_fixed::<3>().successor()).is_err());

        for value in [
            V::unit(),
            V::u1(1),
            V::u4(6),
            V::u8(0xa5),
            V::u64(0xff00_00ff_ff00_00ff),
            V::some(V::u8(0xa5)),
        ] {
            let (bits, len) = value.iter_padded().collect_bits();
            for offset in 0..8 {
                let (bytes, _) = std::iter::repeat_n(true, offset)
                    .chain(value.iter_padded())
                    .collect_bits();
                let mut iter = BitIter::byte_slice_window(&bytes, offset, offset + len);
                let dec = V::from_padded_bits(&mut iter, &value.ty).unwrap();
                assert_eq!(
                    (dec.clone(), dec.inner.as_ref(), iter.n_total_read()),
                    (value.clone(), bits.as_slice(), len)
                );
            }
            if !bits.is_empty() {
                assert!(
                    V::from_padded_bits(&mut BitIter::from(&bits[..bits.len() - 1]), &value.ty)
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn byte_arrays_and_buffer8() {
        fn check<const N: usize>() {
            let bytes = std::array::from_fn(|i| (i as u8).wrapping_mul(73).wrapping_add(19));
            let val = V::from_byte_array::<N>(bytes);
            assert_eq!(val.raw_byte_iter().collect::<Vec<_>>(), bytes);
            assert_eq!(val.iter_compact().collect_bits(), (bytes.to_vec(), 8 * N));
            assert_eq!(val.ty().bit_width(), 8 * N);
            if N > 1 {
                let (l, r) = val.as_product().unwrap();
                assert_eq!(l.raw_byte_iter().collect::<Vec<_>>(), bytes[..N / 2]);
                assert_eq!(r.raw_byte_iter().collect::<Vec<_>>(), bytes[N / 2..]);
            }
        }
        check::<1>();
        check::<2>();
        check::<32>();
        check::<2048>();
        assert_eq!(V::from_byte_array([0xa5]), V::u8(0xa5));
        assert_eq!(V::from_byte_array([0x12, 0x34]), V::u16(0x1234));
        assert_eq!(V::from_byte_array([0xa5; 32]), V::u256([0xa5; 32]));
        assert!(std::panic::catch_unwind(|| V::from_byte_array([])).is_err());
        assert!(std::panic::catch_unwind(|| V::from_byte_array([0; 3])).is_err());

        let first = Tmr::TWO_TWO_N.len();
        let mut exp = F::two_two_n(first - 1).unwrap();
        assert!(F::two_two_n(first).is_err());
        for n in first - 1..=first + 1 {
            let act = V::byte_array_type(n);
            assert_eq!(
                (act.clone(), act.bit_width(), act.has_padding()),
                (exp.clone(), exp.bit_width(), false)
            );
            exp = F::product(Arc::clone(&exp), exp);
        }

        let none = |n| V::none(F::two_two_n(n).unwrap());
        let buf = |n, b| V::buffer8_two_n_plus_one(n, b).unwrap();
        for (n, data, exp) in [
            (0, [].as_slice(), none(3)),
            (0, &[3], V::some(V::u8(3))),
            (1, &[], V::product(none(4), none(3))),
            (1, &[0x99], V::product(none(4), V::some(V::u8(0x99)))),
            (
                1,
                &[0x12, 0x34],
                V::product(V::some(V::u16(0x1234)), none(3)),
            ),
            (
                1,
                &[0x12, 0x34, 0xff],
                V::product(V::some(V::u16(0x1234)), V::some(V::u8(0xff))),
            ),
        ] {
            assert_eq!(buf(n, data), exp);
        }
        let sample = *b"there are strange things done in the midnight sun";
        V::buffer8_two_n_plus_one(0, &sample).unwrap_err();
        V::buffer8_two_n_plus_one(4, &sample).unwrap_err();
        let expected = [
            V::some(V::from_byte_array(*b"there are strange things done in")),
            V::some(V::from_byte_array(*b" the midnight su")),
            none(6),
            none(5),
            none(4),
            V::some(V::u8(b'n')),
        ]
        .into_iter()
        .rev()
        .reduce(|acc, v| V::product(v, acc))
        .unwrap();
        assert_eq!(buf(5, &sample), expected);
    }
}
