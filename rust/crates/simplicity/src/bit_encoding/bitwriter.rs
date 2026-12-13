// SPDX-License-Identifier: MIT OR Apache-2.0

use std::io;

/// Write bits most significant first and zero-pad the final byte on [`Self::flush_all`].
pub struct BitWriter<W: io::Write> {
    w: W,
    cache: u8,
    cache_len: usize,
    total_written: usize,
}

impl<W: io::Write> BitWriter<W> {
    /// Create a bitwise writer from a bytewise one.
    pub fn new(w: W) -> Self {
        Self::from(w)
    }

    /// Write a single bit.
    pub fn write_bit(&mut self, b: bool) -> io::Result<()> {
        if self.cache_len == 8 {
            self.write_cache()?;
        }

        self.cache_len += 1;
        self.total_written += 1;
        self.cache |= u8::from(b) << (8 - self.cache_len);
        Ok(())
    }

    /// Write out all cached bits and flush the underlying [`io::Write`].
    pub fn flush_all(&mut self) -> io::Result<()> {
        if self.cache_len > 0 {
            self.write_cache()?;
        }
        self.w.flush()
    }

    /// Return the number of bits written, excluding padding.
    pub fn n_total_written(&self) -> usize {
        self.total_written
    }

    /// Write the `len` least-significant bits of `n` in big-endian order, returning `len`.
    pub fn write_bits_be(&mut self, n: u64, len: usize) -> io::Result<usize> {
        for i in (0..len).rev() {
            self.write_bit((n >> i) & 1 != 0)?;
        }
        Ok(len)
    }

    fn write_cache(&mut self) -> io::Result<()> {
        self.w.write_all(&[self.cache])?;
        self.cache = 0;
        self.cache_len = 0;
        Ok(())
    }
}

impl<W: io::Write> From<W> for BitWriter<W> {
    fn from(w: W) -> Self {
        Self {
            w,
            cache: 0,
            cache_len: 0,
            total_written: 0,
        }
    }
}

impl<W: io::Write> io::Write for BitWriter<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        for &b in buf {
            self.write_bits_be(u64::from(b), 8)?;
        }
        Ok(buf.len())
    }

    /// Flush the underlying writer while retaining the cached bits.
    /// Use [`BitWriter::flush_all`] to write the cached bits too.
    fn flush(&mut self) -> io::Result<()> {
        self.w.flush()
    }
}

/// Write the result of a bit operation into a byte vector and return the vector.
pub fn write_to_vec<F>(f: F) -> Vec<u8>
where
    F: FnOnce(&mut BitWriter<&mut Vec<u8>>) -> io::Result<usize>,
{
    let mut bytes = Vec::new();
    let mut bits = BitWriter::new(&mut bytes);

    f(&mut bits)
        .and_then(|_| bits.flush_all())
        .expect("I/O to vector never fails");

    bytes
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::{ConstructNode, node::CoreConstructible, types};

    #[test]
    fn write_to_vec_basic() {
        assert!(write_to_vec(|_| Ok(0)).is_empty());

        types::Context::with_context(|ctx| {
            let p = Arc::<ConstructNode>::unit(&ctx);
            let _ = write_to_vec(|w| p.encode_without_witness(w));
        });
    }
}
