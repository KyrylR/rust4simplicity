//! Streaming SHA-256 jets. Dispatch checks both cell ranges up front.
//! All compression and validation happen on a local context before writing.

#![forbid(unsafe_code)]

use super::catalog::Ctx8Op;
use super::word::{read_uint, write_uint};
use super::{JetError, read_be, read_bit, read_u32s_8, write_bit, write_u32s_8};
use crate::sha256::{self, IV, compress};

pub(super) struct Sha256Ctx8 {
    pub(super) h: [u32; 8],
    pub(super) block: [u8; 64],
    // Byte count in memory. The frame stores only the complete block count.
    pub(super) bytes: u64,
}

/// Stream a fixed input or a present chunk, with no message-sized scratch buffer.
fn add_n(ctx: &mut Sha256Ctx8, cells: &[u8], mut pos: u32, mut n: u32) -> Result<(), JetError> {
    // A decoded context has fewer than 2^61 bytes. Padding does not count.
    if ctx.bytes.wrapping_add(n as u64) >= 1 << 61 {
        return Err(JetError::Failed);
    }
    while n > 0 {
        let byte = match read_be(cells, pos, 8) {
            Ok(x) => x as u8,
            Err(e) => return Err(e),
        };
        let offset = (ctx.bytes % 64) as usize;
        ctx.block[offset] = byte;
        ctx.bytes = ctx.bytes.wrapping_add(1);
        if offset == 63 {
            ctx.h = compress(ctx.h, &ctx.block);
            ctx.block = [0; 64];
        }
        pos = pos.wrapping_add(8);
        n -= 1;
    }
    Ok(())
}

/// Buffer63 and Buffer511 differ only in the size of their first chunk.
/// An absent payload still occupies its full width.
fn add_buffer(
    ctx: &mut Sha256Ctx8,
    cells: &[u8],
    mut pos: u32,
    mut chunk: u32,
) -> Result<(), JetError> {
    while chunk > 0 {
        let tag = match read_bit(cells, pos) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        pos = pos.wrapping_add(1);
        if tag != 0
            && let Err(e) = add_n(ctx, cells, pos, chunk)
        {
            return Err(e);
        }
        pos = pos.wrapping_add(chunk << 3u32);
        chunk /= 2;
    }
    Ok(())
}

pub(super) fn read_ctx8(cells: &[u8], r: u32) -> Result<Sha256Ctx8, JetError> {
    let blocks = match read_uint(cells, r.wrapping_add(510), 64) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    if blocks >= 1 << 55 {
        return Err(JetError::Failed);
    }
    let h = match read_u32s_8(cells, r.wrapping_add(574)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let mut ctx = Sha256Ctx8 {
        h,
        block: [0; 64],
        bytes: blocks << 6u32,
    };
    match add_buffer(&mut ctx, cells, r, 32) {
        Ok(()) => Ok(ctx),
        Err(e) => Err(e),
    }
}

fn write_chunk(
    cells: &mut [u8],
    mut pos: u32,
    block: &[u8; 64],
    mut off: u32,
    mut n: u32,
) -> Result<(), JetError> {
    while n > 0 {
        let byte = block[(off % 64) as usize];
        if let Err(e) = write_uint(cells, pos, 8, byte as u64) {
            return Err(e);
        }
        pos = pos.wrapping_add(8);
        off = off.wrapping_add(1);
        n -= 1;
    }
    Ok(())
}

pub(super) fn write_ctx8(cells: &mut [u8], w: u32, ctx: &Sha256Ctx8) -> Result<(), JetError> {
    let mut pos = w;
    let mut off = 0u32;
    let mut chunk = 32u32;
    while chunk > 0 {
        let present = ctx.bytes & (chunk as u64) != 0;
        if let Err(e) = write_bit(cells, pos, if present { 1 } else { 0 }) {
            return Err(e);
        }
        pos = pos.wrapping_add(1);
        if present {
            if let Err(e) = write_chunk(cells, pos, &ctx.block, off, chunk) {
                return Err(e);
            }
            off = off.wrapping_add(chunk);
        }
        pos = pos.wrapping_add(chunk << 3u32);
        chunk /= 2;
    }
    if let Err(e) = write_uint(cells, pos, 64, ctx.bytes >> 6u32) {
        return Err(e);
    }
    write_u32s_8(cells, pos.wrapping_add(64), ctx.h)
}

pub(super) fn exec_ctx8(op: Ctx8Op, cells: &mut [u8], r: u32, w: u32) -> Result<(), JetError> {
    let ctx = match op {
        Ctx8Op::Init => Sha256Ctx8 {
            h: IV,
            block: [0; 64],
            bytes: 0,
        },
        Ctx8Op::TapdataInit => Sha256Ctx8 {
            h: sha256::bip340_tag(b"TapData"),
            block: [0; 64],
            bytes: 64,
        },
        _ => {
            let mut ctx = match read_ctx8(cells, r) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let pos = r.wrapping_add(830);
            let res = match op {
                Ctx8Op::Add(n) => add_n(&mut ctx, cells, pos, n),
                Ctx8Op::AddBuffer511 => add_buffer(&mut ctx, cells, pos, 256),
                _ => return write_u32s_8(cells, w, sha256::finalize(ctx.h, ctx.block, ctx.bytes)),
            };
            if let Err(e) = res {
                return Err(e);
            }
            ctx
        }
    };
    write_ctx8(cells, w, &ctx)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jets::core::*;
    use crate::test_arena::{bits, cells_of};

    const R: u32 = 5;
    const DATA: u32 = R + 830;
    const MAX_BLOCKS: u64 = (1 << 55) - 1;

    fn append(cells: &mut [u8], id: u32, data: &[u8]) {
        for (i, bit) in bits(data).into_iter().enumerate() {
            write_bit(cells, DATA + i as u32, bit).unwrap();
        }
        assert_eq!(exec_core_jet(id, cells, R, R), Ok(830));
    }

    #[test]
    fn streaming_and_tagged_hashes() {
        let tag = sha256::hash_bytes(b"TapData");
        for init in [JET_SHA_256_CTX_8_INIT, JET_TAPDATA_INIT] {
            let mut cells = [0xff; 617];
            assert_eq!(exec_core_jet(init, &mut cells, 0, R), Ok(830));
            let mut msg = if init == JET_TAPDATA_INIT {
                [tag, tag].concat()
            } else {
                vec![]
            };
            assert_eq!(read_uint(&cells, R + 510, 64), Ok((msg.len() / 64) as u64));
            let mut expected = vec![1; 510];
            for tag in [0, 257, 386, 451, 484, 501] {
                expected[tag] = 0;
            }
            assert_eq!(cells_of(&cells, R, R + 510), expected);
            for (i, id) in (JET_SHA_256_CTX_8_ADD_1..=JET_SHA_256_CTX_8_ADD_512).enumerate() {
                let bytes: Vec<_> = (0..1 << i).map(|j| (j * 37 + i) as u8).collect();
                append(&mut cells, id, &bytes);
                msg.extend(bytes);
                let mut out = cells;
                assert_eq!(
                    exec_core_jet(JET_SHA_256_CTX_8_FINALIZE, &mut out, R, 0),
                    Ok(256)
                );
                assert_eq!(&out[..32], &sha256::hash_bytes(&msg));
            }
        }
    }

    #[test]
    fn optional_chunks_skip_padding_and_allow_overlap() {
        // A nonzero payload in every absent chunk, then 32 + 16 + 8 bytes.
        let mut cells = [0xff; 617];
        exec_core_jet(JET_SHA_256_CTX_8_INIT, &mut cells, 0, R).unwrap();
        let mut p = DATA;
        for n in [256, 128, 64, 32, 16, 8, 4, 2, 1] {
            write_bit(&mut cells, p, u8::from(matches!(n, 32 | 16 | 8))).unwrap();
            p += 1 + 8 * n;
        }
        // Output starts within the input buffer, overwriting its last tags.
        let w = p - 830;
        assert_eq!(
            exec_core_jet(JET_SHA_256_CTX_8_ADD_BUFFER_511, &mut cells, R, w),
            Ok(830)
        );
        assert_eq!(
            exec_core_jet(JET_SHA_256_CTX_8_FINALIZE, &mut cells, w, 0),
            Ok(256)
        );
        assert_eq!(&cells[..32], &sha256::hash_bytes(&[0xff; 56]));
    }

    #[test]
    fn length_limit_and_atomic_failure() {
        let mut cells = [0xff; 617];
        let reject = |mut c: [u8; 617], id| {
            let before = c;
            assert_eq!(exec_core_jet(id, &mut c, R, R + 1), Err(JetError::Failed));
            assert_eq!(c, before);
        };
        for count in [MAX_BLOCKS + 1, u64::MAX] {
            write_uint(&mut cells, R + 510, 64, count).unwrap();
            for id in JET_SHA_256_CTX_8_ADD_1..=JET_SHA_256_CTX_8_FINALIZE {
                reject(cells, id);
            }
        }
        // The first 256-byte chunk fits. The second must abort the whole jet.
        write_uint(&mut cells, R + 510, 64, MAX_BLOCKS - 4).unwrap();
        reject(cells, JET_SHA_256_CTX_8_ADD_BUFFER_511);
        write_uint(&mut cells, R + 510, 64, MAX_BLOCKS).unwrap();
        // All tags set: 63 pending bytes, exactly one byte below the limit.
        for id in JET_SHA_256_CTX_8_ADD_1..=JET_SHA_256_CTX_8_ADD_BUFFER_511 {
            reject(cells, id);
        }
        assert_eq!(
            exec_core_jet(JET_SHA_256_CTX_8_FINALIZE, &mut cells, R, R),
            Ok(256)
        );
        // Vendored C digest for the all-ones block suffix and midstate.
        assert_eq!(
            read_u32s_8(&cells, R).unwrap(),
            [
                0xa5af5cec, 0x27430258, 0x1d6ee87f, 0xfec04be2, 0xc495aa41, 0xe134a411, 0x61b2b5de,
                0xee4580dd,
            ]
        );
    }
}
