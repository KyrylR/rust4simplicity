// SPDX-License-Identifier: MIT OR Apache-2.0

//! The Simplicity Bit Encoding
//!
//! Encodes and decodes Simplicity programs and expressions. For [`crate::RedeemNode`]s,
//! this matches the consensus encoding defined by the Simplicity Tech Report.

mod bititer;
mod bitwriter;
pub mod decode;
pub mod encode;

pub use bititer::{BitCollector, BitIter, CloseError, EarlyEndOfStreamError, u2};
pub use bitwriter::{BitWriter, write_to_vec};

use simplicity_core::codec::{self, CodecError, Profile};

const UNARY_DISCONNECT: u32 = 11;

fn read_wire_tag(r: &mut codec::BitReader, data: &[u8]) -> Result<u32, CodecError> {
    let prefix = r.read(data, 2)? << 3;
    match prefix {
        codec::WORD | codec::JET => Ok(prefix),
        _ => {
            let tag = prefix | (r.read(data, 2)? << 1);
            if tag < codec::HIDDEN {
                Ok(tag | r.read(data, 1)?)
            } else {
                Ok(tag)
            }
        }
    }
}

fn skip_tag_operands(
    r: &mut codec::BitReader,
    data: &[u8],
    code: u32,
    profile: Profile,
    natural: &mut impl FnMut(&mut codec::BitReader, &[u8]) -> Result<u32, CodecError>,
) -> Result<(), CodecError> {
    match code {
        codec::COMP..=codec::DISCONNECT => {
            natural(r, data)?;
            natural(r, data)?;
        }
        codec::INJL..=codec::DROP | UNARY_DISCONNECT => {
            natural(r, data)?;
        }
        codec::HIDDEN => r.pos = r.pos.checked_add(256).ok_or(CodecError::Offset)?,
        codec::FAIL => r.pos = r.pos.checked_add(512).ok_or(CodecError::Offset)?,
        codec::WORD => {
            let n = natural(r, data)?;
            let exp = n
                .checked_sub(1)
                .filter(|&e| e < 32)
                .ok_or(CodecError::Range)?;
            r.pos = r.pos.checked_add(1u64 << exp).ok_or(CodecError::Offset)?;
        }
        codec::JET => {
            match profile {
                Profile::Core(z) => codec::decode_core_jet_code(r, data, z),
                Profile::Bitcoin => codec::decode_bitcoin_jet_code(r, data),
                Profile::Elements => codec::decode_elements_jet_code(r, data),
            }?;
        }
        _ => {}
    }
    Ok(())
}

// Read-only walk over wire tag positions, supporting the construction-only
// unary disconnect extension (`UNARY_DISCONNECT` has the same operand shape as
// `TAKE`). Returns the bit offset immediately after the last record.
fn visit_tags(
    data: &[u8],
    profile: Profile,
    mut natural: impl FnMut(&mut codec::BitReader, &[u8]) -> Result<u32, CodecError>,
    mut on_tag: impl FnMut(usize, u32, u64) -> Result<(), CodecError>,
) -> Result<u64, CodecError> {
    let mut r = codec::BitReader::new(0);
    let count = natural(&mut r, data)?;
    for i in 0..count as usize {
        let pos = r.pos;
        let code = read_wire_tag(&mut r, data)?;
        on_tag(i, code, pos)?;
        skip_tag_operands(&mut r, data, code, profile, &mut natural)?;
    }
    Ok(r.pos)
}

// Rewrite selected 5-bit tags in place after locating them with `visit_tags`.
fn patch_tags(
    data: &mut [u8],
    profile: Profile,
    mut choose: impl FnMut(usize, u32) -> Option<u32>,
) -> Result<(), CodecError> {
    let mut patches = Vec::new();
    visit_tags(data, profile, codec::decode_natural, |i, code, pos| {
        if let Some(replacement) = choose(i, code) {
            patches.push((pos, replacement));
        }
        Ok(())
    })?;
    for (pos, replacement) in patches {
        codec::BitWriter::new(pos).write(data, replacement, 5)?;
    }
    Ok(())
}

fn disconnects(
    data: &mut [u8],
    profile: Profile,
    encode: Option<&[usize]>,
) -> Result<Vec<usize>, CodecError> {
    let mut indices = Vec::new();
    patch_tags(data, profile, |i, tag| match encode {
        Some(list) if list.binary_search(&i).is_ok() => Some(UNARY_DISCONNECT),
        None if tag == UNARY_DISCONNECT => {
            indices.push(i);
            Some(codec::TAKE)
        }
        _ => None,
    })?;
    Ok(indices)
}

fn both_hidden(data: &[u8], rows: &[codec::WireNode], profile: Profile) -> bool {
    let mut both = false;
    let _ = visit_tags(data, profile, codec::decode_natural, |i, code, pos| {
        // The decoder stores a row only after validating its edges.
        // Stop at the first unwritten non-leaf, even on a malformed suffix.
        if rows.get(i).is_some_and(|row| row.tag == code) {
            return Ok(());
        }
        if code == codec::CASE {
            let mut r = codec::BitReader::new(pos + 5);
            let mut is_hidden = || {
                codec::decode_natural(&mut r, data)
                    .ok()
                    .and_then(|d| i.checked_sub(d as usize))
                    .and_then(|k| rows.get(k))
                    .is_some_and(|n| n.tag == codec::HIDDEN)
            };
            both = is_hidden() && is_hidden();
        }
        Err(CodecError::Hidden)
    });
    both
}

#[test]
fn first_invalid_hidden_edge_wins() {
    crate::types::Context::with_context(|ctx| {
        for take in [true, false] {
            let data = write_to_vec(|w| {
                encode::encode_natural(if take { 3 } else { 2 }, w)?;
                w.write_bits_be(u64::from(codec::HIDDEN >> 1), 4)?;
                encode::encode_hash(&[0; 32], w)?;
                if take {
                    w.write_bits_be(u64::from(codec::TAKE), 5)?;
                    encode::encode_natural(1, w)?;
                }
                w.write_bits_be(u64::from(codec::CASE), 5)?;
                encode::encode_natural(1 + usize::from(take), w)?;
                encode::encode_natural(1 + usize::from(take), w)
            });
            let result =
                decode::decode_expression::<_, crate::jet::Core>(&ctx, &mut BitIter::from(data));
            assert!(matches!(
                (take, result),
                (true, Err(decode::Error::HiddenNode))
                    | (false, Err(decode::Error::BothChildrenHidden))
            ));
        }
    });
}
