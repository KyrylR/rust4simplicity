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

// Match codec::read_tag. WORD and JET use two bits, HIDDEN and WITNESS
// use four, and all other tags use five.
fn read_wire_tag(r: &mut codec::BitReader, data: &[u8]) -> Result<u32, CodecError> {
    let mut tag = r.read(data, 2)? << 3;
    if tag < codec::WORD {
        tag |= r.read(data, 2)? << 1;
        if tag < codec::HIDDEN {
            tag |= r.read(data, 1)?;
        }
    }
    Ok(tag)
}

// Walk record boundaries without copying the payloads. The core decoder
// validates edges and spans. A final span can extend past a partial prefix,
// so the caller must compare the returned bit count with the actual window.
fn visit_tags(
    data: &[u8],
    profile: Profile,
    mut natural: impl FnMut(&mut codec::BitReader, &[u8]) -> Result<u32, CodecError>,
    mut visit: impl FnMut(usize, u32, u64) -> Result<(), CodecError>,
) -> Result<u64, CodecError> {
    use codec::*;
    let mut r = BitReader::new(0);
    let count = natural(&mut r, data)?;
    for i in 0..count as usize {
        let pos = r.pos;
        let tag = read_wire_tag(&mut r, data)?;
        visit(i, tag, pos)?;
        match tag {
            COMP..=DROP | UNARY_DISCONNECT => {
                natural(&mut r, data)?;
                if tag <= DISCONNECT {
                    natural(&mut r, data)?;
                }
            }
            HIDDEN => r.pos += 256,
            FAIL => r.pos += 512,
            WORD => {
                let n = natural(&mut r, data)?;
                if n > 32 {
                    return Err(CodecError::Range);
                }
                r.pos += 1u64 << (n - 1);
            }
            JET => {
                match profile {
                    Profile::Core(z) => decode_core_jet_code(&mut r, data, z),
                    Profile::Bitcoin => decode_bitcoin_jet_code(&mut r, data),
                    Profile::Elements => decode_elements_jet_code(&mut r, data),
                }?;
            }
            _ => {}
        }
    }
    Ok(r.pos)
}

// Unary disconnect has the same operand as TAKE. Patch only the five tag
// bits, leaving every subsequent record at its original offset.
fn disconnects(
    data: &mut [u8],
    profile: Profile,
    encode: Option<&[usize]>,
) -> Result<Vec<usize>, CodecError> {
    let mut indices = Vec::new();
    let mut positions = Vec::new();
    visit_tags(data, profile, codec::decode_natural, |i, tag, pos| {
        match encode {
            Some(list) if list.binary_search(&i).is_ok() => positions.push(pos),
            None if tag == UNARY_DISCONNECT => {
                indices.push(i);
                positions.push(pos);
            }
            _ => {}
        }
        Ok(())
    })?;
    let tag = if encode.is_some() {
        UNARY_DISCONNECT
    } else {
        codec::TAKE
    };
    for pos in positions {
        codec::BitWriter::new(pos).write(data, tag, 5)?;
    }
    Ok(indices)
}

fn both_hidden(data: &[u8], rows: &[codec::WireNode], profile: Profile) -> bool {
    // Called only on Hidden. The core checks edges before storing the row,
    // and CASE can fail that check only if both children are hidden.
    // A hidden root has no unwritten row.
    let mut both = false;
    let _ = visit_tags(data, profile, codec::decode_natural, |i, tag, _| {
        if rows[i].tag != tag {
            both = tag == codec::CASE;
            return Err(CodecError::Hidden);
        }
        Ok(())
    });
    both
}

#[test]
fn first_invalid_hidden_edge_wins() {
    crate::types::Context::with_context(|ctx| {
        for (unary, take) in [(false, true), (false, false), (true, false), (true, true)] {
            let data = write_to_vec(|w| {
                encode::encode_natural(2 + 2 * usize::from(unary) + usize::from(take), w)?;
                if unary {
                    w.write_bits_be(u64::from(codec::UNIT), 5)?;
                    w.write_bits_be(u64::from(UNARY_DISCONNECT), 5)?;
                    encode::encode_natural(1, w)?;
                }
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
