// SPDX-License-Identifier: MIT OR Apache-2.0

//! Encode and decode Simplicity expressions.
//! [`crate::RedeemNode`] uses the consensus encoding defined in the Simplicity Tech Report.

mod bititer;
mod bitwriter;
pub mod decode;
pub mod encode;

use simplicity_core::codec::{self, CodecError, Profile};

pub use self::bititer::{BitCollector, BitIter, CloseError, EarlyEndOfStreamError, u2};
pub use self::bitwriter::{BitWriter, write_to_vec};

const UNARY_DISCONNECT: u32 = 11;

// Unary disconnect and TAKE have the same operand.
// Replacing only the five tag bits preserves every subsequent offset.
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
    // The first unwritten row failed the core decoder's hidden-edge check.
    // A case fails that check only when both children are hidden.
    // A hidden root leaves no unwritten row.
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

// Walk record boundaries without copying payloads or checking edges.
// A final span can extend past a partial prefix, so callers must check the bit count against their window.
fn visit_tags(
    data: &[u8],
    profile: Profile,
    mut natural: impl FnMut(&mut codec::BitReader, &[u8]) -> Result<u32, CodecError>,
    mut visit: impl FnMut(usize, u32, u64) -> Result<(), CodecError>,
) -> Result<u64, CodecError> {
    use codec::*;

    let mut reader = BitReader::new(0);
    let count = natural(&mut reader, data)?;

    for i in 0..count as usize {
        let pos = reader.pos;
        let tag = read_wire_tag(&mut reader, data)?;
        visit(i, tag, pos)?;

        match tag {
            COMP..=DROP | UNARY_DISCONNECT => {
                natural(&mut reader, data)?;
                if tag <= DISCONNECT {
                    natural(&mut reader, data)?;
                }
            }
            HIDDEN => reader.pos += 256,
            FAIL => reader.pos += 512,
            WORD => {
                let n = natural(&mut reader, data)?;
                if n > 32 {
                    return Err(CodecError::Range);
                }
                reader.pos += 1u64 << (n - 1);
            }
            JET => {
                match profile {
                    Profile::Core(leading_zero) => {
                        decode_core_jet_code(&mut reader, data, leading_zero)
                    }
                    Profile::Bitcoin => decode_bitcoin_jet_code(&mut reader, data),
                    Profile::Elements => decode_elements_jet_code(&mut reader, data),
                }?;
            }
            _ => {}
        }
    }

    Ok(reader.pos)
}

// Read the two, four or five tag bits used by the core codec.
fn read_wire_tag(reader: &mut codec::BitReader, data: &[u8]) -> Result<u32, CodecError> {
    let mut tag = reader.read(data, 2)? << 3;
    if tag >= codec::WORD {
        return Ok(tag);
    }

    tag |= reader.read(data, 2)? << 1;
    if tag < codec::HIDDEN {
        tag |= reader.read(data, 1)?;
    }

    Ok(tag)
}

#[cfg(test)]
mod tests {
    use super::*;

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

                let result = decode::decode_expression::<_, crate::jet::Core>(
                    &ctx,
                    &mut BitIter::from(data),
                );

                assert!(matches!(
                    (take, result),
                    (true, Err(decode::Error::HiddenNode))
                        | (false, Err(decode::Error::BothChildrenHidden))
                ));
            }
        });
    }
}
