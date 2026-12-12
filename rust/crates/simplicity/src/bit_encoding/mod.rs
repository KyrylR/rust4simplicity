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

// Walk tag positions for the construction-only unary disconnect extension
// (which has the same operand shape as TAKE) and the both-children-hidden diagnostic.
fn visit_tags(
    data: &mut [u8],
    profile: Profile,
    mut natural: impl FnMut(&mut codec::BitReader, &[u8]) -> Result<u32, CodecError>,
    mut tag: impl FnMut(usize, u32, u64, &mut [u8]) -> Result<(), CodecError>,
) -> Result<(), CodecError> {
    let mut r = codec::BitReader::new(0);
    let count = natural(&mut r, data)?;
    for i in 0..count as usize {
        let pos = r.pos;
        let prefix = r.read(data, 2)? << 3;
        let code = match prefix {
            codec::WORD | codec::JET => prefix,
            _ => {
                let n = prefix | (r.read(data, 2)? << 1);
                if n < codec::HIDDEN {
                    n | r.read(data, 1)?
                } else {
                    n
                }
            }
        };
        tag(i, code, pos, data)?;
        match code {
            codec::COMP..=codec::DISCONNECT => {
                natural(&mut r, data)?;
                natural(&mut r, data)?;
            }
            codec::INJL..=codec::DROP | UNARY_DISCONNECT => {
                natural(&mut r, data)?;
            }
            codec::HIDDEN => r.pos += 256,
            codec::FAIL => r.pos += 512,
            codec::WORD => {
                let n = natural(&mut r, data)?;
                r.pos += 1u64
                    .checked_shl(n - 1)
                    .filter(|_| n <= 32)
                    .ok_or(CodecError::Range)?;
            }
            codec::JET => {
                match profile {
                    Profile::Core(z) => codec::decode_core_jet_code(&mut r, data, z),
                    Profile::Bitcoin => codec::decode_bitcoin_jet_code(&mut r, data),
                    Profile::Elements => codec::decode_elements_jet_code(&mut r, data),
                }?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn disconnects(
    data: &mut [u8],
    profile: Profile,
    encode: Option<&[usize]>,
) -> Result<Vec<usize>, CodecError> {
    let mut indices = Vec::new();
    visit_tags(
        data,
        profile,
        codec::decode_natural,
        |i, tag, pos, bytes| {
            let replacement = match encode {
                Some(list) if list.binary_search(&i).is_ok() => UNARY_DISCONNECT,
                None if tag == UNARY_DISCONNECT => {
                    indices.push(i);
                    codec::TAKE
                }
                _ => return Ok(()),
            };
            codec::BitWriter::new(pos).write(bytes, replacement, 5)
        },
    )?;
    Ok(indices)
}

fn both_hidden(data: &[u8], rows: &[codec::WireNode], profile: Profile) -> bool {
    let mut both = false;
    let _ = visit_tags(
        &mut data.to_vec(),
        profile,
        codec::decode_natural,
        |i, code, pos, bytes| {
            // The decoder stores a row only after validating its edges.
            // Stop at the first unwritten non-leaf, even on a malformed suffix.
            if rows.get(i).is_some_and(|row| row.tag == code) {
                return Ok(());
            }
            if code == codec::CASE {
                let mut r = codec::BitReader::new(pos + 5);
                let mut hidden = || {
                    codec::decode_natural(&mut r, bytes)
                        .ok()
                        .and_then(|d| i.checked_sub(d as usize))
                        .and_then(|k| rows.get(k))
                        .is_some_and(|n| n.tag == codec::HIDDEN)
                };
                both = hidden() && hidden();
            }
            Err(CodecError::Hidden)
        },
    );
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
