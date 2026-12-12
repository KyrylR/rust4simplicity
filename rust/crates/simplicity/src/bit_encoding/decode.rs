// SPDX-License-Identifier: MIT OR Apache-2.0

//! # Decoding
//!
//! Functionality to decode Simplicity programs (see [`crate::encode`]).

use crate::BitIter;
use crate::jet::Jet;
use crate::merkle::cmr::Cmr;
use crate::node::{
    ConstructNode, CoreConstructible, DisconnectConstructible, WitnessConstructible,
};
use crate::types;
use crate::value::Word;
use simplicity_core::codec::{self, CodecError, WireNode};

use std::sync::Arc;

use super::bititer::DecodeNaturalError;

type ArcNode<'brand> = Arc<ConstructNode<'brand>>;

define_error! {
    /// Decoding error.
    pub enum Error {
        /// Error closing the bitstream
        BitIter(crate::BitIterCloseError),
        /// Error decoding a natural number
        Natural(DecodeNaturalError),
        /// Type-checking error
        Type(crate::types::Error),
        ;
        /// Both children of a node are hidden
        BothChildrenHidden = "both children of a case node are hidden",
        /// Bitstream ended early
        EndOfStream = "bitstream ended early",
        /// Hidden node occurred outside of a case combinator
        HiddenNode = "hidden node occurred outside of a case combinator",
        /// Tried to parse a jet but the name wasn't recognized
        InvalidJet = "unrecognized jet",
        /// Program is not encoded in canonical order
        NotInCanonicalOrder = "program not in canonical order",
        /// Program does not have maximal sharing
        SharingNotMaximal = "Decoded programs must have maximal sharing",
        /// A witness exceeds the maximum padded width supported by the engine
        WitnessWidth = "witness exceeds the cell limit",
    }
}

impl From<crate::EarlyEndOfStreamError> for Error {
    fn from(_: crate::EarlyEndOfStreamError) -> Self {
        Error::EndOfStream
    }
}

impl_from!(
    Error:
    crate::BitIterCloseError => BitIter,
    DecodeNaturalError => Natural,
    crate::types::Error => Type,
);

pub fn decode_expression<'brand, I: Iterator<Item = u8>, J: Jet>(
    ctx: &types::Context<'brand>,
    bits: &mut BitIter<I>,
) -> Result<ArcNode<'brand>, Error> {
    let profile = crate::jet::profile::<J>();
    let mut size = 64;
    loop {
        let (mut data, available) = bits.prefix(size);
        let count = read_dag_length(&data, available)?.min(available / 2);
        let mut rows = vec![codec::EMPTY_WIRE; count];
        let mut hidden = vec![[0; 32]; count.min(data.len() / 32)];

        match decode_rows(&mut data, profile, &mut rows, &mut hidden) {
            Err(CodecError::Eof | CodecError::Workspace) if available == size * 8 => {
                size *= 2;
                continue;
            }
            Err(CodecError::Eof) => return Err(truncated(&data, profile, available)),
            Err(CodecError::Hidden) if super::both_hidden(&data, &rows, profile) => {
                return Err(Error::BothChildrenHidden);
            }
            Err(e) => return Err(map_error(e)),
            Ok(()) => {}
        }

        // A prefix can include bits from the next expression or zeroes added
        // by the byte collector. Advance only after verifying the exact end.
        let len = measure_consumed_bits(&data, profile)?;
        if len > available {
            return Err(truncated(&data, profile, available));
        }
        bits.nth(len - 1).ok_or(Error::EndOfStream)?;
        check_hidden_sharing(&rows, &hidden)?;
        return build::<J>(ctx, &rows, &hidden, &data, |_| None);
    }
}

fn read_dag_length(data: &[u8], available: usize) -> Result<usize, Error> {
    let mut header = codec::BitReader::new(0);
    match codec::decode_natural(&mut header, data) {
        Err(CodecError::Eof) => Err(natural_eof()),
        Ok(_) if header.pos > available as u64 => Err(natural_eof()),
        Ok(n) if n > codec::DAG_LEN_MAX => Err(Error::Natural(DecodeNaturalError::Overflow)),
        Ok(n) => Ok(n as usize),
        Err(e) => Err(map_error(e)),
    }
}

fn decode_rows(
    data: &mut [u8],
    profile: codec::Profile,
    rows: &mut [WireNode],
    hidden: &mut [[u8; 32]],
) -> Result<(), CodecError> {
    use codec::{Mode::Expression, decode_profile};
    let mut stack = vec![0; rows.len()];
    let mut decode =
        |bytes: &[u8]| decode_profile(bytes, Expression, profile, rows, hidden, &mut stack);
    let mut result = decode(data);
    let mut unary = Vec::new();
    if matches!(result, Err(CodecError::Reserved)) {
        unary = super::disconnects(data, profile, None)?;
        result = decode(data);
    }
    // The caller owns the suffix, so only record errors matter here.
    match result {
        Ok(_) | Err(CodecError::Padding | CodecError::TrailingBytes) => {}
        Err(e) => return Err(e),
    }
    for i in unary {
        rows[i].tag = super::UNARY_DISCONNECT;
    }
    Ok(())
}

fn measure_consumed_bits(data: &[u8], profile: codec::Profile) -> Result<usize, Error> {
    let bits = super::visit_tags(data, profile, codec::decode_natural, |_, _, _| Ok(()))
        .map_err(map_error)?;
    if bits.div_ceil(8) > data.len() as u64 {
        return Err(Error::EndOfStream);
    }
    usize::try_from(bits).map_err(|_| Error::EndOfStream)
}

fn check_hidden_sharing(rows: &[WireNode], hidden: &[[u8; 32]]) -> Result<(), Error> {
    let ids: Vec<_> = rows
        .iter()
        .filter(|n| n.tag == codec::HIDDEN)
        .map(|n| simplicity_core::merkle::hidden_identity_hash(hidden[n.left as usize]))
        .collect();
    crate::arena::check_sharing(&ids)
}

fn natural_eof() -> Error {
    Error::Natural(DecodeNaturalError::EndOfStream(
        crate::EarlyEndOfStreamError,
    ))
}

// The slice decoder reports a single EOF code. Recover the field context
// only on a truncated stream, using the same tag walk as unary disconnects.
fn truncated(data: &[u8], profile: codec::Profile, available: usize) -> Error {
    let mut error = Error::EndOfStream;
    let _ = super::visit_tags(
        data,
        profile,
        |reader, bytes| {
            if reader.pos > available as u64 {
                return Err(CodecError::Eof);
            }
            let n = codec::decode_natural(reader, bytes);
            if n == Err(CodecError::Eof) || reader.pos > available as u64 {
                error = natural_eof();
                return Err(CodecError::Eof);
            }
            n
        },
        |_, _, _| Ok(()),
    );
    error
}

fn map_error(error: CodecError) -> Error {
    match error {
        CodecError::Jet => Error::InvalidJet,
        CodecError::WitnessWidth => Error::WitnessWidth,
        CodecError::Order | CodecError::Child => Error::NotInCanonicalOrder,
        CodecError::Hidden => Error::HiddenNode,
        CodecError::Range | CodecError::Offset => Error::Natural(DecodeNaturalError::Overflow),
        _ => Error::EndOfStream,
    }
}

pub(crate) fn build<'brand, J: Jet>(
    ctx: &types::Context<'brand>,
    rows: &[WireNode],
    hidden: &[[u8; 32]],
    data: &[u8],
    witness: impl Fn(u32) -> Option<crate::Value>,
) -> Result<ArcNode<'brand>, Error> {
    use codec::*;
    // Hidden digests already live in the wire table. Keep just one optional
    // node pointer per row and look up a digest only when building an assertion.
    let mut nodes: Vec<Option<ArcNode>> = Vec::with_capacity(rows.len());
    let cmr = |i: usize| Cmr::from_byte_array(hidden[rows[i].left as usize]);
    for n in rows {
        if n.tag == HIDDEN {
            nodes.push(None);
            continue;
        }
        let (i, j) = (n.left as usize, n.right as usize);
        let child = |k: usize| nodes[k].as_ref().ok_or(Error::HiddenNode);
        let payload = || BitIter::byte_slice_window(data, i, data.len() * 8);
        let node = match n.tag {
            IDEN => ArcNode::iden(ctx),
            UNIT => ArcNode::unit(ctx),
            INJL => ArcNode::injl(child(i)?),
            INJR => ArcNode::injr(child(i)?),
            TAKE => ArcNode::take(child(i)?),
            DROP => ArcNode::drop_(child(i)?),
            COMP => ArcNode::comp(child(i)?, child(j)?)?,
            PAIR => ArcNode::pair(child(i)?, child(j)?)?,
            CASE => match (&nodes[i], &nodes[j]) {
                (Some(l), Some(r)) => ArcNode::case(l, r)?,
                (Some(l), None) => ArcNode::assertl(l, cmr(j))?,
                (None, Some(r)) => ArcNode::assertr(cmr(i), r)?,
                (None, None) => return Err(Error::BothChildrenHidden),
            },
            super::UNARY_DISCONNECT => ArcNode::disconnect(child(i)?, &None)?,
            DISCONNECT => ArcNode::disconnect(child(i)?, &Some(Arc::clone(child(j)?)))?,
            WITNESS => ArcNode::witness(ctx, witness(n.left)),
            FAIL => ArcNode::fail(ctx, payload().read_fail_entropy()?),
            WORD => ArcNode::const_word(ctx, Word::from_bits(&mut payload(), n.right)?),
            JET => ArcNode::jet(ctx, crate::jet::by_id::<J>(n.left)?.as_ref()),
            _ => return Err(Error::NotInCanonicalOrder),
        };
        nodes.push(Some(node));
    }
    nodes
        .pop()
        .ok_or(Error::EndOfStream)?
        .ok_or(Error::HiddenNode)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BitWriter, encode,
        jet::Core,
        node::{CommitNode, RedeemNode},
    };

    #[test]
    fn root_unit_to_unit_and_naturals() {
        let justjet = [0x6d, 0xb8, 0x80];
        types::Context::with_context(|ctx| {
            decode_expression::<_, Core>(&ctx, &mut BitIter::from(&justjet[..])).unwrap();
        });
        CommitNode::decode::<_, Core>(BitIter::from(&justjet[..])).unwrap_err();
        RedeemNode::decode::<_, _, Core>(BitIter::from(&justjet[..]), BitIter::from(&[][..]))
            .unwrap_err();

        for (natural, len, bitvec) in [
            (1usize, 1, [0x00u8].as_slice()),
            (2, 3, &[0x80]),
            (3, 3, &[0xa0]),
            (4, 6, &[0xc0]),
            (5, 6, &[0xc4]),
            (6, 6, &[0xc8]),
            (7, 6, &[0xcc]),
            (8, 7, &[0xd0]),
            (15, 7, &[0xde]),
            (16, 11, &[0xe0, 0x00]),
            (31, 11, &[0xe1, 0xe0]),
            (32, 12, &[0xe2, 0x00]),
            (32768, 23, &[0xef, 0x00, 0x00]),
            (65535, 23, &[0xef, 0xff, 0xfe]),
            (65536, 28, &[0xf0, 0x00, 0x00, 0x00]),
            (
                u32::MAX as usize - 1,
                43,
                &[0xf0, 0xff, 0xff, 0xff, 0xff, 0xc0],
            ),
            (u32::MAX as usize, 43, &[0xf0, 0xff, 0xff, 0xff, 0xff, 0xe0]),
        ] {
            let mut iter = BitIter::from(bitvec);
            assert_eq!(
                BitIter::new(bitvec[..bitvec.len() - 1].iter().copied())
                    .read_natural::<usize>(None),
                Err(DecodeNaturalError::EndOfStream(
                    crate::EarlyEndOfStreamError
                )),
            );
            assert_eq!(iter.clone().read_natural(None), Ok(natural));
            assert_eq!(iter.clone().read_natural::<u64>(None), Ok(natural as u64));
            assert_eq!(iter.clone().read_natural(Some(natural)), Ok(natural));
            assert_eq!(iter.clone().read_natural(Some(natural + 1)), Ok(natural));
            assert_eq!(
                iter.clone().read_natural(Some(natural - 1)),
                Err(DecodeNaturalError::BadIndex {
                    got: natural,
                    max: natural - 1
                })
            );
            assert_eq!(
                iter.clone().read_natural(Some(0u64)),
                Err(DecodeNaturalError::BadIndex {
                    got: natural,
                    max: 0
                })
            );
            assert_eq!(
                iter.read_natural::<u16>(None),
                u16::try_from(natural).map_err(|_| DecodeNaturalError::Overflow),
            );
            let mut sink = Vec::new();
            let mut w = BitWriter::from(&mut sink);
            encode::encode_natural(natural, &mut w).unwrap();
            w.flush_all().unwrap();
            assert_eq!((w.n_total_written(), sink.as_slice()), (len, bitvec));
        }

        let over = BitIter::from([0xf1u8, 0, 0, 0, 0, 0].as_slice());
        macro_rules! ov {
            ($($e:expr),+) => { $(assert_eq!($e, Err(DecodeNaturalError::Overflow));)+ };
        }
        ov!(
            over.clone().read_natural::<usize>(None),
            over.clone().read_natural::<u16>(None),
            over.clone().read_natural::<i32>(None),
            over.clone().read_natural::<u32>(None),
            over.clone().read_natural::<u64>(None),
            over.clone().read_natural(Some(0u8)),
            over.clone().read_natural(Some(0i32)),
            over.clone().read_natural(Some(0u32))
        );
    }

    #[test]
    fn word_width_and_payload_eof() {
        use codec::{Mode::Expression, Profile::Core, decode_profile};
        for n in 1..=33 {
            let mut data = [0; 4];
            let mut w = codec::BitWriter::new(0);
            codec::encode_natural(&mut w, &mut data, 1).unwrap();
            w.write(&mut data, codec::WORD >> 3, 2).unwrap();
            codec::encode_natural(&mut w, &mut data, n).unwrap();
            let bits = measure_consumed_bits(&data, Core(false));
            let mut rows = [codec::EMPTY_WIRE];
            let result =
                decode_profile(&data, Expression, Core(false), &mut rows, &mut [], &mut [0]);
            match n {
                33 => {
                    assert_eq!(result, Err(CodecError::Range));
                    assert!(matches!(
                        bits,
                        Err(Error::Natural(DecodeNaturalError::Overflow))
                    ));
                }
                6.. => {
                    assert_eq!(result, Err(CodecError::Eof));
                    assert!(matches!(bits, Err(Error::EndOfStream)));
                }
                _ => {
                    assert_eq!(bits.unwrap() as u64, w.pos + (1 << (n - 1)));
                    assert!(matches!(result, Ok(_) | Err(CodecError::TrailingBytes)));
                }
            }
        }
    }

    #[test]
    fn jet_lengths_match_every_catalog_entry() {
        use codec::{Mode::Expression, Profile, decode_profile, encode_profile};
        use simplicity_core::jets::{bitcoin, catalog, elements};

        for (profile, count) in [
            (Profile::Core(false), catalog::CORE_JET_COUNT),
            (Profile::Core(true), catalog::CORE_JET_COUNT),
            (Profile::Bitcoin, bitcoin::BITCOIN_JET_COUNT),
            (Profile::Elements, elements::ELEMENTS_JET_COUNT),
        ] {
            for id in 0..count as u32 {
                let jet = WireNode {
                    tag: codec::JET,
                    left: id,
                    right: 0,
                };
                let mut data = [0; 8];
                let mut stack = [0];
                let bits =
                    encode_profile(&[jet], &[], &[], Expression, profile, &mut stack, &mut data)
                        .unwrap() as usize;
                let bytes = &data[..bits.div_ceil(8)];
                let mut rows = [codec::EMPTY_WIRE];
                decode_profile(bytes, Expression, profile, &mut rows, &mut [], &mut stack).unwrap();
                assert_eq!(rows[0].left, id);
                assert_eq!(measure_consumed_bits(bytes, profile).unwrap(), bits);
                assert!(matches!(
                    measure_consumed_bits(&bytes[..bytes.len() - 1], profile),
                    Err(Error::EndOfStream)
                ));
            }
        }
    }

    #[test]
    fn measure_consumed_bits_matches_encode_and_window_boundaries() {
        use crate::{BitCollector, FailEntropy};
        use ArcNode as N;
        fn pair<'b>(l: &N<'b>, r: &N<'b>) -> N<'b> {
            N::pair(l, r).unwrap()
        }
        types::Context::with_context(|ctx| {
            let unit = || N::unit(&ctx);
            let hidden = Cmr::from_byte_array([0x42; 32]);
            let left = N::assertl(&N::take(&unit()), hidden).unwrap();
            let right = N::assertr(hidden, &N::drop_(&N::iden(&ctx))).unwrap();
            let case = N::case(&N::take(&N::iden(&ctx)), &N::drop_(&N::iden(&ctx))).unwrap();
            let w8 = N::const_word(&ctx, Word::u8(0xa5));
            let w32 = N::const_word(&ctx, Word::u32(0x1234_5678));
            let args = pair(&w32, &N::witness(&ctx, None));
            let mut expr = N::comp(&args, &N::jet(&ctx, &Core::Add32)).unwrap();
            for child in [
                N::comp(&pair(&N::injl(&unit()), &unit()), &left).unwrap(),
                N::comp(&pair(&N::injr(&unit()), &unit()), &right).unwrap(),
                N::comp(&pair(&N::injl(&w8), &w8), &case).unwrap(),
                N::const_word(&ctx, Word::u1(1)),
                N::fail(&ctx, FailEntropy::ZERO),
                N::disconnect(&pair(&unit(), &unit()), &Some(unit())).unwrap(),
                N::disconnect(&pair(&unit(), &unit()), &None).unwrap(),
            ] {
                expr = pair(&expr, &child);
            }

            let mut encoded = Vec::new();
            let exact_bits = expr.encode_without_witness(&mut encoded).unwrap();

            let profile = crate::jet::profile::<Core>();
            // encode_without_witness returns the core encoder's exact bit count.
            assert_eq!(
                measure_consumed_bits(&encoded, profile).unwrap(),
                exact_bits
            );

            // Decode from an unaligned window with non-zero trailing bits and bytes.
            let mut framed = Vec::new();
            let mut w = BitWriter::from(&mut framed);
            w.write_bits_be(0b101, 3).unwrap();
            for bit in BitIter::from(encoded.as_slice()).take(exact_bits) {
                w.write_bit(bit).unwrap();
            }
            w.write_bits_be(0b1111_1010_0101, 12).unwrap();
            w.flush_all().unwrap();

            let mut window = BitIter::byte_slice_window(&framed, 3, 3 + exact_bits + 12);
            let decoded = decode_expression::<_, Core>(&ctx, &mut window).unwrap();
            assert_eq!(decoded.cmr(), expr.cmr());
            assert_eq!(window.n_total_read(), exact_bits);
            assert_eq!(window.collect_bits(), (vec![0xfa, 0x50], 12));

            // Byte-aligned cuts have no synthetic padding, so only EOF is possible.
            for cut in 0..exact_bits {
                let mut truncated_iter = BitIter::byte_slice_window(&framed, 3, 3 + cut);
                let err = decode_expression::<_, Core>(&ctx, &mut truncated_iter).unwrap_err();
                assert_eq!(truncated_iter.n_total_read(), 0, "cut at {cut}");
                if cut.is_multiple_of(8) {
                    assert!(
                        matches!(
                            err,
                            Error::EndOfStream | Error::Natural(DecodeNaturalError::EndOfStream(_))
                        ),
                        "unexpected error at byte-aligned cut {cut}/{exact_bits}: {err:?}"
                    );
                }
            }
        });
    }
}
