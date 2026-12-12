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

struct DecodedPrefix {
    data: Vec<u8>,
    rows: Vec<WireNode>,
    hidden: Vec<[u8; 32]>,
    unary_disconnects: Vec<usize>,
    consumed_bits: usize,
}

enum PrefixAttempt {
    NeedMoreBytes,
    Decoded(DecodedPrefix),
}

pub fn decode_expression<'brand, I: Iterator<Item = u8>, J: Jet>(
    ctx: &types::Context<'brand>,
    bits: &mut BitIter<I>,
) -> Result<ArcNode<'brand>, Error> {
    let profile = crate::jet::profile::<J>();
    let mut window_bytes = 64;
    let mut decoded = loop {
        let (data, available) = bits.prefix(window_bytes);
        match decode_prefix_with_disconnects(data, available, window_bytes * 8, profile)? {
            PrefixAttempt::NeedMoreBytes => window_bytes *= 2,
            PrefixAttempt::Decoded(decoded) => break decoded,
        }
    };

    if decoded.consumed_bits > 0 {
        bits.nth(decoded.consumed_bits - 1)
            .ok_or(Error::EndOfStream)?;
    }
    for i in decoded.unary_disconnects {
        decoded.rows[i].tag = super::UNARY_DISCONNECT;
    }
    check_hidden_sharing(&decoded.rows, &decoded.hidden)?;
    build::<J>(ctx, &decoded.rows, &decoded.hidden, &decoded.data, |_| None)
}

fn read_dag_length(data: &[u8], available: usize) -> Result<usize, Error> {
    let mut header = codec::BitReader::new(0);
    let count = match codec::decode_natural(&mut header, data) {
        Err(CodecError::Eof) => return Err(natural_eof()),
        Ok(_) if header.pos > available as u64 => return Err(natural_eof()),
        Ok(n) => n as usize,
        Err(e) => return Err(map_error(e)),
    };
    if count > codec::DAG_LEN_MAX as usize {
        return Err(Error::Natural(DecodeNaturalError::Overflow));
    }
    Ok(count)
}

fn decode_prefix_with_disconnects(
    mut data: Vec<u8>,
    available: usize,
    window_bits: usize,
    profile: codec::Profile,
) -> Result<PrefixAttempt, Error> {
    let count = read_dag_length(&data, available)?.min(available / 2);
    let mut rows = vec![codec::EMPTY_WIRE; count];
    let mut hidden = vec![[0; 32]; count.min(data.len() / 32)];
    let mut stack = vec![0; count];

    let mut result = codec::decode_profile(
        &data,
        codec::Mode::Expression,
        profile,
        &mut rows,
        &mut hidden,
        &mut stack,
    );
    let mut unary_disconnects = Vec::new();
    if matches!(result, Err(CodecError::Reserved)) {
        result = super::disconnects(&mut data, profile, None).and_then(|indices| {
            unary_disconnects = indices;
            codec::decode_profile(
                &data,
                codec::Mode::Expression,
                profile,
                &mut rows,
                &mut hidden,
                &mut stack,
            )
        });
    }

    match result {
        Err(CodecError::Eof | CodecError::Workspace) if available >= window_bits => {
            return Ok(PrefixAttempt::NeedMoreBytes);
        }
        Err(CodecError::Eof) => return Err(truncated(&data, profile, available)),
        Err(CodecError::Hidden)
            if rows.iter().any(|n| n.tag == codec::HIDDEN)
                && super::both_hidden(&data, &rows, profile) =>
        {
            return Err(Error::BothChildrenHidden);
        }
        Ok(_) | Err(CodecError::Padding | CodecError::TrailingBytes) => {}
        Err(e) => return Err(map_error(e)),
    }

    let consumed_bits = measure_consumed_bits(&data, profile)?;
    if consumed_bits > available {
        return Err(truncated(&data, profile, available));
    }

    Ok(PrefixAttempt::Decoded(DecodedPrefix {
        data,
        rows,
        hidden,
        unary_disconnects,
        consumed_bits,
    }))
}

fn measure_consumed_bits(data: &[u8], profile: codec::Profile) -> Result<usize, Error> {
    let bits = super::visit_tags(data, profile, codec::decode_natural, |_, _, _| Ok(()))
        .map_err(map_error)?;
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
    enum Converted<'a> {
        Node(ArcNode<'a>),
        Hidden(Cmr),
    }
    use Converted::{Hidden, Node};
    impl<'a> Converted<'a> {
        fn get(&self) -> Result<&ArcNode<'a>, Error> {
            match self {
                Node(n) => Ok(n),
                Hidden(_) => Err(Error::HiddenNode),
            }
        }
    }
    let mut nodes: Vec<Converted> = Vec::with_capacity(rows.len());
    for n in rows {
        let (i, j) = (n.left as usize, n.right as usize);
        let payload = || BitIter::byte_slice_window(data, i, data.len() * 8);
        nodes.push(match n.tag {
            IDEN => Node(ArcNode::iden(ctx)),
            UNIT => Node(ArcNode::unit(ctx)),
            INJL => Node(ArcNode::injl(nodes[i].get()?)),
            INJR => Node(ArcNode::injr(nodes[i].get()?)),
            TAKE => Node(ArcNode::take(nodes[i].get()?)),
            DROP => Node(ArcNode::drop_(nodes[i].get()?)),
            COMP => Node(ArcNode::comp(nodes[i].get()?, nodes[j].get()?)?),
            PAIR => Node(ArcNode::pair(nodes[i].get()?, nodes[j].get()?)?),
            CASE => match (&nodes[i], &nodes[j]) {
                (Node(l), Node(r)) => Node(ArcNode::case(l, r)?),
                (Node(l), Hidden(h)) => Node(ArcNode::assertl(l, *h)?),
                (Hidden(h), Node(r)) => Node(ArcNode::assertr(*h, r)?),
                _ => return Err(Error::BothChildrenHidden),
            },
            super::UNARY_DISCONNECT => Node(ArcNode::disconnect(nodes[i].get()?, &None)?),
            DISCONNECT => Node(ArcNode::disconnect(
                nodes[i].get()?,
                &Some(Arc::clone(nodes[j].get()?)),
            )?),
            WITNESS => Node(ArcNode::witness(ctx, witness(n.left))),
            FAIL => Node(ArcNode::fail(ctx, payload().read_fail_entropy()?)),
            HIDDEN => Hidden(Cmr::from_byte_array(hidden[i])),
            WORD => Node(ArcNode::const_word(
                ctx,
                Word::from_bits(&mut payload(), n.right)?,
            )),
            JET => Node(ArcNode::jet(ctx, crate::jet::by_id::<J>(n.left)?.as_ref())),
            _ => return Err(Error::NotInCanonicalOrder),
        });
    }
    nodes
        .last()
        .ok_or(Error::EndOfStream)?
        .get()
        .map(Arc::clone)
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
    fn measure_consumed_bits_matches_encode_and_window_boundaries() {
        use crate::{BitCollector, FailEntropy, encode::Wire};

        type N<'b> = Arc<ConstructNode<'b>>;
        types::Context::with_context(|ctx| {
            let u = N::unit(&ctx);
            let id = N::iden(&ctx);
            let w1 = N::const_word(&ctx, Word::u1(1));
            let w8 = N::const_word(&ctx, Word::u8(0xa5));
            let w32 = N::const_word(&ctx, Word::u32(0x1234_5678));
            let wit = N::witness(&ctx, None);
            let fail = N::fail(&ctx, FailEntropy::ZERO);
            let add = N::comp(&N::pair(&w32, &wit).unwrap(), &N::jet(&ctx, &Core::Add32)).unwrap();
            let hidden = Cmr::from_byte_array([0x42; 32]);
            let assertl = N::assertl(&N::take(&u), hidden).unwrap();
            let assertr = N::assertr(hidden, &N::drop_(&id)).unwrap();
            let case = N::case(&N::take(&N::iden(&ctx)), &N::drop_(&N::iden(&ctx))).unwrap();
            let binary_disc = N::disconnect(
                &N::pair(&N::unit(&ctx), &N::unit(&ctx)).unwrap(),
                &Some(N::unit(&ctx)),
            )
            .unwrap();
            let unary_disc =
                N::disconnect(&N::pair(&N::unit(&ctx), &N::unit(&ctx)).unwrap(), &None).unwrap();
            let left_branch = N::comp(
                &N::pair(&N::injl(&N::unit(&ctx)), &N::unit(&ctx)).unwrap(),
                &assertl,
            )
            .unwrap();
            let right_branch = N::comp(
                &N::pair(&N::injr(&N::unit(&ctx)), &N::unit(&ctx)).unwrap(),
                &assertr,
            )
            .unwrap();
            let case_branch = N::comp(&N::pair(&N::injl(&w8), &w8).unwrap(), &case).unwrap();
            let expr = N::pair(
                &N::pair(&add, &N::pair(&left_branch, &right_branch).unwrap()).unwrap(),
                &N::pair(
                    &N::pair(&case_branch, &N::pair(&w1, &fail).unwrap()).unwrap(),
                    &N::pair(&binary_disc, &unary_disc).unwrap(),
                )
                .unwrap(),
            )
            .unwrap();

            let mut encoded = Vec::new();
            let exact_bits = expr.encode_without_witness(&mut encoded).unwrap();

            let profile = crate::jet::profile::<Core>();
            let wire = Wire::from_program(&expr).unwrap();
            let reencoded_bits = codec::encode_profile(
                &wire.rows,
                &wire.hidden,
                &wire.data,
                codec::Mode::Expression,
                profile,
                &mut vec![0; wire.rows.len()],
                &mut vec![0; encoded.len() + 8],
            )
            .unwrap() as usize;
            assert_eq!(exact_bits, reencoded_bits);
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

            // Every strict prefix must fail; byte-aligned cuts have no synthetic zero-padding
            // bits so they always report an end-of-stream error directly.
            for cut in 0..exact_bits {
                let mut truncated_iter = BitIter::byte_slice_window(&framed, 3, 3 + cut);
                let err = decode_expression::<_, Core>(&ctx, &mut truncated_iter).unwrap_err();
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

            // Unary disconnect followed by a case with two hidden children still reports BothChildrenHidden.
            let unary_then_both_hidden = crate::write_to_vec(|w| {
                encode::encode_natural(4, w)?;
                w.write_bits_be(u64::from(codec::UNIT), 5)?;
                w.write_bits_be(u64::from(crate::bit_encoding::UNARY_DISCONNECT), 5)?;
                encode::encode_natural(1, w)?;
                w.write_bits_be(u64::from(codec::HIDDEN >> 1), 4)?;
                encode::encode_hash(&[0x11; 32], w)?;
                w.write_bits_be(u64::from(codec::CASE), 5)?;
                encode::encode_natural(1, w)?;
                encode::encode_natural(1, w)
            });
            assert!(matches!(
                decode_expression::<_, Core>(&ctx, &mut BitIter::from(unary_then_both_hidden)),
                Err(Error::BothChildrenHidden)
            ));
        });
    }
}
