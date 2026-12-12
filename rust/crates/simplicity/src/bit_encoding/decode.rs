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
        let mut header = codec::BitReader::new(0);
        let mut count = match codec::decode_natural(&mut header, &data) {
            Err(CodecError::Eof) => return Err(natural_eof()),
            Ok(_) if header.pos as usize > available => return Err(natural_eof()),
            Ok(n) => n as usize,
            Err(e) => return Err(map_error(e)),
        };
        if count > codec::DAG_LEN_MAX as usize {
            return Err(Error::Natural(DecodeNaturalError::Overflow));
        }
        count = count.min(available / 2);
        let mut rows = vec![codec::EMPTY_WIRE; count];
        let mut hidden = vec![[0; 32]; count.min(data.len() / 32)];
        let mut stack = vec![0; count];
        let mut decode = |data: &[u8]| {
            codec::decode_profile(
                data,
                codec::Mode::Expression,
                profile,
                &mut rows,
                &mut hidden,
                &mut stack,
            )
        };
        let mut result = decode(&data);
        let mut unary = Vec::new();
        if matches!(result, Err(CodecError::Reserved)) {
            result = super::disconnects(&mut data, profile, None).and_then(|indices| {
                unary = indices;
                decode(&data)
            });
        }
        match result {
            Err(CodecError::Eof | CodecError::Workspace) if available >= size * 8 => {
                size *= 2;
                continue;
            }
            Err(CodecError::Eof) => return Err(truncated(&mut data, profile, available)),
            Err(CodecError::Hidden)
                if rows.iter().any(|n| n.tag == codec::HIDDEN)
                    && super::both_hidden(&data, &rows, profile) =>
            {
                return Err(Error::BothChildrenHidden);
            }
            Ok(_) | Err(CodecError::Padding | CodecError::TrailingBytes) => {}
            Err(e) => return Err(map_error(e)),
        }
        let len = codec::encode_profile(
            &rows,
            &hidden,
            &data,
            codec::Mode::Expression,
            profile,
            &mut stack,
            &mut vec![0; data.len()],
        )
        .map_err(map_error)? as usize;
        if len > available {
            return Err(truncated(&mut data, profile, available));
        }
        if len > 0 {
            bits.nth(len - 1).ok_or(Error::EndOfStream)?;
        }
        for i in unary {
            rows[i].tag = super::UNARY_DISCONNECT;
        }
        let ids: Vec<_> = rows
            .iter()
            .filter(|n| n.tag == codec::HIDDEN)
            .map(|n| simplicity_core::merkle::hidden_identity_hash(hidden[n.left as usize]))
            .collect();
        crate::arena::check_sharing(&ids)?;
        return build::<J>(ctx, &rows, &hidden, &data, |_| None);
    }
}

fn natural_eof() -> Error {
    Error::Natural(DecodeNaturalError::EndOfStream(
        crate::EarlyEndOfStreamError,
    ))
}

// The slice decoder reports a single EOF code. Recover the field context
// only on a truncated stream, using the same tag walk as unary disconnects.
fn truncated(data: &mut [u8], profile: codec::Profile, available: usize) -> Error {
    let mut error = Error::EndOfStream;
    let _ = super::visit_tags(
        data,
        profile,
        |reader, bytes| {
            if reader.pos as usize > available {
                return Err(CodecError::Eof);
            }
            let n = codec::decode_natural(reader, bytes);
            if n == Err(CodecError::Eof) || reader.pos as usize > available {
                error = natural_eof();
                return Err(CodecError::Eof);
            }
            n
        },
        |_, _, _, _| Ok(()),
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
}
