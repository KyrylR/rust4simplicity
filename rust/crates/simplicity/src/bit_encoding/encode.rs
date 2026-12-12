// SPDX-License-Identifier: MIT OR Apache-2.0

//! # Encoding
//!
//! Bitwise encoding for Simplicity programs, witnesses, values, hashes, and naturals.

use crate::dag::{Dag, DagLike, SharingTracker, record_id};
use crate::node::{self, Inner};
use crate::{BitWriter, Cmr, Value};

use simplicity_core::codec::{self, Profile, WireNode};
use std::collections::HashMap;
use std::io;

#[derive(Copy, Clone)]
enum EncodeNode<'n, N: node::Marker> {
    Node(&'n node::Node<N>),
    Hidden(Cmr),
}

impl<N: node::Marker> EncodeNode<'_, N> {
    fn key(&self) -> Option<EncodeId<N>> {
        Some(match self {
            Self::Node(n) => EncodeId::Node(n.sharing_id()?),
            Self::Hidden(cmr) => EncodeId::Hidden(*cmr),
        })
    }
}

impl_dag_like!(impl [N: node::Marker] EncodeNode<'_, N> => Self {
    self => self;
    let Self::Node(node) = *self else {
        return Dag::Nullary;
    };
    match node.inner() {
        Inner::AssertL(l, r) => Dag::Binary(Self::Node(l), Self::Hidden(*r)),
        Inner::AssertR(l, r) => Dag::Binary(Self::Hidden(*l), Self::Node(r)),
        inner => inner.as_dag().map(Self::Node),
    }
});

#[derive(Clone, PartialEq, Eq, Hash)]
enum EncodeId<N: node::Marker> {
    Node(N::SharingId),
    Hidden(Cmr),
}

/// Shares nodes by sharing ID, and hidden nodes by their CMR.
#[derive(Clone)]
pub struct EncodeSharing<N: node::Marker> {
    map: HashMap<EncodeId<N>, usize>,
}

impl<N: node::Marker> Default for EncodeSharing<N> {
    fn default() -> Self {
        Self {
            map: HashMap::default(),
        }
    }
}

impl<N: node::Marker> SharingTracker<EncodeNode<'_, N>> for EncodeSharing<N> {
    fn record(&mut self, d: &EncodeNode<N>, index: usize) -> Option<usize> {
        record_id(&mut self.map, d.key()?, index)
    }

    fn seen_before(&self, d: &EncodeNode<N>) -> Option<usize> {
        self.map.get(&d.key()?).copied()
    }
}

/// Encode a Simplicity program to bits, without witness data. Returns the number of written bits.
pub fn encode_program<N: node::Marker>(
    program: &node::Node<N>,
    w: &mut BitWriter<&mut dyn io::Write>,
) -> io::Result<usize> {
    encode_wire(&Wire::from_program(program)?, w)
}

pub(crate) fn encode_wire(wire: &Wire, w: &mut BitWriter<&mut dyn io::Write>) -> io::Result<usize> {
    let mut bytes = vec![0; wire.data.len() + wire.hidden.len() * 32 + wire.rows.len() * 2 + 8];
    let len = loop {
        match codec::encode_profile(
            &wire.rows,
            &wire.hidden,
            &wire.data,
            codec::Mode::Expression,
            wire.profile,
            &mut vec![0; wire.rows.len()],
            &mut bytes,
        ) {
            Ok(len) => break len as usize,
            Err(codec::CodecError::Workspace) => bytes.resize(bytes.len() * 2, 0),
            Err(e) => return Err(io::Error::new(io::ErrorKind::InvalidData, format!("{e:?}"))),
        }
    };
    if !wire.disconnects.is_empty() {
        super::disconnects(&mut bytes, wire.profile, Some(&wire.disconnects))
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "disconnect encoding"))?;
    }
    for bit in crate::BitIter::from(bytes).take(len) {
        w.write_bit(bit)?;
    }
    Ok(len)
}

pub(crate) fn encode_program_with_witness<N: node::Marker<Witness = Value>>(
    program: &node::Node<N>,
    prog: &mut BitWriter<&mut dyn io::Write>,
    witness: &mut BitWriter<&mut dyn io::Write>,
) -> io::Result<(usize, usize)> {
    let mut witnesses = Vec::new();
    let wire = Wire::from_program_with(program, invalid_wire, |p, _, _| {
        if let Inner::Witness(v) = p.inner() {
            witnesses.push(v);
        }
        Ok(())
    })?;
    let program_bits = encode_wire(&wire, prog)?;
    prog.flush_all()?;
    let witness_bits = encode_witness(witnesses.into_iter(), witness)?;
    witness.flush_all()?;
    Ok((program_bits, witness_bits))
}

fn invalid_wire() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "invalid jet family or wire size",
    )
}

pub(crate) struct Wire {
    pub rows: Vec<WireNode>,
    pub hidden: Vec<[u8; 32]>,
    pub data: Vec<u8>,
    pub live: Vec<u32>,
    profile: Profile,
    disconnects: Vec<usize>,
}

impl Wire {
    pub fn from_program<N: node::Marker>(program: &node::Node<N>) -> io::Result<Self> {
        Self::from_program_with(program, invalid_wire, |_, _, _| Ok(()))
    }

    /// Traverse the program once in wire post-order, emitting each visible node
    /// with its live child indices in exact [`crate::dag::MaxSharing`] order.
    pub fn from_program_with<'a, N: node::Marker, E>(
        program: &'a node::Node<N>,
        invalid: impl Fn() -> E,
        mut on_node: impl FnMut(&'a node::Node<N>, u32, u32) -> Result<(), E>,
    ) -> Result<Self, E> {
        let (mut rows, mut hidden, mut data, mut live, mut disconnects) =
            (vec![], vec![], vec![], vec![], vec![]);
        let mut profile = None;
        for item in EncodeNode::Node(program).post_order_iter::<EncodeSharing<N>>() {
            let mut left = item.left_index.unwrap_or(0) as u32;
            let mut right = item.right_index.unwrap_or(0) as u32;
            let tag = match item.node {
                EncodeNode::Hidden(h) => {
                    live.push(u32::MAX);
                    left = hidden.len() as u32;
                    hidden.push(h.to_byte_array());
                    codec::HIDDEN
                }
                EncodeNode::Node(p) => {
                    let live_child = |idx: Option<usize>| match idx {
                        Some(i) if live[i] != u32::MAX => live[i],
                        _ => 0,
                    };
                    on_node(p, live_child(item.left_index), live_child(item.right_index))?;
                    live.push((rows.len() - hidden.len()) as u32);
                    match p.inner() {
                        Inner::Iden => codec::IDEN,
                        Inner::Unit => codec::UNIT,
                        Inner::InjL(_) => codec::INJL,
                        Inner::InjR(_) => codec::INJR,
                        Inner::Take(_) => codec::TAKE,
                        Inner::Drop(_) => codec::DROP,
                        Inner::Comp(..) => codec::COMP,
                        Inner::Pair(..) => codec::PAIR,
                        Inner::Case(..) | Inner::AssertL(..) | Inner::AssertR(..) => codec::CASE,
                        Inner::Disconnect(..) if item.right_index.is_none() => {
                            disconnects.push(rows.len());
                            codec::TAKE
                        }
                        Inner::Disconnect(..) => codec::DISCONNECT,
                        Inner::Witness(_) => codec::WITNESS,
                        Inner::Jet(j) => {
                            let (family, id) =
                                crate::jet::identify(j.as_ref()).map_err(|_| invalid())?;
                            if profile.is_some_and(|old| {
                                std::mem::discriminant(&old) != std::mem::discriminant(&family)
                            }) {
                                return Err(invalid());
                            }
                            profile = Some(family);
                            left = id;
                            codec::JET
                        }
                        Inner::Word(word) => {
                            left = crate::arena::append(&mut data, word.as_value())
                                .map_err(|_| invalid())?;
                            right = word.n() as u32;
                            codec::WORD
                        }
                        Inner::Fail(entropy) => {
                            left = data
                                .len()
                                .checked_mul(8)
                                .and_then(|n| n.try_into().ok())
                                .ok_or_else(&invalid)?;
                            data.extend(entropy.as_ref());
                            codec::FAIL
                        }
                    }
                }
            };
            rows.push(WireNode { tag, left, right });
        }
        Ok(Self {
            rows,
            hidden,
            data,
            live,
            profile: profile.unwrap_or(Profile::Core(false)),
            disconnects,
        })
    }
}

/// Encode witness data to bits. Returns the number of written bits.
pub fn encode_witness<'a, W: io::Write, I>(
    mut witness: I,
    w: &mut BitWriter<W>,
) -> io::Result<usize>
where
    I: Iterator<Item = &'a Value> + Clone,
{
    witness.try_fold(0, |acc, v| Ok(acc + encode_value(v, w)?))
}

/// Encode a value to bits.
pub fn encode_value<W: io::Write>(value: &Value, w: &mut BitWriter<W>) -> io::Result<usize> {
    let start = w.n_total_written();
    for bit in value.iter_compact() {
        w.write_bit(bit)?;
    }
    Ok(w.n_total_written() - start)
}

/// Encode a hash to bits.
pub fn encode_hash<W: io::Write>(h: &[u8], w: &mut BitWriter<W>) -> io::Result<usize> {
    io::Write::write_all(w, h)?;
    Ok(h.len() * 8)
}

/// Encode a positive integer to bits.
pub fn encode_natural<W: io::Write>(n: usize, w: &mut BitWriter<W>) -> io::Result<usize> {
    assert!(n > 0, "Zero cannot be encoded");
    if n > i32::MAX as usize {
        let width = n.ilog2() as usize;
        w.write_bit(true)?;
        return Ok(1 + encode_natural(width, w)? + w.write_bits_be(n as u64, width)?);
    }
    let mut data = [0; 8];
    let mut cursor = codec::BitWriter::new(0);
    codec::encode_natural(&mut cursor, &mut data, n as u32).expect("positive 31-bit natural");
    w.write_bits_be(
        u64::from_be_bytes(data) >> (64 - cursor.pos),
        cursor.pos as usize,
    )
}

#[cfg(test)]
#[test]
fn encode_decode_natural() {
    for n in 1..1000 {
        let sink = crate::write_to_vec(|w| encode_natural(n, w));
        assert_eq!(
            crate::BitIter::from(sink)
                .read_natural::<usize>(None)
                .unwrap(),
            n
        );
    }
}
