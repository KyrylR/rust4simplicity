// SPDX-License-Identifier: MIT OR Apache-2.0

//! Encode Simplicity programs, witnesses, values, hashes and positive integers.

use std::collections::HashMap;
use std::io;

use simplicity_core::codec::{self, Profile, WireNode};

use crate::dag::{Dag, DagLike, SharingTracker, record_id};
use crate::node::{self, Inner};
use crate::{BitIter, BitWriter, Cmr, Value};

/// Share visible nodes by sharing ID and hidden nodes by CMR.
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

/// Encode the program without witnesses and return the number of bits written.
pub fn encode_program<N: node::Marker>(
    program: &node::Node<N>,
    w: &mut BitWriter<&mut dyn io::Write>,
) -> io::Result<usize> {
    encode_wire(&Wire::from_program(program)?, w)
}

/// Encode the witnesses in order and return the number of bits written.
pub fn encode_witness<'a, W: io::Write, I>(
    mut witness: I,
    w: &mut BitWriter<W>,
) -> io::Result<usize>
where
    I: Iterator<Item = &'a Value> + Clone,
{
    witness.try_fold(0, |acc, v| Ok(acc + encode_value(v, w)?))
}

/// Write the compact encoding of a value and return its bit length.
pub fn encode_value<W: io::Write>(value: &Value, w: &mut BitWriter<W>) -> io::Result<usize> {
    let start = w.n_total_written();
    for bit in value.iter_compact() {
        w.write_bit(bit)?;
    }
    Ok(w.n_total_written() - start)
}

/// Write a hash and return its bit length.
pub fn encode_hash<W: io::Write>(h: &[u8], w: &mut BitWriter<W>) -> io::Result<usize> {
    io::Write::write_all(w, h)?;
    Ok(h.len() * 8)
}

/// Encode a positive integer and return its bit length.
pub fn encode_natural<W: io::Write>(n: usize, w: &mut BitWriter<W>) -> io::Result<usize> {
    assert!(n > 0, "Zero cannot be encoded");

    if n > i32::MAX as usize {
        let width = n.ilog2() as usize;
        w.write_bit(true)?;
        let prefix = 1 + encode_natural(width, w)?;
        return Ok(prefix + w.write_bits_be(n as u64, width)?);
    }

    let mut data = [0; 8];
    let mut cursor = codec::BitWriter::new(0);
    codec::encode_natural(&mut cursor, &mut data, n as u32).expect("positive 31-bit natural");
    w.write_bits_be(
        u64::from_be_bytes(data) >> (64 - cursor.pos),
        cursor.pos as usize,
    )
}

#[derive(Default)]
pub(crate) struct Wire {
    pub rows: Vec<WireNode>,
    pub hidden: Vec<[u8; 32]>,
    pub data: Vec<u8>,
    pub live: Vec<u32>,
    profile: Option<Profile>,
    disconnects: Vec<usize>,
}

impl Wire {
    pub fn from_program<N: node::Marker>(program: &node::Node<N>) -> io::Result<Self> {
        Self::from_program_with(program, invalid_wire, |_, _, _| Ok(()))
    }

    /// Visit the program once in wire post-order.
    /// Report visible nodes and their live child indices in [`crate::dag::MaxSharing`] order.
    pub fn from_program_with<'a, N: node::Marker, E>(
        program: &'a node::Node<N>,
        invalid: impl Fn() -> E,
        mut on_node: impl FnMut(&'a node::Node<N>, u32, u32) -> Result<(), E>,
    ) -> Result<Self, E> {
        let mut wire = Self::default();

        for item in EncodeNode::Node(program).post_order_iter::<EncodeSharing<N>>() {
            let row = match item.node {
                EncodeNode::Hidden(h) => {
                    wire.live.push(u32::MAX);
                    let left = wire.hidden.len() as u32;
                    wire.hidden.push(h.to_byte_array());
                    WireNode {
                        tag: codec::HIDDEN,
                        left,
                        right: 0,
                    }
                }
                EncodeNode::Node(p) => {
                    let live_child = |idx: Option<usize>| {
                        idx.map(|i| wire.live[i])
                            .filter(|&i| i != u32::MAX)
                            .unwrap_or(0)
                    };
                    on_node(p, live_child(item.left_index), live_child(item.right_index))?;
                    wire.live.push((wire.rows.len() - wire.hidden.len()) as u32);
                    wire.node_row(p, item.left_index, item.right_index, &invalid)?
                }
            };
            wire.rows.push(row);
        }

        Ok(wire)
    }

    fn node_row<N: node::Marker, E>(
        &mut self,
        node: &node::Node<N>,
        left_index: Option<usize>,
        right_index: Option<usize>,
        invalid: &impl Fn() -> E,
    ) -> Result<WireNode, E> {
        let mut left = left_index.unwrap_or(0) as u32;
        let mut right = right_index.unwrap_or(0) as u32;

        let tag = match node.inner() {
            Inner::Iden => codec::IDEN,
            Inner::Unit => codec::UNIT,
            Inner::InjL(_) => codec::INJL,
            Inner::InjR(_) => codec::INJR,
            Inner::Take(_) => codec::TAKE,
            Inner::Drop(_) => codec::DROP,
            Inner::Comp(..) => codec::COMP,
            Inner::Pair(..) => codec::PAIR,
            Inner::Case(..) | Inner::AssertL(..) | Inner::AssertR(..) => codec::CASE,
            Inner::Disconnect(..) if right_index.is_none() => {
                self.disconnects.push(self.rows.len());
                codec::TAKE
            }
            Inner::Disconnect(..) => codec::DISCONNECT,
            Inner::Witness(_) => codec::WITNESS,
            Inner::Jet(j) => {
                let (family, id) = crate::jet::identify(j.as_ref()).map_err(|_| invalid())?;
                if let Some(old) = self.profile
                    && std::mem::discriminant(&old) != std::mem::discriminant(&family)
                {
                    return Err(invalid());
                }
                self.profile = Some(family);
                left = id;
                codec::JET
            }
            Inner::Word(word) => {
                left =
                    crate::arena::append(&mut self.data, word.as_value()).map_err(|_| invalid())?;
                right = word.n() as u32;
                codec::WORD
            }
            Inner::Fail(entropy) => {
                left = crate::arena::bit_offset(&self.data).ok_or_else(invalid)?;
                self.data.extend(entropy.as_ref());
                codec::FAIL
            }
        };

        Ok(WireNode { tag, left, right })
    }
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

#[derive(Copy, Clone)]
enum EncodeNode<'n, N: node::Marker> {
    Node(&'n node::Node<N>),
    Hidden(Cmr),
}

impl<N: node::Marker> EncodeNode<'_, N> {
    fn key(&self) -> Option<EncodeId<N>> {
        match self {
            Self::Node(node) => node.sharing_id().map(EncodeId::Node),
            Self::Hidden(cmr) => Some(EncodeId::Hidden(*cmr)),
        }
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

fn encode_wire(wire: &Wire, w: &mut BitWriter<&mut dyn io::Write>) -> io::Result<usize> {
    let profile = wire.profile.unwrap_or(Profile::Core(false));
    let mut bytes = vec![0; wire.data.len() + wire.hidden.len() * 32 + wire.rows.len() * 2 + 8];
    let mut stack = vec![0; wire.rows.len()];

    let len = loop {
        match codec::encode_profile(
            &wire.rows,
            &wire.hidden,
            &wire.data,
            codec::Mode::Expression,
            profile,
            &mut stack,
            &mut bytes,
        ) {
            Ok(len) => break len as usize,
            Err(codec::CodecError::Workspace) => bytes.resize(bytes.len() * 2, 0),
            Err(e) => return Err(io::Error::new(io::ErrorKind::InvalidData, format!("{e:?}"))),
        }
    };

    if !wire.disconnects.is_empty() {
        super::disconnects(&mut bytes, profile, Some(&wire.disconnects))
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "disconnect encoding"))?;
    }

    for bit in BitIter::from(bytes).take(len) {
        w.write_bit(bit)?;
    }

    Ok(len)
}

fn invalid_wire() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "invalid jet family or wire size",
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_decode_natural() {
        for n in 1..1000 {
            let sink = crate::write_to_vec(|w| encode_natural(n, w));

            assert_eq!(BitIter::from(sink).read_natural::<usize>(None).unwrap(), n);
        }
    }
}
