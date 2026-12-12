// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::dag::{DagLike, InternalSharing, MaxSharing, NoSharing};
use crate::jet::Jet;
use crate::types::{Arrow, FinalArrow};
use crate::{Amr, BitIter, BitWriter, Cmr, DecodeError, Ihr, Imr, encode, types};

use super::{
    Construct, ConstructData, ConstructNode, Constructible, Converter, Inner, Marker, NoDisconnect,
    NoWitness, Node, Redeem, RedeemNode,
};

use std::io;
use std::sync::Arc;

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct Commit {
    never: std::convert::Infallible,
}

impl Marker for Commit {
    type CachedData = Arc<CommitData>;
    type Witness = NoWitness;
    type Disconnect = NoDisconnect;
    type SharingId = Ihr;

    fn compute_sharing_id(_: Cmr, cached_data: &Arc<CommitData>) -> Option<Ihr> {
        cached_data.ihr
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CommitData {
    arrow: FinalArrow,
    imr: Option<Imr>,
    amr: Option<Amr>,
    ihr: Option<Ihr>,
}

impl CommitData {
    /// Accessor for the node's arrow.
    pub fn arrow(&self) -> &FinalArrow {
        &self.arrow
    }

    /// Accessor for the node's IHR, if known.
    pub fn ihr(&self) -> Option<Ihr> {
        self.ihr
    }

    pub fn new(
        arrow: &Arrow,
        inner: Inner<&Arc<Self>, &NoDisconnect, &NoWitness>,
    ) -> Result<Self, types::Error> {
        Ok(Self::from_final(arrow.finalize()?, inner))
    }

    pub fn from_final(
        arrow: FinalArrow,
        inner: Inner<&Arc<Self>, &NoDisconnect, &NoWitness>,
    ) -> Self {
        let (imr, amr) = inner
            .map(|c| c.imr.zip(c.amr).map(|(i, a)| (&c.arrow, i, a)))
            .transpose()
            .and_then(|inner| {
                super::merkle_step(&arrow, inner.map_disconnect(|_| None).map_witness(|_| None))
            })
            .unzip();
        CommitData {
            imr,
            amr,
            ihr: imr.map(|imr| Ihr::from_imr(imr, &arrow)),
            arrow,
        }
    }
}

pub type CommitNode = Node<Commit>;

impl CommitNode {
    /// Accessor for the node's arrow.
    pub fn arrow(&self) -> &FinalArrow {
        &self.data.arrow
    }

    /// Accessor for the node's AMR, if known.
    pub fn amr(&self) -> Option<Amr> {
        self.data.amr
    }

    /// Accessor for the node's IHR, if known.
    pub fn ihr(&self) -> Option<Ihr> {
        self.data.ihr
    }

    /// Finalize a DAG without sharing, attaching witnesses and hiding branches.
    pub fn finalize<C: Converter<Commit, Redeem>>(
        &self,
        converter: &mut C,
    ) -> Result<Arc<RedeemNode>, C::Error> {
        self.convert::<NoSharing, Redeem, _>(converter)
    }

    /// Convert a [`CommitNode`] back to a [`ConstructNode`] by redoing type inference.
    pub fn unfinalize_types<'brand>(
        &self,
        inference_context: &types::Context<'brand>,
    ) -> Result<Arc<ConstructNode<'brand>>, types::Error> {
        self.convert_with::<MaxSharing<Commit>, Construct<'brand>, _>(
            |_, _| Ok(None),
            |_, _, _| Ok(None),
            |_, inner| {
                ConstructData::from_inner(
                    inference_context,
                    inner.map(|n| n.cached_data()).map_witness(Clone::clone),
                )
            },
        )
    }

    /// Decode a Simplicity program from bits, without witness data.
    pub fn decode<I: Iterator<Item = u8>, J: Jet>(
        bits: BitIter<I>,
    ) -> Result<Arc<Self>, DecodeError> {
        let program = types::Context::with_context(|ctx| {
            let construct =
                crate::ConstructNode::decode::<I, J>(&ctx, bits).map_err(DecodeError::Decode)?;
            construct.finalize_types().map_err(DecodeError::Type)
        })?;
        let ids: Vec<_> = program
            .as_ref()
            .post_order_iter::<InternalSharing>()
            .filter_map(|item| item.node.ihr().map(Ihr::to_byte_array))
            .collect();
        crate::arena::check_sharing(&ids).map_err(DecodeError::Decode)?;
        if !program.as_ref().is_shared_as::<MaxSharing<Commit>>() {
            return Err(DecodeError::Decode(crate::decode::Error::SharingNotMaximal));
        }
        Ok(program)
    }

    #[cfg(feature = "base64")]
    #[allow(clippy::should_implement_trait)] // returns Arc<Self>
    pub fn from_str(s: &str) -> Result<Arc<Self>, crate::ParseError> {
        Self::decode::<_, crate::jet::Core>(super::decode_base64(s)?)
            .map_err(crate::ParseError::Decode)
    }

    /// Encode a Simplicity expression to bits without any witness data.
    #[deprecated(since = "0.5.0", note = "use Self::encode_without_witness instead")]
    pub fn encode(&self, w: &mut BitWriter<&mut dyn io::Write>) -> io::Result<usize> {
        let bits = encode::encode_program(self, w)?;
        w.flush_all()?;
        Ok(bits)
    }

    /// Encode a Simplicity program to a vector of bytes, without any witness data.
    #[deprecated(since = "0.5.0", note = "use Self::to_vec_without_witness instead")]
    pub fn encode_to_vec(&self) -> Vec<u8> {
        self.to_vec_without_witness()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(feature = "human_encoding")]
    use crate::{BitMachine, Value, human_encoding::Forest, jet::CoreEnv, node::SimpleFinalizer};
    use crate::{decode::Error, jet::Core};

    #[cfg(feature = "human_encoding")]
    #[cfg_attr(not(feature = "base64"), allow(unused_variables))]
    #[track_caller]
    fn assert_program_deserializable<J: Jet>(
        prog_str: &str,
        prog_hex: &str,
        cmr_str: &str,
        b64_str: &str,
    ) -> Arc<CommitNode> {
        let prog_bytes = hex::decode_to_vec(prog_hex).unwrap();
        let forest = Forest::parse::<J>(prog_str).unwrap();
        assert_eq!(forest.roots().len(), 1);
        assert_eq!(forest.roots()["main"].to_vec_without_witness(), prog_bytes);
        let prog = CommitNode::decode::<_, J>(BitIter::from(prog_bytes.as_slice())).unwrap();
        assert_eq!(prog.cmr().to_string(), cmr_str);
        assert_eq!(prog.to_vec_without_witness(), prog_bytes);
        #[cfg(feature = "base64")]
        {
            assert_eq!(prog.to_string(), b64_str);
            assert_eq!(prog.display().program().to_string(), b64_str);
            assert_eq!(prog, CommitNode::from_str(b64_str).unwrap());
        }
        prog
    }

    // Pinned upstream rust-simplicity 0.10.0 invalid commit-encoding vectors.
    #[test]
    fn reject_invalid_commit_encodings() {
        for (prog_hex, err) in [
            ("a84810", Error::NotInCanonicalOrder),
            ("c1000620", Error::NotInCanonicalOrder),
            ("a94800", Error::NotInCanonicalOrder),
            (
                "36f56df77ef56df77ef56df77ef56df77ef56df77ef56df77ef56df77ef56df74e",
                Error::HiddenNode,
            ),
            (
                "aedbd5b7ddfbd5b7ddfbd5b7ddfbd5b7ddfbd5b7ddfbd5b7ddfbd5b7ddfbd5b7dde080",
                Error::HiddenNode,
            ),
            (
                "8dbd5b7ddfbd5b7ddfbd5b7ddfbd5b7ddfbd5b7ddfbd5b7ddfbd5b7ddfbd5b7dde10",
                Error::BothChildrenHidden,
            ),
            (
                "d6e9625662c9388a443185eec22b914887e1fd1857c28c4a28442fa8615ca76e8cf980c2189598b24e22910c617bb08ae45221f87f4615f0a3128a110bea185729dba33e60302c00d04820",
                Error::SharingNotMaximal,
            ),
            ("dae239a310420e057188a36dc4118080", Error::SharingNotMaximal),
            (
                "de870408e68c41083815c6228db710460200",
                Error::SharingNotMaximal,
            ),
        ] {
            let bytes = hex::decode_to_vec(prog_hex).unwrap();
            let got = CommitNode::decode::<_, Core>(BitIter::from(bytes)).unwrap_err();
            assert_eq!(got.to_string(), err.to_string(), "{prog_hex}");
        }
    }

    // Pinned upstream rust-simplicity 0.10.0 witness-sharing and issue #177 vectors.
    #[test]
    #[cfg(feature = "human_encoding")]
    fn shared_witnesses_and_regression_177() {
        assert_program_deserializable::<Core>(
            "main := witness",
            "38",
            "a0fc8debd6796917c86b77aded82e6c61649889ae8f2ed65b57b41aa9d90e375",
            "OA==",
        );
        for (src, hex_str, cmr, b64) in [
            (
                "wit1 := witness : 1 -> 2^32 wit2 := witness : 1 -> 2^32 \
                 wit_diff := comp (comp (pair wit1 wit2) jet_subtract_32) (drop iden) : 1 -> 2^32 \
                 diff_is_one := comp (pair wit_diff jet_one_32) jet_eq_32 : 1 -> 2 \
                 main := comp diff_is_one jet_verify : 1 -> 1",
                "dcee28e68c41083815c6228db710460200",
                "e7661630013b789c535146485c72001cad7eea92d04bc4135dc9c2d9e48093b7",
                "3O4o5oxBCDgVxiKNtxBGAgA=",
            ),
            (
                "wit1 := witness : 1 -> 2^32 wit2 := witness : 1 -> 2^32 \
                 compwit1 := comp iden wit1 compwit2 := comp iden wit2 \
                 wit_diff := comp (comp (pair compwit1 compwit2) jet_subtract_32) (drop iden) \
                 diff_is_one := comp (pair wit_diff jet_one_32) jet_eq_32 : 1 -> 2 \
                 main := comp diff_is_one jet_verify : 1 -> 1",
                "e02870438300ab9a310420e057188a36dc411808",
                "774105cb723e00ab3ac48452aa2dd3744999605393f0343eedc8c6387aa5b3c8",
                "4ChwQ4MAq5oxBCDgVxiKNtxBGAg=",
            ),
        ] {
            let prog = assert_program_deserializable::<Core>(src, hex_str, cmr, b64);
            let mut counter = 0..100;
            let final_prog = prog
                .finalize(&mut SimpleFinalizer::new(
                    (&mut counter).rev().map(Value::u32),
                ))
                .unwrap();
            assert_eq!(counter, 0..98);
            BitMachine::for_program(&final_prog)
                .unwrap()
                .exec(&final_prog, &CoreEnv::new())
                .unwrap();
        }

        let err_set = Forest::parse::<Core>("id := iden main := case (drop id) id").unwrap_err();
        let mut seen = (false, false);
        for err in err_set.iter() {
            match err {
                crate::human_encoding::Error::TypeCheck(e @ types::Error::Bind { .. }) => {
                    seen.0 = true;
                    let _ = e.to_string();
                }
                crate::human_encoding::Error::TypeCheck(e @ types::Error::OccursCheck { .. }) => {
                    seen.1 = true;
                    let _ = e.to_string();
                }
                x => panic!("unexpected error {x:?}"),
            }
        }
        assert_eq!(seen, (true, true));
    }
}
