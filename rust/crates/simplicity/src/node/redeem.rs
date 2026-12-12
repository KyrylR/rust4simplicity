// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::analysis::NodeBounds;
use crate::bit_machine::{ExecutionError, PruneTracker, SetTracker};
use crate::dag::{DagLike, InternalSharing, MaxSharing};
use crate::encode;
use crate::jet::{Jet, JetEnvironment};
use crate::types::{self, FinalArrow};
use crate::{Amr, BitIter, BitWriter, Cmr, DecodeError, Ihr, Imr, Value};

use super::{
    Commit, CommitData, CommitNode, Construct, ConstructData, ConstructNode, Constructible, Inner,
    Marker, NoDisconnect, NoWitness, Node,
};

use std::io;
use std::sync::Arc;

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct Redeem {
    never: std::convert::Infallible,
}

impl Marker for Redeem {
    type CachedData = Arc<RedeemData>;
    type Witness = Value;
    type Disconnect = Arc<RedeemNode>;
    type SharingId = Ihr;

    fn compute_sharing_id(_: Cmr, cached_data: &Arc<RedeemData>) -> Option<Ihr> {
        Some(cached_data.ihr)
    }
}

pub type RedeemNode = Node<Redeem>;

#[derive(Clone, Debug)]
pub struct RedeemData {
    amr: Amr,
    imr: Imr,
    ihr: Ihr,
    arrow: FinalArrow,
    bounds: NodeBounds,
}

impl PartialEq for RedeemData {
    fn eq(&self, other: &Self) -> bool {
        self.ihr == other.ihr
    }
}
impl Eq for RedeemData {}

impl std::hash::Hash for RedeemData {
    fn hash<H: std::hash::Hasher>(&self, hasher: &mut H) {
        self.ihr.hash(hasher)
    }
}

impl RedeemData {
    pub fn new(arrow: FinalArrow, inner: Inner<&Arc<Self>, &Arc<Self>, Value>) -> Self {
        let bounds = match &inner {
            Inner::Iden => NodeBounds::iden(arrow.source.bit_width()),
            Inner::Unit => NodeBounds::unit(),
            Inner::InjL(c) => NodeBounds::injl(c.bounds),
            Inner::InjR(c) => NodeBounds::injr(c.bounds),
            Inner::Take(c) => NodeBounds::take(c.bounds),
            Inner::Drop(c) => NodeBounds::drop(c.bounds),
            Inner::Comp(l, r) => NodeBounds::comp(l.bounds, r.bounds, l.arrow.target.bit_width()),
            Inner::Case(l, r) => NodeBounds::case(l.bounds, r.bounds),
            Inner::AssertL(l, _) => NodeBounds::assertl(l.bounds),
            Inner::AssertR(_, r) => NodeBounds::assertr(r.bounds),
            Inner::Pair(l, r) => NodeBounds::pair(l.bounds, r.bounds),
            Inner::Disconnect(l, r) => NodeBounds::disconnect(
                l.bounds,
                r.bounds,
                l.arrow.target.bit_width() - r.arrow.source.bit_width(),
                l.arrow.source.bit_width(),
                l.arrow.target.bit_width(),
            ),
            Inner::Witness(_) => NodeBounds::witness(arrow.target.bit_width()),
            Inner::Fail(_) => NodeBounds::fail(),
            Inner::Jet(j) => NodeBounds::jet(j.as_ref()),
            Inner::Word(w) => NodeBounds::const_word(w),
        };
        let (imr, amr) = super::merkle_step(
            &arrow,
            inner
                .map(|c| (&c.arrow, c.imr, c.amr))
                .map_disconnect(|c| Some((&c.arrow, c.imr, c.amr)))
                .map_witness(Some),
        )
        .expect("redeem disconnect and witness are populated");

        RedeemData {
            amr,
            imr,
            ihr: Ihr::from_imr(imr, &arrow),
            arrow,
            bounds,
        }
    }
}

impl RedeemNode {
    pub fn imr(&self) -> Imr {
        self.data.imr
    }

    /// Accessor for the node's AMR.
    pub fn amr(&self) -> Amr {
        self.data.amr
    }

    /// Accessor for the node's IHR.
    pub fn ihr(&self) -> Ihr {
        self.data.ihr
    }

    /// Accessor for the node's type arrow.
    pub fn arrow(&self) -> &FinalArrow {
        &self.data.arrow
    }

    /// Accessor for the node's bit machine bounds.
    pub fn bounds(&self) -> NodeBounds {
        self.data.bounds
    }

    /// Convert a [`RedeemNode`] back to a [`CommitNode`] by forgetting witnesses and cached data.
    pub fn unfinalize(&self) -> Result<Arc<CommitNode>, types::Error> {
        self.convert_with::<MaxSharing<Redeem>, Commit, _>(
            |_, _| Ok(NoWitness),
            |_, _, _| Ok(NoDisconnect),
            |d, inner| {
                Ok(Arc::new(CommitData::from_final(
                    d.node.data.arrow.shallow_clone(),
                    inner.map(|n| n.cached_data()),
                )))
            },
        )
    }

    /// Convert a [`RedeemNode`] back into a [`ConstructNode`].
    pub fn to_construct_node<'brand>(
        &self,
        inference_context: &types::Context<'brand>,
    ) -> Arc<ConstructNode<'brand>> {
        match self.convert_with::<InternalSharing, Construct<'brand>, std::convert::Infallible>(
            |_, w| Ok(Some(w.clone())),
            |_, right, _| Ok(right.cloned()),
            |_, inner| {
                Ok(ConstructData::from_inner(
                    inference_context,
                    inner.map(|n| n.cached_data()).map_witness(Clone::clone),
                )
                .expect("types were already finalized"))
            },
        ) {
            Ok(node) => node,
        }
    }

    /// Prune the redeem program for `env`, hiding unexecuted `case` branches and checking consensus validity.
    pub fn prune<JE: JetEnvironment>(&self, env: &JE) -> Result<Arc<RedeemNode>, ExecutionError> {
        self.prune_with_tracker(env, &mut SetTracker::default())
    }

    /// Prune the redeem program with a custom [`PruneTracker`] (see [`Self::prune`]).
    pub fn prune_with_tracker<JE: JetEnvironment, T: PruneTracker>(
        &self,
        env: &JE,
        tracker: &mut T,
    ) -> Result<Arc<RedeemNode>, ExecutionError> {
        super::prune::prune(self, env, tracker)
    }

    /// Decode a Simplicity program from bits, including the witness data.
    pub fn decode<I1, I2, J: Jet>(
        program: BitIter<I1>,
        mut witness: BitIter<I2>,
    ) -> Result<Arc<Self>, DecodeError>
    where
        I1: Iterator<Item = u8>,
        I2: Iterator<Item = u8>,
    {
        let program: Arc<Self> = types::Context::with_context(|ctx| {
            let construct =
                crate::ConstructNode::decode::<_, J>(&ctx, program).map_err(DecodeError::Decode)?;
            construct
                .set_arrow_to_program()
                .map_err(DecodeError::Type)?;
            let mut width = 0;
            construct.to_redeem(
                DecodeError::Type,
                || DecodeError::DisconnectRedeemTime,
                |node, _| {
                    let ty = node.arrow().target.finalize().map_err(DecodeError::Type)?;
                    width = crate::arena::add_witness_width(width, ty.bit_width())
                        .ok_or(DecodeError::Decode(crate::decode::Error::WitnessWidth))?;
                    Value::from_compact_bits(&mut witness, &ty)
                        .map_err(|e| DecodeError::Decode(e.into()))
                },
            )
        })?;
        witness
            .close()
            .map_err(|e| DecodeError::Decode(crate::decode::Error::BitIter(e)))?;
        let ids: Vec<_> = program
            .as_ref()
            .post_order_iter::<InternalSharing>()
            .map(|item| item.node.ihr().to_byte_array())
            .collect();
        crate::arena::check_sharing(&ids).map_err(DecodeError::Decode)?;
        Ok(program)
    }

    #[cfg(feature = "base64")]
    #[allow(clippy::should_implement_trait)] // returns Arc<Self>
    pub fn from_str<J: Jet>(prog: &str, wit: &str) -> Result<Arc<Self>, crate::ParseError> {
        let prog_iter = super::decode_base64(prog)?;
        let wit_iter = BitIter::from(hex::decode_to_vec(wit).map_err(crate::ParseError::Hex)?);
        Self::decode::<_, _, J>(prog_iter, wit_iter).map_err(crate::ParseError::Decode)
    }

    /// Encode the program and witness data to bits, returning the total number of written bits.
    #[deprecated(since = "0.5.0", note = "use Self::encode_with_witness instead")]
    pub fn encode(
        &self,
        prog: &mut BitWriter<&mut dyn io::Write>,
        witness: &mut BitWriter<&mut dyn io::Write>,
    ) -> io::Result<usize> {
        let program_bits = encode::encode_program(self, prog)?;
        prog.flush_all()?;
        let witness_bits = encode::encode_witness(
            self.post_order_iter::<MaxSharing<Redeem>>()
                .into_witnesses(),
            witness,
        )?;
        witness.flush_all()?;
        Ok(program_bits + witness_bits)
    }

    /// Encode the program and witness data to byte vectors.
    #[deprecated(since = "0.5.0", note = "use Self::to_vec_with_witness instead")]
    pub fn encode_to_vec(&self) -> (Vec<u8>, Vec<u8>) {
        self.to_vec_with_witness()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BitMachine;
    #[cfg(feature = "human_encoding")]
    use crate::human_encoding::Forest;
    use crate::jet::{Core, CoreEnv};
    use crate::node::{CoreConstructible, SimpleFinalizer};

    #[cfg_attr(not(feature = "base64"), allow(unused_variables))]
    #[track_caller]
    fn check_vec<J: Jet>(prog: &str, wit: &str, cmr: &str, amr: &str, ihr: &str, b64: &str) {
        let pb = hex::decode_to_vec(prog).unwrap();
        let wb = hex::decode_to_vec(wit).unwrap();
        let p =
            RedeemNode::decode::<_, _, J>(BitIter::from(&pb[..]), BitIter::from(&wb[..])).unwrap();
        assert_eq!(p.cmr().to_string(), cmr);
        assert_eq!(p.amr().to_string(), amr);
        assert_eq!(p.ihr().to_string(), ihr);
        assert_eq!(p.to_vec_with_witness(), (pb, wb));
        #[cfg(feature = "base64")]
        {
            let d = p.display();
            assert_eq!(p.to_string(), b64);
            assert_eq!(d.program().to_string(), b64);
            assert_eq!(d.witness().to_string(), wit);
        }
    }

    #[test]
    fn redeem_encode_decode_vectors() {
        let eq = CommitNode::decode::<_, Core>(BitIter::from(
            [0xcd, 0xdc, 0x51, 0xb6, 0xe2, 0x08, 0xc0, 0x40].as_slice(),
        ))
        .unwrap();
        let fin = eq
            .finalize(&mut SimpleFinalizer::new(std::iter::repeat(Value::u32(
                0xDEAD_BEEF,
            ))))
            .unwrap();
        assert_eq!(
            fin.to_vec_with_witness(),
            (
                vec![0xc9, 0xc4, 0x6d, 0xb8, 0x82, 0x30, 0x10],
                vec![0xde, 0xad, 0xbe, 0xef]
            )
        );

        let dec = |p: &[u8], w: &[u8]| {
            RedeemNode::decode::<_, _, Core>(BitIter::from(p), BitIter::from(w))
        };
        assert_eq!(
            dec(&[0xc1, 0x08, 0x04, 0x00], &[]).unwrap_err().to_string(),
            DecodeError::Decode(crate::decode::Error::SharingNotMaximal).to_string()
        );
        assert!(matches!(
            dec(&[0x24], &[0x00]),
            Err(DecodeError::Decode(crate::decode::Error::BitIter(
                crate::BitIterCloseError::TrailingBytes { first_byte: 0 }
            )))
        ));

        for (p, w, c, a, i, b) in [
            (
                "c9c46db8823010",
                "deadbeef",
                "ee2d966aeccfba7f1f1e54bc130237a6ae575db9c1132193d513aeb14b18151a",
                "1f98ab7a78af799dc2efd3f4288a5934f288a73502b79db581eaf7342798a415",
                "ce44dd4dfa9589ee67ad70fd1122421baf0b37b2b18d244702c93a9cf032dd17",
                "ycRtuIIwEA==",
            ),
            (
                "c100000100",
                "",
                "8a54101335ca2cf7e933d74cdb15f99becc4e540799ba5e2d19c00c9d7219e71",
                "74e868bd640c250bc45522085158a9723fc7e277bb16a8d582c4012ebbb1f6f1",
                "39b8f72bd1539de87d26673890603d6548cfc8b68571d996bdf9b1d8b557bd35",
                "wQAAAQA=",
            ),
            (
                "cd24084b6f56df77ef56df77ef56df77ef56df77ef56df77ef56df77ef56df77ef56df77860180",
                "",
                "abdd773fc7a503908739b4a63198416fdd470948830cb5a6516b98fe0a3bfa85",
                "1362ee53ae75218ed51dc4bd46cdbfa585f934ac6c6c3ff787e27dce91ccd80b",
                "251c6778129e0f12da3f2388ab30184e815e9d9456b5931e54802a6715d9ca42",
                "zSQIS29W33fvVt9371bfd+9W33fvVt9371bfd+9W33fvVt93hgGA",
            ),
            (
                "cd25086deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef4860180",
                "",
                "f6c678dfb180b94567a9d524e05fbc893f6905e0e3db931ff01dc2701e783d4c",
                "212d4fa3dbe2b33db1e11bb6f4cc973be5de0896a3775387a06056483b8feb0f",
                "7a583edcc733b6bba66998110be403ac61fab2d93fc09ba3c84ab2509b538043",
                "zSUIberb7v3q2+796tvu/erb7v3q2+796tvu/erb7v3q2+70hgGA",
            ),
            (
                "c502062410",
                "",
                "afe8f5f8bd3f64bfa51d2f29ffa22523604d9654c0d9862dbf2dc67ba097cbb2",
                "15239708cb7b448cedc6a0b6401dce86ed74084056dd95831928860dd0c3ca67",
                "9cdacb48b16e108ccbd6bcbce459a64056df285c2dc6e02dca6d13c4b1530fb0",
                "xQIGJBA=",
            ),
        ] {
            check_vec::<Core>(p, w, c, a, i, b);
        }
        #[cfg(feature = "elements")]
        for (p, w, c, a, i, b) in [
            (
                "d36900000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63470702c0e28d8810",
                "00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63db868d45a0bc1d1901302bc87a871cf158e2bde2cfa645a895c1b45d68ea24c0",
                "f3cd4537d7ebb201732203195b30b549b8dc0c2c6257b3a0d53bedb08ea02874",
                "107fa80454ed0f2d95d7c18d307912b1497505b98de47198fee23b5018efa544",
                "d52021c638ba742a90bead9b3055efd66091fb50bb131aa8b10eb7c13ef464d1",
                "02kAAAAAAAAAAAAAADt4zlY/iaDtlBT1qiitDZbWeV+cY0cHAsDijYgQ",
            ),
            (
                "c90920749040",
                "",
                "b689bdee289c8dd4e2e283358d187813363d441776cf826dafc27cc8a81ec441",
                "3c68660a1afde7982ce4aa9d499ad382bc32f5f9ad894a5e915f76e66303a25b",
                "85313720ee43ae0ee03f88b05e6d9e4494308c6897bdeb3e93b94559c3317484",
                "yQkgdJBA",
            ),
            (
                "c6d5f261140324b1862092689f0bf13aa4536a63908b06df33610c03e22779c06df20000000000000000000000000000000000000000000000000000000000000000e28d8c0400",
                "e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca821525f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0",
                "8a9e97676b24be7797d9ee0bf32dd76bcd78028e973025f785eae8dc91c8a0da",
                "ec97c8774cb6bfb381fdbbcc8d964380fb3a3b45779322624490d6231ae777a4",
                "ad7c38b16b9129646dc89b52cff144de94a80e383c4983b53de65e3575abcf38",
                "xtXyYRQDJLGGIJJonwvxOqRTamOQiwbfM2EMA+InecBt8gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA4o2MBAA=",
            ),
        ] {
            check_vec::<crate::jet::Elements>(p, w, c, a, i, b);
        }
    }

    #[cfg(feature = "human_encoding")]
    fn parse_unpruned<J: Jet>(s: &str, wit: &[(&str, Value)]) -> Arc<RedeemNode> {
        let map = wit
            .iter()
            .map(|(k, v)| (Arc::from(*k), v.clone()))
            .collect();
        types::Context::with_context(|ctx| {
            Forest::parse::<J>(s)
                .unwrap()
                .to_witness_node(&ctx, &map)
                .unwrap()
                .finalize_unpruned()
                .unwrap()
        })
    }

    #[test]
    #[cfg(feature = "human_encoding")]
    fn prune_sharing_and_hidden_witness() {
        let env = CoreEnv::new();
        let u = parse_unpruned::<Core>(
            "main := comp (pair (pair (injl unit) unit) (pair (injr unit) unit)) \
             (comp (pair (take (case unit unit)) (drop (case unit unit))) unit)",
            &[],
        );
        assert!(!u.as_ref().is_shared_as::<MaxSharing<Redeem>>());
        let p = u.prune(&env).unwrap();
        let n_int = p.as_ref().post_order_iter::<InternalSharing>().count();
        let n_max = p.as_ref().post_order_iter::<MaxSharing<Redeem>>().count();
        assert_eq!(n_int, n_max);
        assert!(p.as_ref().is_shared_as::<MaxSharing<Redeem>>());
        assert_eq!(
            p.prune(&env).unwrap().to_vec_with_witness(),
            p.to_vec_with_witness()
        );

        let wit = [("wit1", Value::u1(0)), ("wit2", Value::u8(7))];
        let hdr = "wit1 := witness : 1 -> 2 wit2 := witness : 1 -> 2^8 input := pair wit1 wit2 : 1 -> 2 * 2^8";
        let tail = "(comp (pair iden iden) (comp jet_eq_8 jet_verify)) main := comp input (case skip read) : 1 -> 1";
        for mid in [
            "proj := drop iden skip := comp proj unit read := comp proj",
            "skip := comp (drop iden) unit read := comp (drop iden)",
        ] {
            let u = parse_unpruned::<Core>(&format!("{hdr} {mid} {tail}"), &wit);
            let p = u.prune(&env).unwrap();
            assert_eq!(p.cmr(), u.cmr());
            assert_eq!(
                p.encode_with_witness(&mut vec![], &mut vec![]).unwrap().1,
                1
            );
            let (pb, wb) = p.to_vec_with_witness();
            let d = RedeemNode::decode::<_, _, Core>(BitIter::from(pb), BitIter::from(wb)).unwrap();
            assert_eq!(d.ihr(), p.ihr());
        }
    }

    #[test]
    #[cfg(all(feature = "elements", feature = "human_encoding"))]
    fn prune_product_and_sum_types() {
        use crate::{jet::Elements, jet::elements::ElementsEnv, types::Final};
        let env = ElementsEnv::dummy();
        let prod_src = |ty, proc| {
            format!(
                "wit1 := witness : 1 -> 2 wit2 := witness : 1 -> {ty} input := pair wit1 wit2 : 1 -> 2 * ({ty}) \
                 process := {proc} : 2 * ({ty}) -> 2 main := comp input comp process jet_verify : 1 -> 1"
            )
        };
        let sum_src = |ty, proc| {
            format!(
                "wit1 := witness : 1 -> {ty} input := pair wit1 unit : 1 -> ({ty}) * 1 \
                 process := {proc} : ({ty}) * 1 -> 2 main := comp input comp process jet_verify : 1 -> 1"
            )
        };
        let (p_full, s_full) = (
            prod_src(
                "2^64 * 2^64",
                "case (drop take jet_is_zero_64) (drop drop jet_is_zero_64)",
            ),
            sum_src(
                "2^64 + 2^64",
                "case (take jet_is_zero_64) (take jet_is_zero_64)",
            ),
        );
        let z = Value::u64(0);
        let zz = Value::product(z.clone(), z.clone());
        for (src, sw, exp, ew) in [
            (
                &p_full,
                vec![("wit1", Value::u1(0)), ("wit2", zz.clone())],
                prod_src(
                    "2^64 * 1",
                    "assertl (drop take jet_is_zero_64) #{drop drop jet_is_zero_64}",
                ),
                vec![
                    ("wit1", Value::u1(0)),
                    ("wit2", Value::product(z.clone(), Value::unit())),
                ],
            ),
            (
                &p_full,
                vec![("wit1", Value::u1(1)), ("wit2", zz)],
                prod_src(
                    "1 * 2^64",
                    "assertr #{drop take jet_is_zero_64} (drop drop jet_is_zero_64)",
                ),
                vec![
                    ("wit1", Value::u1(1)),
                    ("wit2", Value::product(Value::unit(), z.clone())),
                ],
            ),
            (
                &s_full,
                vec![("wit1", Value::left(z.clone(), Final::u64()))],
                sum_src(
                    "2^64 + 1",
                    "assertl (take jet_is_zero_64) #{take jet_is_zero_64}",
                ),
                vec![("wit1", Value::left(z.clone(), Final::unit()))],
            ),
            (
                &s_full,
                vec![("wit1", Value::right(Final::unit(), z.clone()))],
                sum_src(
                    "1 + 2^64",
                    "assertr #{take jet_is_zero_64} (take jet_is_zero_64)",
                ),
                vec![("wit1", Value::right(Final::unit(), z))],
            ),
        ] {
            let (u, e) = (
                parse_unpruned::<Elements>(src, &sw),
                parse_unpruned::<Elements>(&exp, &ew),
            );
            let o1 = BitMachine::for_program(&u).unwrap().exec(&u, &env).unwrap();
            let p = u.prune(&env).unwrap();
            assert_eq!(p.ihr(), e.ihr());
            assert_eq!(
                o1,
                BitMachine::for_program(&p).unwrap().exec(&p, &env).unwrap()
            );
        }
    }

    #[test]
    fn prune_ihr_edge_cases_and_non_program() {
        use crate::bit_machine::{ExecTracker, FrameIter, NodeOutput};
        type N<'b> = Arc<ConstructNode<'b>>;
        let env = CoreEnv::new();
        let check = |u: &RedeemNode| {
            let p = u.prune(&env).unwrap();
            assert_eq!(p.cmr(), u.cmr());
            let (pb, wb) = p.to_vec_with_witness();
            let d = RedeemNode::decode::<_, _, Core>(BitIter::from(pb), BitIter::from(wb)).unwrap();
            BitMachine::for_program(&d).unwrap().exec(&d, &env).unwrap();
        };
        fn comp<'b>(a: &N<'b>, b: &N<'b>) -> N<'b> {
            N::comp(a, b).unwrap()
        }
        fn pair<'b>(a: &N<'b>, b: &N<'b>) -> N<'b> {
            N::pair(a, b).unwrap()
        }
        fn case<'b>(a: &N<'b>, b: &N<'b>) -> N<'b> {
            N::case(a, b).unwrap()
        }
        fn build(f: for<'b> fn(&types::Context<'b>) -> N<'b>) -> Arc<RedeemNode> {
            types::Context::with_context(|ctx| f(&ctx).finalize_unpruned().unwrap())
        }
        fn pin<'b>(ctx: &types::Context<'b>, node: &N<'b>) -> N<'b> {
            let (u, id) = (N::unit(ctx), N::iden(ctx));
            let body = N::case(&u, &N::take(&N::jet(ctx, &Core::Verify))).unwrap();
            N::comp(node, &N::comp(&N::pair(&id, &id).unwrap(), &body).unwrap()).unwrap()
        }

        // Equal IHRs with differing case branch coverage
        check(&build(|ctx| {
            let u = || N::unit(ctx);
            let (g1, g2) = (N::injl(&u()), N::injl(&u()));
            let mk = |g| comp(&pair(&N::iden(ctx), g), &case(&u(), &u()));
            let b = pair(
                &comp(&N::injl(&u()), &mk(&g1)),
                &comp(&N::injr(&u()), &mk(&g2)),
            );
            comp(&pair(&b, &comp(&N::injl(&u()), &pin(ctx, &g1))), &u())
        }));

        // Equal IHRs with differently typed children
        check(&build(|ctx| {
            let u = || N::unit(ctx);
            let (a1, a2) = (N::injl(&u()), N::injl(&u()));
            let p = pair(&comp(&a1, &u()), &comp(&a2, &u()));
            comp(&pair(&p, &pin(ctx, &a1)), &u())
        }));

        // Case and assertion sharing one IHR in both orders
        for case_first in [true, false] {
            let p = types::Context::with_context(|ctx| {
                let u = || N::unit(&ctx);
                let inp = pair(&N::injl(&u()), &u());
                let tu = N::take(&u());
                let c = comp(&inp, &case(&u(), &tu));
                let a = comp(&inp, &N::assertl(&u(), tu.cmr()).unwrap());
                let both = if case_first {
                    pair(&c, &a)
                } else {
                    pair(&a, &c)
                };
                comp(&both, &u()).finalize_unpruned().unwrap()
            });
            check(&p);
        }

        // Tracker omitting an executed branch must fail rather than return an invalid program
        struct NoRight(SetTracker);
        impl ExecTracker for NoRight {
            fn visit_node(&mut self, n: &RedeemNode, i: FrameIter, o: NodeOutput) {
                self.0.visit_node(n, i, o);
            }
        }
        impl PruneTracker for NoRight {
            fn contains_left(&self, _: Ihr) -> bool {
                true
            }
            fn contains_right(&self, _: Ihr) -> bool {
                false
            }
        }
        let u = build(|ctx| {
            comp(
                &pair(&N::injr(&N::unit(ctx)), &N::unit(ctx)),
                &case(&N::unit(ctx), &N::unit(ctx)),
            )
        });
        assert!(matches!(
            u.prune_with_tracker(&env, &mut NoRight(SetTracker::default())),
            Err(ExecutionError::PruningFailed)
        ));

        // Non-program expression keeps its arrow
        let expr = build(|ctx| N::injl(&N::unit(ctx)));
        let pruned = expr.prune(&env).unwrap();
        assert_eq!(pruned.arrow(), expr.arrow());
    }
}
