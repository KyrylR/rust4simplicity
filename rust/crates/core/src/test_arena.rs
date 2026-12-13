//! Type and node arena builder shared by the core unit tests.

use crate::admission::{HIDDEN_BOUNDS, consensus_bounds_into};
use crate::analysis::{NodeBounds, compute_bounds_into, total_cells, total_frames};
use crate::bit_machine::{
    CallStep, ExecError, Frame, exec_into, exec_into_bitcoin, exec_into_bitcoin_tracked,
    exec_into_elements, exec_into_elements_tracked,
};
use crate::codec::{
    BitReader, BitWriter, CodecError, EMPTY_WIRE, Mode, Profile, WireNode, decode_natural,
};
use crate::infer::{self, Branch, EMPTY_BRANCH, EMPTY_VAR, InferError, Lengths, PREDEFINED, Var};
use crate::jets::bitcoin::{
    BITCOIN_JET_CMRS, BITCOIN_JET_COSTS, BitcoinRun, bitcoin_jet_in_bits, bitcoin_jet_out_bits,
    exec_bitcoin_jet,
};
use crate::jets::core::{CORE_JET_CMRS, CORE_JET_COSTS, CORE_JET_COUNT, node_push_core_jet};
use crate::jets::elements::{
    Amount, ELEMENTS_JET_CMRS, ELEMENTS_JET_COSTS, ElementsRun, RawIssuance, elements_jet_in_bits,
    elements_jet_out_bits, exec_elements_jet,
};
use crate::jets::tx::OptHash;
use crate::node::*;
use crate::types::{TyEntry, ty_push_prod, ty_push_sum, ty_push_unit, ty_push_word, ty_unit_entry};

const TY_CAP: usize = 256 + 2 * CORE_JET_COUNT;
const NODE_CAP: usize = 256 + 8 * CORE_JET_COUNT;

/// Type roots for words of 1 through 256 bits, indexed by the width exponent.
pub(crate) const WORD_TMRS: [&str; 9] = [
    "885a22de3edb3f40db0609c24023303fec6787be4d4921e45ee9d983acb5d89d",
    "5522ba1c92894df25723cfeb5af259f4c55a5cfc8200d59bad0964997f9b2b04",
    "fa28ba9f0f07b4fae4dd8623614112ff3bafabe29c415d2e0c1ed3c4135128e0",
    "d343e4d5faa4cea44bb711ef4b1b96b7e0fb26cfa85a960439ba8458c0b6c5c3",
    "628c361f09cb2e5baad9c6b726a9fa95d1da67797ee24ccf01410c9793399500",
    "b1a9f9687833dc44bc8f17d3cbc255b7aa499a78fec85cc98a0c335c86ed26e9",
    "fd75bcd8cb55a5e424e09288ac8eb42942534ec1099b72bece0ea2c5479bf3e7",
    "e394d2a0516d738d6e0459b91bb0dd471d0daa779671a5313b62140ec70a226e",
    "e4c4728d876749bebe4d6297dfadd42ce26844500d96c5e9146157508eb9098f",
];

/// Reference values shared by direct Merkle computations and typed arena tests.
/// Each program vector lists its CMR, AMR and IHR in that order.
pub(crate) mod roots {
    pub(crate) const VERIFY_CMR: &str =
        "cdca2a05e52cefa59dc7a5b0dae22098fb896e3913bfdd446b594e1f9250783e";
    pub(crate) const EQ32_CMR: &str =
        "f5d6edc8b6164e125bbbef08c9e08a1e6fd492f5bdca6fdc8b5f5a6f05c5ab96";
    pub(crate) const HIDDEN_CMR: &str =
        "deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef";

    pub(crate) const SHARED_GRANDCHILD: [&str; 3] = [
        "8a54101335ca2cf7e933d74cdb15f99becc4e540799ba5e2d19c00c9d7219e71",
        "74e868bd640c250bc45522085158a9723fc7e277bb16a8d582c4012ebbb1f6f1",
        "39b8f72bd1539de87d26673890603d6548cfc8b68571d996bdf9b1d8b557bd35",
    ];

    pub(crate) const ASSERT_LEFT: [&str; 3] = [
        "abdd773fc7a503908739b4a63198416fdd470948830cb5a6516b98fe0a3bfa85",
        "1362ee53ae75218ed51dc4bd46cdbfa585f934ac6c6c3ff787e27dce91ccd80b",
        "251c6778129e0f12da3f2388ab30184e815e9d9456b5931e54802a6715d9ca42",
    ];

    pub(crate) const ASSERT_RIGHT: [&str; 3] = [
        "f6c678dfb180b94567a9d524e05fbc893f6905e0e3db931ff01dc2701e783d4c",
        "212d4fa3dbe2b33db1e11bb6f4cc973be5de0896a3775387a06056483b8feb0f",
        "7a583edcc733b6bba66998110be403ac61fab2d93fc09ba3c84ab2509b538043",
    ];

    pub(crate) const DISCONNECT: [&str; 3] = [
        "afe8f5f8bd3f64bfa51d2f29ffa22523604d9654c0d9862dbf2dc67ba097cbb2",
        "15239708cb7b448cedc6a0b6401dce86ed74084056dd95831928860dd0c3ca67",
        "9cdacb48b16e108ccbd6bcbce459a64056df285c2dc6e02dca6d13c4b1530fb0",
    ];

    pub(crate) const SHARED_WITNESS: [&str; 3] = [
        "ee2d966aeccfba7f1f1e54bc130237a6ae575db9c1132193d513aeb14b18151a",
        "1f98ab7a78af799dc2efd3f4288a5934f288a73502b79db581eaf7342798a415",
        "ce44dd4dfa9589ee67ad70fd1122421baf0b37b2b18d244702c93a9cf032dd17",
    ];
}

/// Default commitment for hidden assertion branches in arena tests.
pub(crate) const PRUNED: [u8; 32] = [0xaa; 32];
pub(crate) const ZERO_NODE: Node = Node {
    op: 0,
    left: 0,
    right: 0,
    src_ty: 0,
    tgt_ty: 0,
    aux0: 0,
    aux1: 0,
    aux2: 0,
};
pub(crate) const ZERO_ROOTS: NodeRoots = NodeRoots {
    cmr: [0; 32],
    imr: [0; 32],
    ihr: [0; 32],
    amr: [0; 32],
};
pub(crate) const ZERO_FRAME: Frame = Frame {
    start: 0,
    cursor: 0,
    end: 0,
    _pad: 0,
};
pub(crate) const ZERO_BOUNDS: NodeBounds = NodeBounds {
    extra_cells: 0,
    extra_frames: 0,
    cost: 0,
    max_stack: 0,
};
pub(crate) const ZERO_STEP: CallStep = CallStep { tag: 0, arg: 0 };
pub(crate) const ABSENT: OptHash = OptHash {
    present: false,
    digest: [0; 32],
};
pub(crate) const NO_ISSUANCE: RawIssuance<'static> = RawIssuance {
    blinding_nonce: [0; 32],
    asset_entropy: [0; 32],
    amount: Amount::None,
    inflation_keys: Amount::None,
    amount_range_proof: &[],
    inflation_keys_range_proof: &[],
};

pub(crate) struct Arena {
    pub(crate) tys: Vec<TyEntry>,
    pub(crate) tmrs: Vec<[u8; 32]>,
    pub(crate) ty_len: usize,
    pub(crate) nodes: Vec<Node>,
    pub(crate) roots: Vec<NodeRoots>,
    pub(crate) node_len: usize,
    pub(crate) one: u32,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Sizes {
    pub(crate) cell_bytes: usize,
    pub(crate) read_frames: usize,
    pub(crate) write_frames: usize,
    pub(crate) stack: usize,
    pub(crate) steps: u32,
}

macro_rules! try_push {
    ($arena:expr, $push:ident $(, $arg:expr)* $(,)?) => {
        $push(
            &$arena.tys, &$arena.tmrs, $arena.ty_len,
            &mut $arena.nodes, &mut $arena.roots, &mut $arena.node_len,
            $($arg,)*
        )
    };
}
pub(crate) use try_push;

macro_rules! push_fns {
    ($($name:ident($($arg:ident: $ty:ty),*) => $push:ident($($value:expr),*);)*) => {
        $(
            pub(crate) fn $name(&mut self $(, $arg: $ty)*) -> u32 {
                try_push!(self, $push $(, $value)*).unwrap()
            }
        )*
    };
}

pub(crate) struct JetTys {
    pub(crate) two: u32,
    pub(crate) w32: u32,
    pub(crate) w64: u32,
    pub(crate) w256: u32,
    pub(crate) w512: u32,
    pub(crate) arrows: [(u32, u32); CORE_JET_COUNT],
}

pub(crate) fn jet_tys(a: &mut Arena) -> JetTys {
    use crate::jets::catalog::{DESCS, SHAPES, TyShape};

    fn buffer(a: &mut Arena, words: &[u32]) -> u32 {
        let mut tail = a.sum(a.one, words[3]);
        for &word in &words[4..] {
            let chunk = a.sum(a.one, word);
            tail = a.prod(chunk, tail);
        }
        tail
    }

    let mut words = [0; 13];
    words[0] = a.sum(a.one, a.one);
    for i in 1..words.len() {
        words[i] = a.prod(words[i - 1], words[i - 1]);
    }
    let mut types = [0; SHAPES.len()];
    for (i, shape) in SHAPES.into_iter().enumerate() {
        types[i] = match shape {
            TyShape::Unit => a.one,
            TyShape::Word(n) => words[n as usize],
            TyShape::Buffer511 => buffer(a, &words[..=11]),
            TyShape::Ctx8 => {
                let b = buffer(a, &words[..=8]);
                let rest = a.prod(types[6], types[8]);
                a.prod(b, rest)
            }
            TyShape::Prod(l, r) => a.prod(types[l as usize], types[r as usize]),
            TyShape::Sum(l, r) => a.sum(types[l as usize], types[r as usize]),
        };
    }
    JetTys {
        two: types[0],
        w32: types[5],
        w64: types[6],
        w256: types[8],
        w512: types[9],
        arrows: DESCS.map(|d| (types[d.src as usize], types[d.tgt as usize])),
    }
}

impl Arena {
    pub(crate) fn new() -> Self {
        let mut a = Arena {
            tys: vec![ty_unit_entry(); TY_CAP],
            tmrs: vec![[0; 32]; TY_CAP],
            ty_len: 0,
            nodes: vec![ZERO_NODE; NODE_CAP],
            roots: vec![ZERO_ROOTS; NODE_CAP],
            node_len: 0,
            one: 0,
        };
        a.one = ty_push_unit(&mut a.tys, &mut a.tmrs, &mut a.ty_len).unwrap();
        a
    }

    pub(crate) fn sum(&mut self, l: u32, r: u32) -> u32 {
        ty_push_sum(&mut self.tys, &mut self.tmrs, &mut self.ty_len, l, r).unwrap()
    }

    pub(crate) fn prod(&mut self, l: u32, r: u32) -> u32 {
        ty_push_prod(&mut self.tys, &mut self.tmrs, &mut self.ty_len, l, r).unwrap()
    }

    pub(crate) fn word(&mut self, n: u32) -> u32 {
        ty_push_word(&mut self.tys, &mut self.tmrs, &mut self.ty_len, n).unwrap()
    }

    push_fns! {
        iden(a: u32) => node_push_iden(a);
        injl(t: u32, sum: u32) => node_push_injl(t, sum);
        injr(t: u32, sum: u32) => node_push_injr(t, sum);
        take(t: u32, prod: u32) => node_push_take(t, prod);
        drop(t: u32, prod: u32) => node_push_drop(t, prod);
        comp(s: u32, t: u32) => node_push_comp(s, t);
        case(s: u32, t: u32, prod: u32) => node_push_case(s, t, prod);
        assertl(s: u32, prod: u32) => node_push_assertl(s, &PRUNED, prod);
        assertr(t: u32, prod: u32) => node_push_assertr(&PRUNED, t, prod);
        pair(s: u32, t: u32, prod: u32) => node_push_pair(s, t, prod);
        disconnect(s: u32, t: u32, prod: u32) => node_push_disconnect(s, t, prod);
        witness(src: u32, tgt: u32, off: u32, len: u32) =>
            node_push_witness(src, tgt, off, len, &[0; 32]);
        fail(src: u32, tgt: u32) => node_push_fail(src, tgt, &[1; 32], &[2; 32]);
        jet(src: u32, tgt: u32, id: u32) => node_push_jet(src, tgt, id, &[4; 32]);
        unchecked_core_jet(src: u32, tgt: u32, id: u32) =>
            node_push_jet(src, tgt, id, &CORE_JET_CMRS[id as usize]);
    }

    pub(crate) fn unit(&mut self, a: u32) -> u32 {
        let one = self.one;
        try_push!(self, node_push_unit, a, one).unwrap()
    }

    pub(crate) fn const_word(&mut self, word_ty: u32, n: u32, off: u32) -> u32 {
        let one = self.one;
        try_push!(self, node_push_word, one, word_ty, n, off, &[3; 32]).unwrap()
    }

    pub(crate) fn core_jet(&mut self, src: u32, tgt: u32, id: u32) -> u32 {
        self.try_core_jet(src, tgt, id).unwrap()
    }

    pub(crate) fn try_core_jet(&mut self, src: u32, tgt: u32, id: u32) -> Result<u32, NodeError> {
        try_push!(self, node_push_core_jet, src, tgt, id)
    }

    pub(crate) fn node(&self, i: u32) -> Node {
        self.nodes[i as usize]
    }

    pub(crate) fn cmr(&self, i: u32) -> [u8; 32] {
        self.roots[i as usize].cmr
    }

    pub(crate) fn tmr(&self, i: u32) -> [u8; 32] {
        self.tmrs[i as usize]
    }

    pub(crate) fn roots(&self, i: u32) -> NodeRoots {
        self.roots[i as usize]
    }

    pub(crate) fn bounds(&self, jet_costs: &[u32]) -> Vec<NodeBounds> {
        let mut out = vec![ZERO_BOUNDS; self.node_len];
        compute_bounds_into(
            &self.tys,
            self.ty_len,
            &self.nodes,
            self.node_len,
            jet_costs,
            &mut out,
        )
        .unwrap();
        out
    }

    pub(crate) fn exact(&self, root: u32) -> Sizes {
        let b = self.bounds(&CORE_JET_COSTS)[root as usize];
        let cells = total_cells(&self.tys, self.ty_len, self.node(root), b).unwrap();
        let frames = total_frames(b).unwrap() as usize;
        Sizes {
            cell_bytes: cells.div_ceil(8) as usize,
            read_frames: frames,
            write_frames: frames,
            stack: b.max_stack as usize,
            steps: u32::MAX,
        }
    }

    pub(crate) fn run_sized(
        &self,
        root: u32,
        input: &[u8],
        witness: &[u8],
        words: &[u8],
        z: Sizes,
    ) -> Result<Vec<u8>, ExecError> {
        let mut cells = vec![0u8; z.cell_bytes];
        self.run_in(&mut cells, root, input, witness, words, z)
    }

    pub(crate) fn run_in(
        &self,
        cells: &mut [u8],
        root: u32,
        input: &[u8],
        witness: &[u8],
        words: &[u8],
        z: Sizes,
    ) -> Result<Vec<u8>, ExecError> {
        // A deliberately short cell buffer must reach the VM's own bounds check.
        for (byte, chunk) in cells.iter_mut().zip(input.chunks(8)) {
            for (offset, &bit) in chunk.iter().enumerate() {
                let mask = 0x80 >> offset;
                *byte = (*byte & !mask) | (u8::from(bit != 0) << (7 - offset));
            }
        }
        let mut read = vec![ZERO_FRAME; z.read_frames];
        let mut write = vec![ZERO_FRAME; z.write_frames];
        let mut stack = vec![ZERO_STEP; z.stack];
        let out = exec_into(
            &self.tys,
            self.ty_len,
            &self.nodes,
            &self.roots,
            self.node_len,
            root,
            witness,
            words,
            cells,
            &mut read,
            &mut write,
            &mut stack,
            z.steps,
        )?;
        assert_eq!((out.cursor, out.start), (out.end, input.len() as u32));
        Ok(cells_of(cells, out.start, out.end))
    }

    pub(crate) fn run(
        &self,
        root: u32,
        input: &[u8],
        witness: &[u8],
        words: &[u8],
    ) -> Result<Vec<u8>, ExecError> {
        self.run_sized(root, input, witness, words, self.exact(root))
    }
}

pub(crate) fn cells_of(cells: &[u8], start: u32, end: u32) -> Vec<u8> {
    (start..end)
        .map(|p| (cells[(p / 8) as usize] >> (7 - p % 8)) & 1)
        .collect()
}

pub(crate) fn bits(bytes: &[u8]) -> Vec<u8> {
    cells_of(bytes, 0, 8 * bytes.len() as u32)
}

pub(crate) fn bits_of(v: u64, n: u32) -> Vec<u8> {
    (0..n).rev().map(|i| ((v >> i) & 1) as u8).collect()
}

pub(crate) fn hex_vec(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0, "incomplete hex byte");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

pub(crate) fn hex32(s: &str) -> [u8; 32] {
    hex_vec(s).try_into().unwrap()
}

pub(crate) fn join(parts: &[&[u8]]) -> Vec<u8> {
    parts.concat()
}

pub(crate) fn words_bits(vs: &[u32]) -> Vec<u8> {
    vs.iter().flat_map(|&v| bits_of(v.into(), 32)).collect()
}

pub(crate) fn carry_word(carry: u8, word: u32) -> Vec<u8> {
    join(&[&[carry], &bits_of(word.into(), 32)])
}

pub(crate) fn abc_block() -> [u8; 64] {
    let mut abc = [0u8; 64];
    abc[..4].copy_from_slice(b"abc\x80");
    abc[63] = 24;
    abc
}

pub(crate) fn abc_digest() -> [u8; 32] {
    hex32("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
}

pub(crate) fn check_jet_codes(
    count: u32,
    missing_want: usize,
    enc: fn(&mut BitWriter, &mut [u8], u32) -> Result<(), CodecError>,
    dec: fn(&mut BitReader, &[u8]) -> Result<u32, CodecError>,
) {
    use std::collections::BTreeSet;
    let (mut codes, mut prefixes) = (BTreeSet::new(), BTreeSet::new());
    for id in 0..count {
        for off in 0..8 {
            let (mut buf, mut w, mut r) = ([0; 4], BitWriter::new(off), BitReader::new(off));
            enc(&mut w, &mut buf, id).unwrap();
            assert_eq!((dec(&mut r, &buf), w.pos), (Ok(id), r.pos));
            if off == 0 {
                let code = cells_of(&buf, 0, w.pos as u32);
                for n in 0..code.len() {
                    prefixes.insert(code[..n].to_vec());
                }
                assert!(codes.insert(code));
            }
        }
    }
    assert!(codes.is_disjoint(&prefixes));

    let check_error = |bits: &[u8], error| {
        let mut buf = [0; 4];
        let start = 32 - bits.len() as u64;
        let mut writer = BitWriter::new(start);
        for &bit in bits {
            writer.write(&mut buf, bit.into(), 1).unwrap();
        }
        let mut reader = BitReader::new(start);
        assert_eq!(dec(&mut reader, &buf), Err(error), "prefix {bits:?}");
        assert_eq!(reader.pos, 32);
    };
    let mut missing = 0;
    for prefix in &prefixes {
        check_error(prefix, CodecError::Eof);
        for bit in [0, 1] {
            let mut next = prefix.clone();
            next.push(bit);
            if !prefixes.contains(&next) && !codes.contains(&next) {
                check_error(&next, CodecError::Jet);
                missing += 1;
            }
        }
    }
    assert_eq!(missing, missing_want);
}

pub(crate) const fn raw(op: u32, left: u32, right: u32, src_ty: u32, tgt_ty: u32) -> Node {
    Node {
        op,
        left,
        right,
        src_ty,
        tgt_ty,
        ..ZERO_NODE
    }
}

pub(crate) const fn ty(tag: u32, left: u32, right: u32, bit_width: u32) -> TyEntry {
    TyEntry {
        tag,
        left,
        right,
        bit_width,
    }
}

pub(crate) fn wire_node(tag: u32, left: u32, right: u32) -> WireNode {
    WireNode { tag, left, right }
}

/// Scratch space shared by assembly, round-trip and pruning tests.
pub(crate) struct Scratch {
    pub(crate) wire: Vec<WireNode>,
    pub(crate) hidden: Vec<[u8; 32]>,
    pub(crate) vars: Vec<Var>,
    pub(crate) work: Vec<u32>,
    pub(crate) tree: Vec<Branch>,
    pub(crate) map: Vec<u32>,
}

impl Scratch {
    pub(crate) fn new(records: usize) -> Self {
        let variables = PREDEFINED as usize + 6 * records;
        Self {
            wire: vec![EMPTY_WIRE; records],
            hidden: vec![[0; 32]; records],
            vars: vec![EMPTY_VAR; variables],
            work: vec![0; 2 * variables + 2],
            tree: vec![EMPTY_BRANCH; variables],
            map: vec![0; records],
        }
    }

    pub(crate) fn build(
        &mut self,
        profile: Profile,
        program: &[u8],
        compact: &[u8],
        mode: Mode,
    ) -> Result<(Arena, Vec<u8>, Lengths), InferError> {
        let mut a = Arena::new();
        let mut bits = vec![0xff; 128];
        macro_rules! build {
            ($assemble:ident $(, $arg:expr)*) => {
                infer::$assemble(
                    program, compact, mode $(, $arg)*,
                    &mut self.wire, &mut self.hidden,
                    &mut self.vars, &mut self.work, &mut self.tree, &mut self.map,
                    &mut a.tys, &mut a.tmrs,
                    &mut a.nodes, &mut a.roots, &mut bits,
                )
            };
        }
        let lengths = match profile {
            Profile::Core(zero) => build!(decode_and_build_arena, zero, &[]),
            Profile::Bitcoin => build!(assemble_bitcoin_program_into),
            Profile::Elements => build!(assemble_elements_program_into),
        }?;
        (a.ty_len, a.node_len) = (lengths.types, lengths.nodes);
        bits.truncate(lengths.witness_bits.div_ceil(8) as usize);
        Ok((a, bits, lengths))
    }
}

pub(crate) fn record_count(program: &[u8]) -> usize {
    decode_natural(&mut BitReader::new(0), program).unwrap() as usize
}

pub(crate) fn assemble(
    profile: Profile,
    program: &[u8],
    compact: &[u8],
    mode: Mode,
) -> Result<(Arena, Vec<u8>, Lengths), InferError> {
    Scratch::new(record_count(program)).build(profile, program, compact, mode)
}

#[derive(Clone, Copy)]
pub(crate) enum NetEnv<'a> {
    Bitcoin(&'a BitcoinRun<'a>),
    Elements(&'a ElementsRun<'a>),
}

impl NetEnv<'_> {
    fn profile(self) -> Profile {
        match self {
            NetEnv::Bitcoin(_) => Profile::Bitcoin,
            NetEnv::Elements(_) => Profile::Elements,
        }
    }

    fn execute(
        self,
        a: &Arena,
        program: &[u8],
        witness: &[u8],
        cells: &mut [u8],
        visits: Option<&mut [u8]>,
    ) -> Result<Frame, ExecError> {
        let root = a.node_len as u32 - 1;
        macro_rules! run {
            ($exec:ident, $env:expr, $frames:literal, $stack:literal, $steps:literal
                $(, $mask:expr)?) => {
                $exec(
                    &a.tys, a.ty_len,
                    &a.nodes, &a.roots, a.node_len, root,
                    witness, program, cells,
                    &mut [ZERO_FRAME; $frames], &mut [ZERO_FRAME; $frames],
                    &mut [ZERO_STEP; $stack],
                    $steps, $($mask,)? $env,
                )
            };
        }
        match (self, visits) {
            (Self::Bitcoin(env), None) => run!(exec_into_bitcoin, env, 2, 1, 1),
            (Self::Elements(env), None) => run!(exec_into_elements, env, 2, 1, 1),
            (Self::Bitcoin(env), Some(mask)) => {
                run!(exec_into_bitcoin_tracked, env, 4, 8, 10, mask)
            }
            (Self::Elements(env), Some(mask)) => {
                run!(exec_into_elements_tracked, env, 16, 32, 100, mask)
            }
        }
    }
}

pub(crate) fn check_jet_vm(env: NetEnv<'_>, id: u32) -> (Arena, u32, u32) {
    use crate::codec::{JET, encode_profile};
    let (i, profile) = (id as usize, env.profile());
    let (cmr, in_bits, out_bits) = match env {
        NetEnv::Bitcoin(_) => (
            BITCOIN_JET_CMRS[i],
            bitcoin_jet_in_bits(id),
            bitcoin_jet_out_bits(id),
        ),
        NetEnv::Elements(_) => (
            ELEMENTS_JET_CMRS[i],
            elements_jet_in_bits(id),
            elements_jet_out_bits(id),
        ),
    };
    let mut p = [0; 4];
    let wn = [wire_node(JET, id, 0)];
    let sz = encode_profile(&wn, &[], &[], Mode::Expression, profile, &mut [0], &mut p).unwrap();
    let encoded = &p[..sz.div_ceil(8) as usize];
    let (a, _, _) = assemble(profile, encoded, &[], Mode::Expression).unwrap();
    assert_eq!(a.node_len, 1);
    let n = a.nodes[0];
    assert_eq!((n.aux0, a.roots[0].cmr), (id, cmr));
    let (src, tgt) = (
        a.tys[n.src_ty as usize].bit_width,
        a.tys[n.tgt_ty as usize].bit_width,
    );
    assert_eq!((in_bits, out_bits), (Ok(src), Ok(tgt)));
    let mut vm_cells = vec![0; (src + tgt).div_ceil(8) as usize];
    let mut direct_cells = vm_cells.clone();
    let direct = match env {
        NetEnv::Bitcoin(run) => exec_bitcoin_jet(id, &mut direct_cells, 0, src, run),
        NetEnv::Elements(run) => exec_elements_jet(id, &mut direct_cells, 0, src, run),
    };
    let vm = env.execute(&a, &p, &[], &mut vm_cells, None);
    let expected = direct.map(|_| src + tgt).map_err(|_| ExecError::JetFailed);
    assert_eq!(vm.map(|frame| frame.cursor), expected, "jet {id}");
    assert_eq!(vm_cells, direct_cells, "jet {id}");
    (a, src, tgt)
}

pub(crate) fn redeem_tracked(
    env: NetEnv<'_>,
    p: &[u8],
    wit: &[u8],
    count: usize,
    cost: u32,
) -> NodeRoots {
    let (a, bits, _) = assemble(env.profile(), p, wit, Mode::Redeem).unwrap();
    assert_eq!(a.node_len, count);
    let costs: &[u32] = match env {
        NetEnv::Bitcoin(_) => &BITCOIN_JET_COSTS,
        NetEnv::Elements(_) => &ELEMENTS_JET_COSTS,
    };
    let mut rows = vec![HIDDEN_BOUNDS; count];
    let total =
        consensus_bounds_into(&a.tys[..a.ty_len], &a.nodes[..count], costs, 64, &mut rows).unwrap();
    assert_eq!(total.cost, cost);
    let mut visits = vec![0; count];
    let mut cells = match env {
        NetEnv::Bitcoin(_) => vec![0; 4],
        NetEnv::Elements(_) => vec![0; total.cells.div_ceil(8) as usize],
    };
    env.execute(&a, p, &bits, &mut cells, Some(&mut visits))
        .unwrap();
    assert_eq!(visits, vec![1; count]);
    a.roots[count - 1]
}
