//! Type and node arena builder shared by the core unit tests.

use crate::analysis::{NodeBounds, compute_bounds_into, total_cells, total_frames};
use crate::bit_machine::{CallStep, ExecError, Frame, exec_into};
use crate::jets::core::{CORE_JET_CMRS, CORE_JET_COSTS, CORE_JET_COUNT, node_push_core_jet};
use crate::node::{
    Node, NodeError, NodeRoots, node_push_assertl, node_push_assertr, node_push_case,
    node_push_comp, node_push_disconnect, node_push_drop, node_push_fail, node_push_iden,
    node_push_injl, node_push_injr, node_push_jet, node_push_pair, node_push_take, node_push_unit,
    node_push_witness, node_push_word,
};
use crate::types::{TyEntry, ty_push_prod, ty_push_sum, ty_push_unit, ty_push_word, ty_unit_entry};

// The four programs per jet in bit_machine::tests share a single arena.
const TY_CAP: usize = 256 + 2 * CORE_JET_COUNT;
const NODE_CAP: usize = 256 + 8 * CORE_JET_COUNT;

/// The pruned-branch CMR of every test assertion.
pub(crate) const PRUNED: [u8; 32] = [0xaa; 32];

/// A type arena and a node arena over it.
pub(crate) struct Arena {
    pub(crate) tys: Vec<TyEntry>,
    pub(crate) tmrs: Vec<[u8; 32]>,
    pub(crate) ty_len: usize,
    pub(crate) nodes: Vec<Node>,
    pub(crate) roots: Vec<NodeRoots>,
    pub(crate) node_len: usize,
    /// The unit type `1`.
    pub(crate) one: u32,
}

/// Buffer sizes and fuel of one [`exec_into`] run.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sizes {
    pub(crate) cell_bytes: usize,
    pub(crate) read_frames: usize,
    pub(crate) write_frames: usize,
    pub(crate) stack: usize,
    pub(crate) steps: u32,
}

/// Calls a node constructor on the whole arena.
macro_rules! try_push {
    ($a:expr, $f:ident $(, $arg:expr)* $(,)?) => {
        $f(
            &$a.tys,
            &$a.tmrs,
            $a.ty_len,
            &mut $a.nodes,
            &mut $a.roots,
            &mut $a.node_len
            $(, $arg)*
        )
    };
}

macro_rules! push {
    ($($args:tt)*) => {
        try_push!($($args)*).unwrap()
    };
}

/// Core jet types: `2`, `2^32`, `2^64`, `2^256`, `2^512`, and the
/// source and target types of every core jet. Each word type is the
/// product of the entry of its half, so values of shared types can be
/// paired.
pub(crate) struct JetTys {
    pub(crate) two: u32,
    pub(crate) w32: u32,
    pub(crate) w64: u32,
    pub(crate) w256: u32,
    pub(crate) w512: u32,
    /// `[(src, tgt); CORE_JET_COUNT]`.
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
                let buf = buffer(a, &words[..=8]);
                let rest = a.prod(types[6], types[8]);
                a.prod(buf, rest)
            }
            TyShape::Prod(l, r) => a.prod(types[l as usize], types[r as usize]),
            TyShape::Sum(l, r) => a.sum(types[l as usize], types[r as usize]),
        };
    }
    let arrows = DESCS.map(|d| (types[d.src as usize], types[d.tgt as usize]));
    let (two, w32, w64, w256, w512) = (types[0], types[5], types[6], types[8], types[9]);
    JetTys {
        two,
        w32,
        w64,
        w256,
        w512,
        arrows,
    }
}

impl Arena {
    pub(crate) fn new() -> Self {
        let empty = NodeRoots {
            cmr: [0; 32],
            imr: [0; 32],
            ihr: [0; 32],
            amr: [0; 32],
        };
        let zero = Node {
            op: 0,
            left: 0,
            right: 0,
            src_ty: 0,
            tgt_ty: 0,
            aux0: 0,
            aux1: 0,
            aux2: 0,
        };
        let mut a = Arena {
            tys: vec![ty_unit_entry(); TY_CAP],
            tmrs: vec![[0; 32]; TY_CAP],
            ty_len: 0,
            nodes: vec![zero; NODE_CAP],
            roots: vec![empty; NODE_CAP],
            node_len: 0,
            one: 0,
        };
        a.one = ty_push_unit(&mut a.tys, &mut a.tmrs, &mut a.ty_len).unwrap();
        a
    }

    // Types.

    pub(crate) fn sum(&mut self, l: u32, r: u32) -> u32 {
        ty_push_sum(&mut self.tys, &mut self.tmrs, &mut self.ty_len, l, r).unwrap()
    }
    pub(crate) fn prod(&mut self, l: u32, r: u32) -> u32 {
        ty_push_prod(&mut self.tys, &mut self.tmrs, &mut self.ty_len, l, r).unwrap()
    }
    /// `2^(2^n)`, `2^n` bits wide.
    pub(crate) fn word(&mut self, n: u32) -> u32 {
        ty_push_word(&mut self.tys, &mut self.tmrs, &mut self.ty_len, n).unwrap()
    }

    // Nodes.

    pub(crate) fn iden(&mut self, a: u32) -> u32 {
        push!(self, node_push_iden, a)
    }
    pub(crate) fn unit(&mut self, a: u32) -> u32 {
        let one = self.one;
        push!(self, node_push_unit, a, one)
    }
    pub(crate) fn injl(&mut self, t: u32, sum: u32) -> u32 {
        push!(self, node_push_injl, t, sum)
    }
    pub(crate) fn injr(&mut self, t: u32, sum: u32) -> u32 {
        push!(self, node_push_injr, t, sum)
    }
    pub(crate) fn take(&mut self, t: u32, prod: u32) -> u32 {
        push!(self, node_push_take, t, prod)
    }
    pub(crate) fn drop(&mut self, t: u32, prod: u32) -> u32 {
        push!(self, node_push_drop, t, prod)
    }
    pub(crate) fn comp(&mut self, s: u32, t: u32) -> u32 {
        push!(self, node_push_comp, s, t)
    }
    pub(crate) fn case(&mut self, s: u32, t: u32, prod: u32) -> u32 {
        push!(self, node_push_case, s, t, prod)
    }
    pub(crate) fn assertl(&mut self, s: u32, prod: u32) -> u32 {
        push!(self, node_push_assertl, s, &PRUNED, prod)
    }
    pub(crate) fn assertr(&mut self, t: u32, prod: u32) -> u32 {
        push!(self, node_push_assertr, &PRUNED, t, prod)
    }
    pub(crate) fn pair(&mut self, s: u32, t: u32, prod: u32) -> u32 {
        push!(self, node_push_pair, s, t, prod)
    }
    pub(crate) fn disconnect(&mut self, s: u32, t: u32, prod: u32) -> u32 {
        push!(self, node_push_disconnect, s, t, prod)
    }
    /// `witness` of `len` bits at bit `off` of the witness buffer.
    pub(crate) fn witness(&mut self, src: u32, tgt: u32, off: u32, len: u32) -> u32 {
        push!(self, node_push_witness, src, tgt, off, len, &[0; 32])
    }
    pub(crate) fn fail(&mut self, src: u32, tgt: u32) -> u32 {
        push!(self, node_push_fail, src, tgt, &[1; 32], &[2; 32])
    }
    /// Constant `word` of type `word_ty = 2^(2^n)` at bit `off` of the word
    /// buffer.
    pub(crate) fn const_word(&mut self, word_ty: u32, n: u32, off: u32) -> u32 {
        let one = self.one;
        push!(self, node_push_word, one, word_ty, n, off, &[3; 32])
    }
    pub(crate) fn jet(&mut self, src: u32, tgt: u32, id: u32) -> u32 {
        push!(self, node_push_jet, src, tgt, id, &[4; 32])
    }
    /// For testing malformed arrows with the correct catalog CMR.
    pub(crate) fn unchecked_core_jet(&mut self, src: u32, tgt: u32, id: u32) -> u32 {
        push!(
            self,
            node_push_jet,
            src,
            tgt,
            id,
            &CORE_JET_CMRS[id as usize]
        )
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

    // Analysis and execution.

    /// Bounds of every node, with jet `j` costing `jet_costs[j]`.
    pub(crate) fn bounds(&self, jet_costs: &[u32]) -> Vec<NodeBounds> {
        let mut out = vec![
            NodeBounds {
                extra_cells: 0,
                extra_frames: 0,
                cost: 0,
                max_stack: 0,
            };
            self.node_len
        ];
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

    /// The smallest buffers that [`crate::analysis`] allows for `root`, with
    /// unbounded fuel. Jet `j` costs `CORE_JET_COSTS[j]`.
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

    /// Runs `root` on the input cells `input` (one `0`/`1` per cell) with
    /// buffers of sizes `z`; on success returns the output cells.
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

    /// [`Self::run_sized`] over the caller's (possibly prefilled) `cells`.
    pub(crate) fn run_in(
        &self,
        cells: &mut [u8],
        root: u32,
        input: &[u8],
        witness: &[u8],
        words: &[u8],
        z: Sizes,
    ) -> Result<Vec<u8>, ExecError> {
        // Input that does not fit is left out; `exec_into` then rejects
        // `cells` as too short.
        for (i, &b) in input.iter().enumerate() {
            let byte = i / 8;
            let mask = 0x80 >> (i % 8);
            if byte < cells.len() {
                cells[byte] = (cells[byte] & !mask) | if b != 0 { mask } else { 0 };
            }
        }
        let empty = Frame {
            start: 0,
            cursor: 0,
            end: 0,
            _pad: 0,
        };
        let mut read = vec![empty; z.read_frames];
        let mut write = vec![empty; z.write_frames];
        let mut stack = vec![CallStep { tag: 0, arg: 0 }; z.stack];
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
        assert_eq!(out.cursor, out.end);
        assert_eq!(out.start, input.len() as u32);
        Ok(cells_of(cells, out.start, out.end))
    }

    /// Runs `root` with the exact buffers of [`Self::exact`].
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

/// Cells `[start, end)` of `cells`, one `0`/`1` per cell.
pub(crate) fn cells_of(cells: &[u8], start: u32, end: u32) -> Vec<u8> {
    (start..end)
        .map(|p| (cells[(p / 8) as usize] >> (7 - p % 8)) & 1)
        .collect()
}

/// The bits of `bytes`, MSB-first, one `0`/`1` per entry.
pub(crate) fn bits(bytes: &[u8]) -> Vec<u8> {
    cells_of(bytes, 0, 8 * bytes.len() as u32)
}

/// The low `n` bits of `v`, MSB-first.
pub(crate) fn bits_of(v: u64, n: u32) -> Vec<u8> {
    (0..n).rev().map(|i| ((v >> i) & 1) as u8).collect()
}
