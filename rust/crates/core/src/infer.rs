//! Principal typing and construction of the executable arena. All storage
//! belongs to the caller. Only lengths returned on success publish a prefix.
//! The wire program doubles as the immutable word buffer.

#![allow(
    clippy::question_mark,
    clippy::too_many_arguments,
    clippy::redundant_pattern_matching,
    reason = "explicit errors and separate slice borrows for extraction"
)]

use crate::codec::{self, BitReader, BitWriter, CodecError, WireNode};
use crate::jets::{
    bitcoin::{self, BITCOIN_JET_CMRS, BITCOIN_JET_COUNT, node_push_bitcoin_jet},
    catalog::{DESCS, SHAPES, TyShape},
    core::node_push_core_jet,
    elements::{self, ELEMENTS_JET_CMRS, ELEMENTS_JET_COUNT, node_push_elements_jet},
};
use crate::node::*;
use crate::types::*;

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub enum InferError {
    Workspace,
    Mismatch,
    Occurs,
    NotProgram,
    SharingNotMaximal,
    Program(CodecError),
    Witness(CodecError),
    Type(TyError),
    Node(NodeError),
}

const FREE: u32 = 3;
const WHITE: u32 = u32::MAX;
const GRAY: u32 = u32::MAX - 1;
const SHAPE_BASE: u32 = 51;
/// Fixed prefix for Unit, words, buffers and catalog shapes.
pub const PREDEFINED: u32 = 141;

/// Scratch row. During freezing, mark changes from white to gray and
/// finally to the canonical type ID.
#[derive(Clone, Copy)]
pub struct Var {
    parent: u32,
    rank: u32,
    kind: u32,
    a: u32,
    b: u32,
    mark: u32,
}

pub const EMPTY_VAR: Var = Var {
    parent: 0,
    rank: 0,
    kind: FREE,
    a: 0,
    b: 0,
    mark: WHITE,
};

fn get(vars: &[Var], i: u32) -> Var {
    if (i as usize) < vars.len() {
        vars[i as usize]
    } else {
        EMPTY_VAR
    }
}

fn set(vars: &mut [Var], i: u32, v: Var) {
    if (i as usize) < vars.len() {
        vars[i as usize] = v;
    }
}

fn init(vars: &mut [Var], i: u32, kind: u32, a: u32, b: u32) {
    set(
        vars,
        i,
        Var {
            parent: i,
            rank: 0,
            kind,
            a,
            b,
            mark: WHITE,
        },
    );
}

fn alias(vars: &mut [Var], i: u32, p: u32) {
    let parent = find(vars, p);
    set(
        vars,
        i,
        Var {
            parent,
            ..EMPTY_VAR
        },
    );
}

fn seed_shape(vars: &mut [Var], i: u32, shape: TyShape) {
    match shape {
        TyShape::Unit => alias(vars, i, 0),
        TyShape::Word(exp) => alias(vars, i, exp.wrapping_add(1)),
        TyShape::Buffer511 => alias(vars, i, 49),
        TyShape::Ctx8 => init(vars, i, TY_PROD, 46, 50),
        TyShape::Sum(a, b) => init(
            vars,
            i,
            TY_SUM,
            SHAPE_BASE.wrapping_add(a as u32),
            SHAPE_BASE.wrapping_add(b as u32),
        ),
        TyShape::Prod(a, b) => init(
            vars,
            i,
            TY_PROD,
            SHAPE_BASE.wrapping_add(a as u32),
            SHAPE_BASE.wrapping_add(b as u32),
        ),
    }
}

// 0 is Unit, 1..=32 are word(0)..word(31). Options for word(3)..word(11)
// occupy 33..=41, the right-associated buffers 42..=49, and 50 is the
// block count and state of a SHA context.
fn seed(vars: &mut [Var]) {
    init(vars, 0, TY_UNIT, 0, 0);
    init(vars, 1, TY_SUM, 0, 0);
    let mut left = 31u32;
    while left > 0 {
        left -= 1;
        let i = 32u32.wrapping_sub(left);
        let half = i.wrapping_sub(1);
        init(vars, i, TY_PROD, half, half);
    }
    init(vars, 33, TY_SUM, 0, 4);
    let mut n = 8u32;
    while n > 0 {
        n -= 1;
        let opt = 41u32.wrapping_sub(n);
        let buf = 49u32.wrapping_sub(n);
        let tail = if buf == 42 { 33 } else { buf.wrapping_sub(1) };
        init(vars, opt, TY_SUM, 0, opt.wrapping_sub(29));
        init(vars, buf, TY_PROD, opt, tail);
    }
    init(vars, 50, TY_PROD, 7, 9);
    let mut rem = SHAPES.len() as u32;
    while rem > 0 {
        rem -= 1;
        let i = SHAPE_BASE.wrapping_add(rem);
        if (rem as usize) < SHAPES.len() {
            seed_shape(vars, i, SHAPES[rem as usize]);
        }
    }
}

// Union by rank on fewer than 2^32 variables, with path halving.
fn find(vars: &mut [Var], mut x: u32) -> u32 {
    let mut levels = 32u32;
    while levels > 0 {
        levels -= 1;
        let mut v = get(vars, x);
        if v.parent == x {
            break;
        }
        v.parent = get(vars, v.parent).parent;
        set(vars, x, v);
        x = v.parent;
    }
    x
}

fn link(vars: &mut [Var], mut winner: Var, mut loser: Var) {
    let old = loser.parent;
    loser.parent = winner.parent;
    set(vars, old, loser);
    if winner.rank == loser.rank {
        winner.rank = winner.rank.wrapping_add(1);
    }
    if winner.kind == FREE {
        winner.kind = loser.kind;
        winner.a = loser.a;
        winner.b = loser.b;
    }
    set(vars, winner.parent, winner);
}

// Decompose only after linking the classes. A direct binary constraint
// binds a free variable in place and needs no intermediate type variable.
fn merge(
    vars: &mut [Var],
    x: u32,
    y: u32,
    kind: u32,
    b: u32,
) -> Result<Option<(Var, Var)>, InferError> {
    let i = find(vars, x);
    let l = get(vars, i);
    let r = if kind == FREE {
        let j = find(vars, y);
        if i == j {
            return Ok(None);
        }
        get(vars, j)
    } else {
        Var { kind, a: y, b, ..l }
    };
    let bound = l.kind != FREE && r.kind != FREE;
    if bound && l.kind != r.kind {
        return Err(InferError::Mismatch);
    }
    if kind == FREE {
        if l.rank < r.rank {
            link(vars, r, l);
        } else {
            link(vars, l, r);
        }
    } else if l.kind == FREE {
        set(vars, i, r);
    }
    if bound && l.kind != TY_UNIT {
        Ok(Some((l, r)))
    } else {
        Ok(None)
    }
}

fn equation(
    vars: &mut [Var],
    work: &mut [u32],
    mut x: u32,
    mut y: u32,
    mut kind: u32,
    b: u32,
) -> Result<(), InferError> {
    // Each decomposition except the initial direct constraint consumes
    // a union. Descend through left children, deferring the right pair.
    let mut steps = (vars.len() as u32).wrapping_mul(2).wrapping_add(3);
    let mut sp = 0u32;
    let mut result = Err(InferError::Workspace);
    while steps > 0 {
        steps -= 1;
        let eq = merge(vars, x, y, kind, b);
        kind = FREE;
        match eq {
            Err(e) => {
                result = Err(e);
                break;
            }
            Ok(Some((l, r))) => {
                let j = sp.wrapping_add(1);
                if sp as usize >= work.len() || j as usize >= work.len() {
                    break;
                }
                work[sp as usize] = l.b;
                work[j as usize] = r.b;
                sp = sp.wrapping_add(2);
                x = l.a;
                y = r.a;
            }
            Ok(None) => {
                if sp == 0 {
                    result = Ok(());
                    break;
                }
                sp = sp.wrapping_sub(2);
                let j = sp.wrapping_add(1);
                if sp as usize >= work.len() || j as usize >= work.len() {
                    break;
                }
                x = work[sp as usize];
                y = work[j as usize];
            }
        }
    }
    result
}

// Six slots per record, including four for intermediate types.
fn src(i: u32) -> u32 {
    PREDEFINED.wrapping_add(i.wrapping_mul(6))
}
fn tgt(i: u32) -> u32 {
    src(i).wrapping_add(1)
}

// Each extension has at most one non-Core endpoint. Share all four local
// slots between endpoints. Shape 106 (output_null_datum) needs all four.
fn bind_shape(vars: &mut [Var], dst: u32, a: u32, shape: u16) {
    let b = a.wrapping_add(1);
    let c = a.wrapping_add(2);
    let ab = a.wrapping_add(3);
    let point = SHAPE_BASE.wrapping_add(82);
    let opt_hash = SHAPE_BASE.wrapping_add(75);
    let ctx = SHAPE_BASE.wrapping_add(63);
    match shape {
        90 => init(vars, dst, TY_PROD, 9, 6),
        91 => {
            init(vars, a, TY_PROD, 9, 6);
            init(vars, dst, TY_SUM, 0, a);
        }
        92 => init(vars, dst, TY_SUM, 0, 6),
        93 => init(vars, dst, TY_SUM, 0, 7),
        94 => init(vars, dst, TY_SUM, 0, opt_hash),
        95 => init(vars, dst, TY_PROD, ctx, opt_hash),
        96 => {
            init(vars, a, TY_PROD, 9, 6);
            init(vars, dst, TY_PROD, ctx, a);
        }
        97 => init(vars, dst, TY_SUM, 0, 1),
        98 => {
            init(vars, a, TY_SUM, 0, 1);
            init(vars, dst, TY_SUM, 0, a);
        }
        99 => init(vars, dst, TY_SUM, point, 9),
        100 | 102 => {
            init(vars, a, TY_SUM, point, if shape == 100 { 9 } else { 7 });
            init(vars, dst, TY_SUM, 0, a);
        }
        101 | 103 => {
            init(vars, a, TY_SUM, point, if shape == 101 { 9 } else { 7 });
            init(vars, b, TY_SUM, 0, a);
            init(vars, dst, TY_SUM, 0, b);
        }
        104 | 105 | 109 => {
            init(vars, a, TY_SUM, point, 9);
            init(vars, b, TY_SUM, point, 7);
            if shape == 104 {
                init(vars, dst, TY_PROD, a, b);
            } else {
                init(vars, c, TY_PROD, a, b);
                if shape == 105 {
                    init(vars, dst, TY_SUM, 0, c);
                } else {
                    init(vars, dst, TY_PROD, ctx, c);
                }
            }
        }
        106 => {
            init(vars, a, TY_PROD, 2, 9);
            init(vars, b, TY_SUM, 1, 3);
            init(vars, c, TY_SUM, a, b);
            init(vars, ab, TY_SUM, 0, c);
            init(vars, dst, TY_SUM, 0, ab);
        }
        107 => {
            init(vars, a, TY_PROD, 9, 6);
            init(vars, dst, TY_PROD, a, 9);
        }
        108 => {
            init(vars, a, TY_PROD, 9, 6);
            init(vars, b, TY_PROD, opt_hash, a);
            init(vars, dst, TY_PROD, ctx, b);
        }
        110 => {
            init(vars, a, TY_SUM, point, 9);
            init(vars, b, TY_SUM, 0, a);
            init(vars, dst, TY_PROD, ctx, b);
        }
        _ => alias(vars, dst, SHAPE_BASE.wrapping_add(shape as u32)),
    }
}

fn extension(
    profile: codec::Profile,
    id: u32,
) -> Result<crate::jets::catalog::Extension, InferError> {
    let row = match profile {
        codec::Profile::Core(_) => return Err(InferError::Program(CodecError::Jet)),
        codec::Profile::Bitcoin => bitcoin::extension(id),
        codec::Profile::Elements => elements::extension(id),
    };
    match row {
        Ok(d) => Ok(d),
        Err(_) => Err(InferError::Program(CodecError::Jet)),
    }
}

fn constrain(
    profile: codec::Profile,
    vars: &mut [Var],
    work: &mut [u32],
    wire: &[WireNode],
    i: u32,
    n: WireNode,
) -> Result<(), InferError> {
    let s = src(i);
    let t = tgt(i);
    let a = s.wrapping_add(2);
    let b = s.wrapping_add(3);
    let c = s.wrapping_add(4);
    let ab = s.wrapping_add(5);
    let l = n.left;
    let r = n.right;
    let ls = src(l);
    let lt = tgt(l);
    let rs = src(r);
    let rt = tgt(r);
    macro_rules! require {
        ($x:expr,$y:expr,$kind:expr,$b:expr) => {
            if let Err(e) = equation(vars, work, $x, $y, $kind, $b) {
                return Err(e);
            }
        };
    }
    match n.tag {
        codec::IDEN => {
            init(vars, s, FREE, 0, 0);
            alias(vars, t, s);
        }
        codec::UNIT => {
            init(vars, s, FREE, 0, 0);
            alias(vars, t, 0);
        }
        codec::WITNESS | codec::FAIL | codec::HIDDEN => {
            init(vars, s, FREE, 0, 0);
            init(vars, t, FREE, 0, 0);
        }
        codec::WORD => {
            if r >= 32 {
                return Err(InferError::Program(CodecError::Range));
            }
            alias(vars, s, 0);
            alias(vars, t, r.wrapping_add(1));
        }
        codec::JET => {
            if (l as usize) < DESCS.len() {
                let d = DESCS[l as usize];
                alias(vars, s, SHAPE_BASE.wrapping_add(d.src as u32));
                alias(vars, t, SHAPE_BASE.wrapping_add(d.tgt as u32));
            } else {
                let d = match extension(profile, l) {
                    Ok(d) => d,
                    Err(e) => return Err(e),
                };
                bind_shape(vars, s, a, d.src);
                bind_shape(vars, t, a, d.tgt);
            }
        }
        codec::INJL | codec::INJR => {
            alias(vars, s, ls);
            init(vars, a, FREE, 0, 0);
            if n.tag == codec::INJL {
                init(vars, t, TY_SUM, lt, a);
            } else {
                init(vars, t, TY_SUM, a, lt);
            }
        }
        codec::TAKE | codec::DROP => {
            alias(vars, t, lt);
            init(vars, a, FREE, 0, 0);
            if n.tag == codec::TAKE {
                init(vars, s, TY_PROD, ls, a);
            } else {
                init(vars, s, TY_PROD, a, ls);
            }
        }
        codec::COMP => {
            require!(lt, rs, FREE, 0);
            alias(vars, s, ls);
            alias(vars, t, rt);
        }
        codec::PAIR => {
            require!(ls, rs, FREE, 0);
            alias(vars, s, ls);
            init(vars, t, TY_PROD, lt, rt);
        }
        codec::DISCONNECT => {
            init(vars, a, FREE, 0, 0);
            init(vars, s, FREE, 0, 0);
            init(vars, t, TY_PROD, a, rt);
            require!(ls, 9, TY_PROD, s);
            require!(lt, a, TY_PROD, rs);
        }
        codec::CASE => {
            if l as usize >= wire.len() || r as usize >= wire.len() {
                return Err(InferError::Workspace);
            }
            init(vars, a, FREE, 0, 0);
            init(vars, b, FREE, 0, 0);
            init(vars, c, FREE, 0, 0);
            init(vars, ab, TY_SUM, a, b);
            init(vars, s, TY_PROD, ab, c);
            init(vars, t, FREE, 0, 0);
            if wire[l as usize].tag != codec::HIDDEN {
                require!(ls, a, TY_PROD, c);
                require!(lt, t, FREE, 0);
            }
            if wire[r as usize].tag != codec::HIDDEN {
                require!(rs, b, TY_PROD, c);
                require!(rt, t, FREE, 0);
            }
        }
        _ => return Err(InferError::Program(CodecError::Reserved)),
    }
    Ok(())
}

// A binary Patricia tree over (kind, left, right). Type IDs are below
// 2^31, so the high bit distinguishes leaves from branch indices.
const LEAF: u32 = 1 << 31;
#[derive(Clone, Copy)]
pub struct Branch {
    bit: u32,
    zero: u32,
    one: u32,
}
pub const EMPTY_BRANCH: Branch = Branch {
    bit: 0,
    zero: 0,
    one: 0,
};

fn key_bit(kind: u32, a: u32, b: u32, bit: u32) -> u32 {
    if bit == 64 {
        kind & 1
    } else if bit >= 32 {
        (a >> (bit & 31)) & 1
    } else {
        (b >> (bit & 31)) & 1
    }
}

// Descend to a candidate leaf, or stop immediately above a new split.
fn descend(tree: &[Branch], root: u32, kind: u32, a: u32, b: u32, stop: u32) -> (u32, u32) {
    let mut edge = root;
    let mut parent = LEAF;
    let mut steps = 65u32;
    while steps > 0 {
        steps -= 1;
        if edge >= LEAF || edge as usize >= tree.len() {
            break;
        }
        let node = tree[edge as usize];
        if node.bit < stop {
            break;
        }
        parent = edge;
        edge = if key_bit(kind, a, b, node.bit) == 0 {
            node.zero
        } else {
            node.one
        };
    }
    (parent, edge)
}

fn intern(
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    tree: &mut [Branch],
    root: &mut u32,
    kind: u32,
    a: u32,
    b: u32,
) -> Result<u32, InferError> {
    let mut bit = 0;
    if *len > 1 {
        let (_, leaf) = descend(tree, *root, kind, a, b, 0);
        let idx = leaf & !LEAF;
        if leaf < LEAF || idx as usize >= tys.len() {
            return Err(InferError::Workspace);
        }
        let e = tys[idx as usize];
        if kind != e.tag {
            bit = 64;
        } else if a != e.left {
            bit = 32u32.wrapping_add(codec::log2(a ^ e.left));
        } else if b != e.right {
            bit = codec::log2(b ^ e.right);
        } else {
            return Ok(idx);
        }
    }
    add_row(tys, tmrs, len, tree, root, kind, a, b, bit)
}

// Only a missing key reaches the arena append and Patricia insertion.
fn add_row(
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    tree: &mut [Branch],
    root: &mut u32,
    kind: u32,
    a: u32,
    b: u32,
    bit: u32,
) -> Result<u32, InferError> {
    let new = if kind == TY_SUM {
        ty_push_sum(tys, tmrs, len, a, b)
    } else {
        ty_push_prod(tys, tmrs, len, a, b)
    };
    let id = match new {
        Ok(id) => id,
        Err(e) => return Err(InferError::Type(e)),
    };
    if id == 1 {
        *root = LEAF | id;
    } else {
        let k = id.wrapping_sub(2);
        if k as usize >= tree.len() {
            return Err(InferError::Workspace);
        }
        let (p, old) = descend(tree, *root, kind, a, b, bit.wrapping_add(1));
        let (zero, one) = if key_bit(kind, a, b, bit) == 0 {
            (LEAF | id, old)
        } else {
            (old, LEAF | id)
        };
        tree[k as usize] = Branch { bit, zero, one };
        if p == LEAF {
            *root = k;
        } else if (p as usize) < tree.len() {
            let mut link = tree[p as usize];
            if link.zero == old {
                link.zero = k;
            } else {
                link.one = k;
            }
            tree[p as usize] = link;
        }
    }
    Ok(id)
}

// Return a child to visit, or WHITE when this row is finalized.
fn visit(
    vars: &mut [Var],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    tree: &mut [Branch],
    root: &mut u32,
    x: u32,
) -> Result<u32, InferError> {
    let mut v = get(vars, x);
    if v.mark < GRAY {
        return Ok(WHITE);
    }
    if v.kind == FREE || v.kind == TY_UNIT {
        v.mark = 0;
    } else {
        v.mark = GRAY;
        set(vars, x, v);
        let l = find(vars, v.a);
        let r = find(vars, v.b);
        let a = get(vars, l).mark;
        let b = get(vars, r).mark;
        if a == GRAY || b == GRAY {
            return Err(InferError::Occurs);
        }
        if a == WHITE {
            return Ok(l);
        }
        if b == WHITE {
            return Ok(r);
        }
        v.mark = match intern(tys, tmrs, len, tree, root, v.kind, a, b) {
            Ok(id) => id,
            Err(e) => return Err(e),
        };
    }
    set(vars, x, v);
    Ok(WHITE)
}

// Three colors on representatives. Only reachable catalog shapes are
// lowered. In particular, an unused word(31) cannot overflow the arena.
fn freeze(
    vars: &mut [Var],
    work: &mut [u32],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    len: &mut usize,
    tree: &mut [Branch],
    root: &mut u32,
    start: u32,
) -> Result<(), InferError> {
    if work.is_empty() {
        return Err(InferError::Workspace);
    }
    work[0] = find(vars, start);
    let mut sp = 1u32;
    let mut steps = (vars.len() as u32).wrapping_mul(3).wrapping_add(1);
    let mut status = Err(InferError::Workspace);
    while steps > 0 {
        steps -= 1;
        let top = sp.wrapping_sub(1) as usize;
        if top >= work.len() {
            break;
        }
        let x = work[top];
        match visit(vars, tys, tmrs, len, tree, root, x) {
            Err(e) => {
                status = Err(e);
                break;
            }
            Ok(child) => {
                if child != WHITE {
                    if sp as usize >= work.len() {
                        break;
                    }
                    work[sp as usize] = child;
                    sp = sp.wrapping_add(1);
                } else {
                    sp = sp.wrapping_sub(1);
                    if sp == 0 {
                        let mut original = get(vars, start);
                        original.mark = get(vars, x).mark;
                        set(vars, start, original);
                        status = Ok(());
                        break;
                    }
                }
            }
        }
    }
    status
}

/// Infer Core-only arrows (368 jets). For Bitcoin or Elements, use
/// [infer_types_for] with the same profile used for decoding.
///
/// Default free leaves to Unit and return the number
/// of canonical entries. For N records use V = 6N + PREDEFINED
/// variables, 2V+2 scratch words, V branch rows and V+1 type/TMR slots
/// as conservative bounds. Only the actual stack and type sizes are used.
pub fn infer_types(
    wire: &[WireNode],
    count: u32,
    vars: &mut [Var],
    work: &mut [u32],
    tree: &mut [Branch],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
) -> Result<usize, InferError> {
    infer_types_for(
        codec::Profile::Core(false),
        wire,
        count,
        vars,
        work,
        tree,
        tys,
        tmrs,
    )
}

/// Infer with the decoding profile and the workspace bounds of [infer_types].
pub fn infer_types_for(
    profile: codec::Profile,
    wire: &[WireNode],
    count: u32,
    vars: &mut [Var],
    work: &mut [u32],
    tree: &mut [Branch],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
) -> Result<usize, InferError> {
    if count == 0 || count > codec::DAG_LEN_MAX {
        return Err(InferError::Program(CodecError::Range));
    }
    if src(count) as usize > vars.len() || count as usize > wire.len() {
        return Err(InferError::Workspace);
    }
    if let Err(e) = codec::canonical(wire, count, work) {
        return Err(InferError::Program(e));
    }
    seed(vars);
    let mut left = count;
    let mut status = Ok(());
    while left > 0 {
        let i = count.wrapping_sub(left);
        left -= 1;
        if i as usize >= wire.len() {
            status = Err(InferError::Workspace);
            break;
        }
        let n = wire[i as usize];
        if let Err(e) = codec::check_edges(wire, i, n) {
            status = Err(InferError::Program(e));
            break;
        }
        status = constrain(profile, vars, work, wire, i, n);
        if let Err(_) = status {
            break;
        }
    }
    if let Err(e) = status {
        return Err(e);
    }
    let mut len = 0;
    if let Err(e) = ty_push_unit(tys, tmrs, &mut len) {
        return Err(InferError::Type(e));
    }
    let mut root = LEAF;
    let endpoints = count.wrapping_mul(2);
    let mut rest = endpoints;
    while rest > 0 {
        let j = endpoints.wrapping_sub(rest);
        rest -= 1;
        let x = src(j >> 1u32).wrapping_add(j & 1);
        status = freeze(vars, work, tys, tmrs, &mut len, tree, &mut root, x);
        if let Err(_) = status {
            break;
        }
    }
    match status {
        Ok(()) => Ok(len),
        Err(e) => Err(e),
    }
}

/// Source and target in the canonical arena after successful inference.
pub fn arrow(vars: &[Var], i: u32) -> Result<(u32, u32), InferError> {
    if i >= codec::DAG_LEN_MAX || tgt(i) as usize >= vars.len() {
        return Err(InferError::Workspace);
    }
    let s = get(vars, src(i)).mark;
    let t = get(vars, tgt(i)).mark;
    if s >= GRAY || t >= GRAY {
        Err(InferError::Workspace)
    } else {
        Ok((s, t))
    }
}

fn live(map: &[u32], i: u32) -> u32 {
    if (i as usize) < map.len() {
        map[i as usize]
    } else {
        u32::MAX
    }
}

fn append(
    n: WireNode,
    s: u32,
    t: u32,
    wire: &[WireNode],
    hidden: &[[u8; 32]],
    network_cmrs: &[[u8; 32]],
    map: &[u32],
    program: &[u8],
    compact: &[u8],
    r: &mut BitReader,
    w: &mut BitWriter,
    witness_bits: &mut [u8],
    work: &mut [u32],
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    used: &mut usize,
) -> Result<u32, InferError> {
    let l = live(map, n.left);
    let j = live(map, n.right);
    macro_rules! push {
        ($f:ident, $($arg:expr),*) => {
            $f(tys, tmrs, len, nodes, roots, used, $($arg),*)
        };
    }
    let result = match n.tag {
        codec::IDEN => push!(node_push_iden, s),
        codec::UNIT => push!(node_push_unit, s, t),
        codec::INJL => push!(node_push_injl, l, t),
        codec::INJR => push!(node_push_injr, l, t),
        codec::TAKE => push!(node_push_take, l, s),
        codec::DROP => push!(node_push_drop, l, s),
        codec::PAIR => push!(node_push_pair, l, j, t),
        codec::COMP => push!(node_push_comp, l, j),
        codec::DISCONNECT => push!(node_push_disconnect, l, j, t),
        codec::CASE => {
            if n.left as usize >= wire.len() || n.right as usize >= wire.len() {
                return Err(InferError::Workspace);
            }
            let a = wire[n.left as usize];
            let b = wire[n.right as usize];
            if a.tag == codec::HIDDEN {
                if a.left as usize >= hidden.len() {
                    return Err(InferError::Workspace);
                }
                push!(node_push_assertr, &hidden[a.left as usize], j, s)
            } else if b.tag == codec::HIDDEN {
                if b.left as usize >= hidden.len() {
                    return Err(InferError::Workspace);
                }
                push!(node_push_assertl, l, &hidden[b.left as usize], s)
            } else {
                push!(node_push_case, l, j, s)
            }
        }
        codec::JET => {
            if network_cmrs.len() == ELEMENTS_JET_COUNT {
                push!(node_push_elements_jet, s, t, n.left)
            } else if network_cmrs.len() == BITCOIN_JET_COUNT {
                push!(node_push_bitcoin_jet, s, t, n.left)
            } else {
                push!(node_push_core_jet, s, t, n.left)
            }
        }
        codec::WORD => {
            let h = match codec::word_cmr(n.right, program, n.left) {
                Ok(h) => h,
                Err(e) => return Err(InferError::Program(e)),
            };
            push!(node_push_word, s, t, n.right, n.left, &h)
        }
        codec::WITNESS => {
            let offset = w.pos as u32;
            let h = match codec::hash_compact_value_and_materialize(
                r,
                compact,
                tys,
                t,
                work,
                w,
                witness_bits,
            ) {
                Ok(h) => h,
                Err(e) => return Err(InferError::Witness(e)),
            };
            let width = (w.pos as u32).wrapping_sub(offset);
            push!(node_push_witness, s, t, offset, width, &h)
        }
        codec::FAIL => {
            let mut entropy = BitReader::new(n.left as u64);
            let a = match codec::digest(&mut entropy, program) {
                Ok(h) => h,
                Err(e) => return Err(InferError::Program(e)),
            };
            let b = match codec::digest(&mut entropy, program) {
                Ok(h) => h,
                Err(e) => return Err(InferError::Program(e)),
            };
            push!(node_push_fail, s, t, &a, &b)
        }
        _ => return Err(InferError::Program(CodecError::Reserved)),
    };
    match result {
        Ok(id) => Ok(id),
        Err(e) => Err(InferError::Node(e)),
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct Lengths {
    pub wire: u32,
    pub types: usize,
    pub nodes: usize,
    pub witness_bits: u32,
}

/// Write one identity per wire record in the decoded prefix. Hidden
/// records have no live node and use their own hash domain.
pub fn collect_wire_identities_into(
    wire: &[WireNode],
    count: u32,
    hidden: &[[u8; 32]],
    wire_to_live: &[u32],
    roots: &[NodeRoots],
    identities: &mut [[u8; 32]],
) -> Result<(), InferError> {
    let mut left = count as usize;
    let mut status = Ok(());
    while left > 0 {
        left -= 1;
        if left >= wire.len() {
            status = Err(InferError::Workspace);
            break;
        }
        if left >= identities.len() {
            status = Err(InferError::Workspace);
            break;
        }
        let n = wire[left];
        identities[left] = if n.tag == codec::HIDDEN {
            let j = n.left as usize;
            if j >= hidden.len() {
                status = Err(InferError::Workspace);
                break;
            }
            crate::merkle::hidden_identity_hash(hidden[j])
        } else {
            if left >= wire_to_live.len() {
                status = Err(InferError::Workspace);
                break;
            }
            let j = wire_to_live[left] as usize;
            if j >= roots.len() {
                status = Err(InferError::Workspace);
                break;
            }
            roots[j].ihr
        };
    }
    status
}

// Count directly from the identity table. Scatter backwards from
// exclusive bucket ends to preserve the order of equal digits.
fn radix_pass(
    identities: &[[u8; 32]],
    input: &[u32],
    output: &mut [u32],
    byte: u32,
) -> Result<(), InferError> {
    let b = (byte & 31) as usize;
    let mut ends = [0u32; 256];
    let mut left = identities.len();
    while left > 0 {
        left -= 1;
        if left < identities.len() {
            let k = identities[left][b] as usize;
            ends[k] = ends[k].wrapping_add(1);
        }
    }
    let mut buckets = 256u32;
    let mut sum = 0u32;
    while buckets > 0 {
        buckets -= 1;
        let k = (255u32.wrapping_sub(buckets) & 255) as usize;
        sum = sum.wrapping_add(ends[k]);
        ends[k] = sum;
    }
    let mut rest = identities.len();
    let mut status = Ok(());
    while rest > 0 {
        rest -= 1;
        if rest >= input.len() {
            status = Err(InferError::Workspace);
            break;
        }
        let i = input[rest] as usize;
        if i >= identities.len() {
            status = Err(InferError::Workspace);
            break;
        }
        let k = identities[i][b] as usize;
        let pos = ends[k].wrapping_sub(1);
        ends[k] = pos;
        if pos as usize >= output.len() {
            status = Err(InferError::Workspace);
            break;
        }
        output[pos as usize] = i as u32;
    }
    status
}

/// Reject repeated identities in an exact wire prefix. Each scratch
/// slice needs one index per record. Stable LSD passes leave the sorted
/// permutation in `order_a` without moving the digests.
pub fn check_maximal_sharing_into(
    identities: &[[u8; 32]],
    order_a: &mut [u32],
    order_b: &mut [u32],
) -> Result<(), InferError> {
    if identities.len() > codec::DAG_LEN_MAX as usize {
        return Err(InferError::Program(CodecError::Range));
    }
    let mut left = identities.len();
    let mut status = Ok(());
    while left > 0 {
        left -= 1;
        if left >= order_a.len() {
            status = Err(InferError::Workspace);
            break;
        }
        order_a[left] = left as u32;
    }
    if let Err(e) = status {
        return Err(e);
    }
    let mut pairs = 16u32;
    while pairs > 0 {
        pairs -= 1;
        let b = pairs.wrapping_mul(2);
        status = radix_pass(identities, order_a, order_b, b.wrapping_add(1));
        if let Err(_) = status {
            break;
        }
        status = radix_pass(identities, order_b, order_a, b);
        if let Err(_) = status {
            break;
        }
    }
    if let Err(e) = status {
        return Err(e);
    }
    let mut rest = identities.len();
    let mut previous = None;
    while rest > 0 {
        rest -= 1;
        if rest >= order_a.len() {
            status = Err(InferError::Workspace);
            break;
        }
        let i = order_a[rest] as usize;
        if i >= identities.len() {
            status = Err(InferError::Workspace);
            break;
        }
        let current = identities[i];
        if let Some(last) = previous
            && current == last
        {
            status = Err(InferError::SharingNotMaximal);
            break;
        }
        previous = Some(current);
    }
    status
}

fn check_wire_sharing(
    wire: &[WireNode],
    count: u32,
    hidden: &[[u8; 32]],
    map: &[u32],
    roots: &[NodeRoots],
    scratch: &mut [[u8; 32]],
    work: &mut [u32],
) -> Result<(), InferError> {
    let n = count as usize;
    if n > scratch.len() {
        return Err(InferError::Workspace);
    }
    if n > work.len() {
        return Err(InferError::Workspace);
    }
    let (identities, _) = scratch.split_at_mut(n);
    if let Err(e) = collect_wire_identities_into(wire, count, hidden, map, roots, identities) {
        return Err(e);
    }
    let (a, b) = work.split_at_mut(n);
    check_maximal_sharing_into(identities, a, b)
}

/// Build the live prefix from decoded records. Redeem requires a Unit to
/// Unit root and maximal sharing after witness decoding. Expressions
/// can have other arrows, repeated identities and fail entropy.
/// Redeem reuses two work words and one unused TMR slot per record.
/// The conservative bounds in [infer_types] include this scratch.
/// Map, nodes and roots need at most count rows each. Hidden map entries
/// are u32::MAX. The last live entry is the root.
///
/// The length of `network_cmrs` selects the built-in catalog. Use an empty
/// slice or 368 entries for Core, 428 for Bitcoin and 471 for Elements.
/// Jet commitments always come from the selected catalog. Supply matching
/// costs to compute_bounds_into.
pub fn infer_and_build_arena(
    wire: &[WireNode],
    count: u32,
    hidden: &[[u8; 32]],
    program: &[u8],
    compact: &[u8],
    mode: codec::Mode,
    network_cmrs: &[[u8; 32]],
    vars: &mut [Var],
    work: &mut [u32],
    tree: &mut [Branch],
    map: &mut [u32],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    witness_bits: &mut [u8],
) -> Result<Lengths, InferError> {
    let sizes = match assemble(
        wire,
        count,
        hidden,
        program,
        compact,
        mode,
        network_cmrs,
        vars,
        work,
        tree,
        map,
        tys,
        tmrs,
        nodes,
        roots,
        witness_bits,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if let codec::Mode::Redeem = mode {
        if sizes.types > tmrs.len() {
            return Err(InferError::Workspace);
        }
        let (_, scratch) = tmrs.split_at_mut(sizes.types);
        if let Err(e) = check_wire_sharing(wire, count, hidden, map, roots, scratch, work) {
            return Err(e);
        }
    }
    Ok(sizes)
}

fn valid_catalog(cmrs: &[[u8; 32]]) -> bool {
    if cmrs.is_empty() {
        return true;
    }
    if cmrs.len() == DESCS.len() {
        return true;
    }
    cmrs.len() == BITCOIN_JET_COUNT || cmrs.len() == ELEMENTS_JET_COUNT
}

// Pruning must be able to merge duplicates before strict replay.
pub(crate) fn assemble(
    wire: &[WireNode],
    count: u32,
    hidden: &[[u8; 32]],
    program: &[u8],
    compact: &[u8],
    mode: codec::Mode,
    network_cmrs: &[[u8; 32]],
    vars: &mut [Var],
    work: &mut [u32],
    tree: &mut [Branch],
    map: &mut [u32],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    witness_bits: &mut [u8],
) -> Result<Lengths, InferError> {
    if !valid_catalog(network_cmrs) {
        return Err(InferError::Program(CodecError::Jet));
    }
    // The trusted catalog fixes both the extension arrows and the roots.
    let profile = if network_cmrs.len() == ELEMENTS_JET_COUNT {
        codec::Profile::Elements
    } else if network_cmrs.len() == BITCOIN_JET_COUNT {
        codec::Profile::Bitcoin
    } else {
        codec::Profile::Core(false)
    };
    let len = match infer_types_for(profile, wire, count, vars, work, tree, tys, tmrs) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if let codec::Mode::Redeem = mode {
        let root = count.wrapping_sub(1);
        if get(vars, src(root)).mark != 0 || get(vars, tgt(root)).mark != 0 {
            return Err(InferError::NotProgram);
        }
    }
    let mut used = 0;
    let mut r = BitReader::new(0);
    let mut w = BitWriter::new(0);
    let mut left = count;
    let mut status = Ok(());
    while left > 0 {
        let i = count.wrapping_sub(left);
        left -= 1;
        if i as usize >= wire.len() || i as usize >= map.len() {
            status = Err(InferError::Workspace);
            break;
        }
        let n = wire[i as usize];
        if n.tag == codec::HIDDEN {
            map[i as usize] = u32::MAX;
        } else {
            if n.tag == codec::FAIL && matches!(mode, codec::Mode::Redeem) {
                status = Err(InferError::Program(CodecError::FailCode));
                break;
            }
            let s = get(vars, src(i)).mark;
            let t = get(vars, tgt(i)).mark;
            match append(
                n,
                s,
                t,
                wire,
                hidden,
                network_cmrs,
                map,
                program,
                compact,
                &mut r,
                &mut w,
                witness_bits,
                work,
                tys,
                tmrs,
                len,
                nodes,
                roots,
                &mut used,
            ) {
                Ok(id) => map[i as usize] = id,
                Err(e) => {
                    status = Err(e);
                    break;
                }
            }
        }
    }
    if let Err(e) = status {
        return Err(e);
    }
    if let Err(e) = r.close(compact) {
        return Err(InferError::Witness(e));
    }
    Ok(Lengths {
        wire: count,
        types: len,
        nodes: used,
        witness_bits: w.pos as u32,
    })
}

pub(crate) fn decode_for_assembly(
    program: &[u8],
    mode: codec::Mode,
    leading_zero: bool,
    network_cmrs: &[[u8; 32]],
    wire: &mut [WireNode],
    hidden: &mut [[u8; 32]],
    map: &mut [u32],
) -> Result<(u32, u32), CodecError> {
    if !leading_zero && !network_cmrs.is_empty() {
        return Err(CodecError::Jet);
    }
    codec::decode_wire_dag(program, mode, leading_zero, wire, hidden, map)
}

/// Decode Core jets with or without a zero selector. Use an empty catalog
/// for standalone Core. Pass program as word_bits to exec_into. To decode
/// extension jets, use [assemble_bitcoin_program_into] or
/// [assemble_elements_program_into] with the corresponding profile.
pub fn decode_and_build_arena(
    program: &[u8],
    compact: &[u8],
    mode: codec::Mode,
    leading_zero: bool,
    network_cmrs: &[[u8; 32]],
    wire: &mut [WireNode],
    hidden: &mut [[u8; 32]],
    vars: &mut [Var],
    work: &mut [u32],
    tree: &mut [Branch],
    map: &mut [u32],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    witness_bits: &mut [u8],
) -> Result<Lengths, InferError> {
    let count =
        match decode_for_assembly(program, mode, leading_zero, network_cmrs, wire, hidden, map) {
            Ok((n, _)) => n,
            Err(e) => return Err(InferError::Program(e)),
        };
    infer_and_build_arena(
        wire,
        count,
        hidden,
        program,
        compact,
        mode,
        network_cmrs,
        vars,
        work,
        tree,
        map,
        tys,
        tmrs,
        nodes,
        roots,
        witness_bits,
    )
}

/// Decode and type a Bitcoin program. Redeem mode enforces a unit arrow,
/// complete witness consumption and maximal sharing. Pass the live nodes and
/// roots to [crate::admission::consensus_bounds_profile_into] with
/// [codec::Profile::Bitcoin].
pub fn assemble_bitcoin_program_into(
    program: &[u8],
    compact: &[u8],
    mode: codec::Mode,
    wire: &mut [WireNode],
    hidden: &mut [[u8; 32]],
    vars: &mut [Var],
    work: &mut [u32],
    tree: &mut [Branch],
    map: &mut [u32],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    witness_bits: &mut [u8],
) -> Result<Lengths, InferError> {
    let count =
        match codec::decode_profile(program, mode, codec::Profile::Bitcoin, wire, hidden, map) {
            Ok((n, _)) => n,
            Err(e) => return Err(InferError::Program(e)),
        };
    infer_and_build_arena(
        wire,
        count,
        hidden,
        program,
        compact,
        mode,
        &BITCOIN_JET_CMRS,
        vars,
        work,
        tree,
        map,
        tys,
        tmrs,
        nodes,
        roots,
        witness_bits,
    )
}

/// Decode and type an Elements program. Redeem mode enforces a unit arrow,
/// complete witness consumption and maximal sharing. Pass the live nodes and
/// roots to [crate::admission::consensus_bounds_profile_into] with
/// [codec::Profile::Elements].
pub fn assemble_elements_program_into(
    program: &[u8],
    compact: &[u8],
    mode: codec::Mode,
    wire: &mut [WireNode],
    hidden: &mut [[u8; 32]],
    vars: &mut [Var],
    work: &mut [u32],
    tree: &mut [Branch],
    map: &mut [u32],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    witness_bits: &mut [u8],
) -> Result<Lengths, InferError> {
    let count =
        match codec::decode_profile(program, mode, codec::Profile::Elements, wire, hidden, map) {
            Ok((n, _)) => n,
            Err(e) => return Err(InferError::Program(e)),
        };
    infer_and_build_arena(
        wire,
        count,
        hidden,
        program,
        compact,
        mode,
        &ELEMENTS_JET_CMRS,
        vars,
        work,
        tree,
        map,
        tys,
        tmrs,
        nodes,
        roots,
        witness_bits,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bit_machine::ExecError;
    use crate::codec::{Mode::*, *};
    use crate::jets::catalog::{CORE_JET_CMRS, CORE_JET_COSTS, CORE_JET_COUNT};
    use crate::test_arena::Arena;

    fn node(tag: u32, left: u32, right: u32) -> WireNode {
        WireNode { tag, left, right }
    }

    fn encode(wire: &[WireNode]) -> Vec<u8> {
        encode_hidden(wire, [0x55; 32])
    }

    fn encode_hidden(wire: &[WireNode], hidden: [u8; 32]) -> Vec<u8> {
        let mut out = vec![0; wire.len() * 40];
        let bits = encode_wire_dag(
            wire,
            &[hidden],
            &[0x80],
            Expression,
            false,
            &mut vec![0; wire.len()],
            &mut out,
        )
        .unwrap();
        out.truncate(bits.div_ceil(8) as usize);
        out
    }

    fn build(p: &[u8], wit: &[u8], mode: Mode) -> Result<(Arena, Vec<u8>), InferError> {
        let n = decode_natural(&mut BitReader::new(0), p).unwrap() as usize;
        let v = PREDEFINED as usize + 6 * n;
        let mut wire = vec![EMPTY_WIRE; n];
        let mut hidden = vec![[0; 32]; n];
        let mut stack = vec![0; v * 2 + 2];
        let mut vars = vec![EMPTY_VAR; v];
        let mut map = vec![0; n];
        let mut bits = vec![0xff; 128];
        let mut a = Arena::new();
        let z = decode_and_build_arena(
            p,
            wit,
            mode,
            false,
            &[],
            &mut wire,
            &mut hidden,
            &mut vars,
            &mut stack,
            &mut vec![EMPTY_BRANCH; v],
            &mut map,
            &mut a.tys,
            &mut a.tmrs,
            &mut a.nodes,
            &mut a.roots,
            &mut bits,
        );
        let z = match z {
            Ok(z) => z,
            Err(e) => return Err(e),
        };
        a.ty_len = z.types;
        a.node_len = z.nodes;
        bits.truncate(z.witness_bits.div_ceil(8) as usize);
        for (i, t) in a.tys[..a.ty_len].iter().enumerate() {
            assert!(!a.tys[..i].contains(t));
            if i > 0 {
                assert!(t.left < i as u32 && t.right < i as u32);
            }
        }
        for (i, &id) in map.iter().enumerate() {
            if id != u32::MAX {
                let n = a.nodes[id as usize];
                assert_eq!(arrow(&vars, i as u32), Ok((n.src_ty, n.tgt_ty)));
            }
        }
        let mut out = vec![0xff; p.len()];
        encode_wire_dag(&wire, &hidden, p, mode, false, &mut stack, &mut out).unwrap();
        assert_eq!(out, p);
        let mut check = vec![EMPTY_WIRE; n];
        decode_wire_dag(&out, mode, false, &mut check, &mut hidden, &mut stack).unwrap();
        assert_eq!(check, wire);
        Ok((a, bits))
    }

    fn run(p: &[u8], wit: &[u8], expected: Result<Vec<u8>, ExecError>) -> NodeRoots {
        let (a, bits) = build(p, wit, Redeem).unwrap();
        let root = (a.node_len - 1) as u32;
        assert_eq!(a.run(root, &[], &bits, p), expected);
        a.roots[root as usize]
    }

    #[test]
    fn checked_network_jets_reject_wrong_shapes_without_writing() {
        let mut a = Arena::new();
        let hash = a.word(8);
        let index = a.word(5);
        let outpoint = a.prod(hash, index);
        let reversed = a.prod(index, hash);
        let empty = a.prod(a.one, a.one);
        let saved = (a.nodes[0], a.roots[0]);
        for elements in [false, true] {
            let push = if elements {
                node_push_elements_jet
            } else {
                node_push_bitcoin_jet
            };
            let id = if elements {
                elements::JET_CURRENT_PREV_OUTPOINT
            } else {
                bitcoin::JET_CURRENT_PREV_OUTPOINT
            };
            for (s, t, jet) in [
                (empty, outpoint, id),
                (a.one, reversed, id),
                (a.one, outpoint, u32::MAX),
                (a.one, a.one, 0),
            ] {
                assert_eq!(
                    push(
                        &a.tys,
                        &a.tmrs,
                        a.ty_len,
                        &mut a.nodes,
                        &mut a.roots,
                        &mut a.node_len,
                        s,
                        t,
                        jet
                    ),
                    Err(NodeError::InvalidType)
                );
                assert_eq!(a.node_len, 0);
                assert_eq!((a.nodes[0], a.roots[0]), saved);
            }
        }
    }

    #[test]
    fn cycles_and_mismatches() {
        // Shared iden has type A -> A. Composition with take(iden)
        // forces A = A x B, a genuine occurs-check failure.
        let cycle = encode(&[node(IDEN, 0, 0), node(TAKE, 0, 0), node(COMP, 0, 1)]);
        assert_eq!(
            build(&cycle, &[], Expression).err(),
            Some(InferError::Occurs)
        );
        let mismatch = encode(&[EMPTY_WIRE, node(JET, 0, 0), node(COMP, 0, 1)]);
        assert_eq!(
            build(&mismatch, &[], Expression).err(),
            Some(InferError::Mismatch)
        );
        let product = encode(&[EMPTY_WIRE, node(PAIR, 0, 0)]);
        assert_eq!(
            build(&product, &[], Redeem).err(),
            Some(InferError::NotProgram)
        );
        let (a, _) = build(&product, &[], Expression).unwrap();
        assert_eq!(a.ty_len, 2);
        assert_eq!(a.tys[1].bit_width, 0);
        assert_eq!(a.tys[1].tag, TY_PROD);
        assert_eq!(a.nodes[0].src_ty, 0);
        assert_eq!(
            infer_types(
                &[EMPTY_WIRE],
                1,
                &mut [],
                &mut [],
                &mut [],
                &mut [],
                &mut []
            ),
            Err(InferError::Workspace)
        );
    }

    #[test]
    fn all_core_arrows() {
        assert_eq!(core::mem::size_of::<Node>(), 32);
        for id in 0..CORE_JET_COUNT as u32 {
            let p = encode(&[node(JET, id, 0)]);
            let (a, _) = build(&p, &[], Expression).unwrap();
            assert_eq!(a.roots[0].cmr, CORE_JET_CMRS[id as usize]);
            assert_eq!(a.nodes[0].aux0, id);
            a.bounds(&CORE_JET_COSTS);
        }
    }

    fn hex(h: [u8; 32]) -> String {
        h.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn redemption_checks_sharing_after_witness_close() {
        let duplicate = [0xa8, 0x40, 0x20];
        let error = Some(InferError::SharingNotMaximal);
        assert_eq!(build(&duplicate, &[], Redeem).err(), error);
        assert!(build(&duplicate, &[], Expression).is_ok());
        run(&[0x88, 0], &[], Ok(vec![]));

        // Two witnesses of the same bit type feed a shared case.
        let p = [0xcd, 0xd2, 0x10, 0x14, 0xe0, 0x50, 0x50];
        for w in [0, 0xc0] {
            assert_eq!(build(&p, &[w], Redeem).err(), error);
        }
        for w in [0x40, 0x80] {
            run(&p, &[w], Ok(vec![]));
        }
        assert_eq!(
            build(&p, &[1], Redeem).err(),
            Some(InferError::Witness(CodecError::Padding))
        );
    }

    #[test]
    fn hidden_records_share_one_identity_space_with_live_nodes() {
        let w = node(WITNESS, 0, 0);
        let h = node(HIDDEN, 0, 0);
        let case = node(CASE, 1, 2);
        let p = encode(&[
            w,
            EMPTY_WIRE,
            h,
            case,
            h,
            node(CASE, 3, 4),
            node(COMP, 0, 5),
        ]);
        assert_eq!(
            build(&p, &[0], Redeem).err(),
            Some(InferError::SharingNotMaximal)
        );
        let shared = [w, EMPTY_WIRE, h, case, node(CASE, 3, 2), node(COMP, 0, 4)];
        run(&encode(&shared), &[0], Ok(vec![]));

        let wire = [w, EMPTY_WIRE, h, case, node(COMP, 0, 3)];
        let (a, _) = build(&encode(&wire), &[0], Redeem).unwrap();
        let mut unit = a.roots[1];
        for raw in [unit.cmr, unit.ihr] {
            run(&encode_hidden(&wire, raw), &[0], Ok(vec![]));
        }
        // Inject a cross-domain collision without assuming a SHA preimage.
        unit.ihr = crate::merkle::hidden_identity_hash(unit.cmr);
        let mut ids = [[0; 32]; 2];
        collect_wire_identities_into(
            &[h, EMPTY_WIRE],
            2,
            &[unit.cmr],
            &[u32::MAX, 0],
            &[unit],
            &mut ids,
        )
        .unwrap();
        assert_eq!(ids, [unit.ihr; 2]);
        assert_eq!(
            check_maximal_sharing_into(&ids, &mut [0; 2], &mut [0; 2]),
            Err(InferError::SharingNotMaximal)
        );
    }

    #[test]
    fn radix_order_and_capacity() {
        let mut ids = [[0; 32]; 33];
        for (i, id) in ids[..32].iter_mut().enumerate() {
            id[i] = 255;
        }
        let mut a = [u32::MAX; 34];
        let mut b = a;
        check_maximal_sharing_into(&ids, &mut a, &mut b).unwrap();
        assert_eq!(a[..33], (0..33).rev().collect::<Vec<_>>());
        assert_eq!((a[33], b[33]), (u32::MAX, u32::MAX));
        for (n, m) in [(32, 33), (33, 32)] {
            assert_eq!(
                check_maximal_sharing_into(&ids, &mut a[..n], &mut b[..m]),
                Err(InferError::Workspace)
            );
        }
        ids[32] = ids[0];
        assert_eq!(
            check_maximal_sharing_into(&ids, &mut a, &mut b),
            Err(InferError::SharingNotMaximal)
        );
        assert_eq!(&a[31..33], &[0, 32]);
    }

    #[test]
    fn programs_and_shared_witness() {
        run(&[0x24], &[], Ok(vec![]));
        let p = [0xaf, 0x80, 0x80];
        let good = run(&p, &[0x80], Ok(vec![]));
        let bad = run(&p, &[0], Err(ExecError::JetFailed));
        assert_eq!(
            hex(good.cmr),
            "a405416bcc7ae2c62534b27485020b29929a73a7e16ee63b512ed7b4655075fb"
        );
        assert_eq!(
            hex(good.ihr),
            "b2a68215786d4fd350d9a1954f965914ed8e36d6e092036438f0cafe6e9ad635"
        );
        assert_eq!(good.cmr, bad.cmr);
        assert_ne!(good.imr, bad.imr);
        for (w, e) in [
            (&[][..], CodecError::Eof),
            (&[0x81], CodecError::Padding),
            (&[0x80, 0], CodecError::TrailingBytes),
        ] {
            assert_eq!(build(&p, w, Redeem).err(), Some(InferError::Witness(e)));
        }
        // rust-simplicity src/node/redeem.rs shared witness and disconnect3.
        let shared = run(
            &[0xc9, 0xc4, 0x6d, 0xb8, 0x82, 0x30, 0x10],
            &[0xde, 0xad, 0xbe, 0xef],
            Ok(vec![]),
        );
        assert_eq!(
            hex(shared.amr),
            "1f98ab7a78af799dc2efd3f4288a5934f288a73502b79db581eaf7342798a415"
        );
        let disc = run(&[0xc9, 0x09, 0x20, 0x74, 0x90, 0x40], &[], Ok(vec![]));
        assert_eq!(
            hex(disc.ihr),
            "85313720ee43ae0ee03f88b05e6d9e4494308c6897bdeb3e93b94559c3317484"
        );
        let word = encode(&[node(WORD, 0, 0), node(JET, 0, 0), node(COMP, 0, 1)]);
        run(&word, &[], Ok(vec![]));
    }

    #[test]
    fn both_assertions_and_case() {
        for select in [INJL, INJR] {
            let mut wire = vec![EMPTY_WIRE, node(select, 0, 0), node(PAIR, 1, 0), EMPTY_WIRE];
            let mut case = wire.clone();
            case.extend([node(CASE, 3, 3), node(COMP, 2, 4)]);
            run(&encode(&case), &[], Ok(vec![]));
            wire.extend([node(HIDDEN, 0, 0), node(CASE, 3, 4), node(COMP, 2, 5)]);
            run(
                &encode(&wire),
                &[],
                if select == INJL {
                    Ok(vec![])
                } else {
                    Err(ExecError::AssertFailed)
                },
            );
            wire.swap(3, 4);
            run(
                &encode(&wire),
                &[],
                if select == INJR {
                    Ok(vec![])
                } else {
                    Err(ExecError::AssertFailed)
                },
            );
        }
    }

    #[test]
    fn deep_zero_width_sharing_and_interning() {
        let mut wire = vec![EMPTY_WIRE];
        for i in 0..256 {
            wire.push(node(PAIR, i, i));
        }
        let (a, _) = build(&encode(&wire), &[], Expression).unwrap();
        assert_eq!(a.ty_len, 257);
        let mut r = BitReader::new(0);
        let mut w = BitWriter::new(0);
        assert_eq!(
            hash_compact_value_and_materialize(&mut r, &[], &a.tys, 256, &mut [], &mut w, &mut []),
            Ok(crate::sha256::hash_bytes(&[]))
        );
        let p = encode(&[
            EMPTY_WIRE,
            node(INJL, 0, 0),
            node(INJR, 0, 0),
            node(PAIR, 1, 2),
        ]);
        let (a, _) = build(&p, &[], Expression).unwrap();
        assert_eq!(a.ty_len, 3);
        assert_eq!(a.nodes[1].tgt_ty, a.nodes[2].tgt_ty);
    }
}
