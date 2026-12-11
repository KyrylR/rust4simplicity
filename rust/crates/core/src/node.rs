//! Zero-allocation arena of type-checked Simplicity DAG nodes and their Merkle
//! roots, matching `RedeemNode` in `rust-simplicity/src/node/redeem.rs`.
//!
//! A node arena is a caller-owned pair of slices `nodes` and `roots` plus a
//! length `node_len`: node `i < node_len` is one combinator whose children are
//! earlier nodes, so the arena is a topologically ordered DAG (a child may be
//! shared by any number of parents), and `roots[i]` holds its CMR, IMR, IHR,
//! and AMR. Node types are indices into a type arena `tys[..ty_len]` with TMRs
//! `tmrs[..ty_len]`, built by [`crate::types`].
//!
//! Each `node_push_*` appends one combinator after checking it against the
//! typing rule of the `Simplicity.Term` constructor of the same name
//! (`Spec/Term.lean`). Types are compared by arena index, so a type that
//! occurs in several places must be one shared entry (as
//! [`ty_push_word`](crate::types::ty_push_word) shares the halves of each
//! word). The roots are computed from the children's roots exactly as
//! `RedeemData::new` does; in particular every IHR is
//! [`ihr_finalize`]`(imr, A, B)` of the node's own IMR and arrow `A ⊢ B`. On
//! error a push leaves `node_len` and the live prefix `[0, node_len)`
//! unchanged.
//!
//! Every function is written for Hax/Charon/Aeneas extraction and binary-level
//! verification: every slice index is guarded immediately before access, and
//! there are no iterators, closures, recursion, `?`, `unwrap`, or heap
//! allocation.

#![forbid(unsafe_code)]
#![allow(
    clippy::question_mark,
    reason = "explicit `match` keeps extraction free of `Try`/`FromResidual` calls"
)]
#![allow(
    clippy::too_many_arguments,
    reason = "arenas are passed as flat slices and lengths, never bundled behind pointers"
)]

use crate::merkle::{
    amr_assertl, amr_assertr, amr_case, amr_comp, amr_disconnect, amr_drop, amr_fail, amr_iden,
    amr_injl, amr_injr, amr_pair, amr_take, amr_unit, amr_witness, cmr_case, cmr_comp,
    cmr_disconnect, cmr_drop, cmr_fail, cmr_iden, cmr_injl, cmr_injr, cmr_pair, cmr_take, cmr_unit,
    cmr_witness, ihr_finalize, imr_disconnect, imr_witness,
};
use crate::types::{TY_PROD, TY_SUM, TY_UNIT, TyEntry};

/// [`Node::op`] of `iden`.
pub const OP_IDEN: u32 = 0;
/// [`Node::op`] of `unit`.
pub const OP_UNIT: u32 = 1;
/// [`Node::op`] of `injl`.
pub const OP_INJL: u32 = 2;
/// [`Node::op`] of `injr`.
pub const OP_INJR: u32 = 3;
/// [`Node::op`] of `take`.
pub const OP_TAKE: u32 = 4;
/// [`Node::op`] of `drop`.
pub const OP_DROP: u32 = 5;
/// [`Node::op`] of `comp`.
pub const OP_COMP: u32 = 6;
/// [`Node::op`] of `case`.
pub const OP_CASE: u32 = 7;
/// [`Node::op`] of `assertl`.
pub const OP_ASSERTL: u32 = 8;
/// [`Node::op`] of `assertr`.
pub const OP_ASSERTR: u32 = 9;
/// [`Node::op`] of `pair`.
pub const OP_PAIR: u32 = 10;
/// [`Node::op`] of `disconnect`.
pub const OP_DISCONNECT: u32 = 11;
/// [`Node::op`] of `witness`.
pub const OP_WITNESS: u32 = 12;
/// [`Node::op`] of `fail`.
pub const OP_FAIL: u32 = 13;
/// [`Node::op`] of a constant `word`.
pub const OP_WORD: u32 = 14;
/// [`Node::op`] of a `jet`.
pub const OP_JET: u32 = 15;

/// One node of a node arena: a combinator with arrow `src_ty ⊢ tgt_ty`.
///
/// | `op`                                 | `left`       | `right`      | `aux0` |
/// |--------------------------------------|--------------|--------------|--------|
/// | `iden`, `unit`, `fail`               | 0            | 0            | 0      |
/// | `injl`, `injr`, `take`, `drop`       | child        | 0            | 0      |
/// | `comp`, `case`, `pair`, `disconnect` | left child   | right child  | 0      |
/// | `assertl`                            | left child   | 0            | 0      |
/// | `assertr`                            | 0            | right child  | 0      |
/// | `witness`                            | value offset | value length | 0      |
/// | `word`                               | bit offset   | 0            | `n`    |
/// | `jet`                                | 0            | 0            | jet id |
///
/// `aux1` and `aux2` are reserved and zero. The pruned branch of an assertion,
/// the entropy of `fail`, and the values of `witness` and `word` are committed
/// to only through the node's roots.
// `Debug` formats through `dyn Debug`, which Aeneas cannot translate, so it is
// left out of extraction (`cargo hax` builds with `--cfg hax`) along with the
// comparison impls that only tests use.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(C)]
pub struct Node {
    /// `OP_*` combinator tag.
    pub op: u32,
    /// Left child or first payload word (see the table above).
    pub left: u32,
    /// Right child or second payload word (see the table above).
    pub right: u32,
    /// Type arena index of the source type.
    pub src_ty: u32,
    /// Type arena index of the target type.
    pub tgt_ty: u32,
    /// `n` of a `word`, the caller's identifier of a `jet`, otherwise zero.
    pub aux0: u32,
    /// Reserved, zero.
    pub aux1: u32,
    /// Reserved, zero.
    pub aux2: u32,
}

/// The Merkle roots of one node.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(C)]
pub struct NodeRoots {
    /// Commitment Merkle root.
    pub cmr: [u8; 32],
    /// Identity Merkle root.
    pub imr: [u8; 32],
    /// Identity hash root: the IMR bound to the node's arrow.
    pub ihr: [u8; 32],
    /// Annotated Merkle root.
    pub amr: [u8; 32],
}

/// Node arena errors.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(u8)]
pub enum NodeError {
    /// `ty_len` exceeds `tys` or `tmrs`, or `node_len` exceeds `nodes` or
    /// `roots` when a child is read.
    OutOfBounds = 1,
    /// A child index is not below `node_len`.
    InvalidChild = 2,
    /// A type index is not below `ty_len`, a type parameter has the wrong
    /// shape (e.g. a `sum_ty` that is not a sum), or `word` has `n >= 32`.
    InvalidType = 3,
    /// The children's arrows do not fit the combinator's typing rule.
    /// Types are compared by arena index, so structurally equal duplicate
    /// entries also fail with `TypeMismatch`.
    TypeMismatch = 4,
    /// `nodes` or `roots` has no free slot at `node_len`, or `node_len` does
    /// not fit a `u32`.
    CapacityExceeded = 5,
}

/// `tys[idx]`: `OutOfBounds` if `ty_len > tys.len()`, `InvalidType` if
/// `idx >= ty_len`.
fn ty_entry(tys: &[TyEntry], ty_len: usize, idx: u32) -> Result<TyEntry, NodeError> {
    let i = idx as usize;
    if ty_len > tys.len() {
        return Err(NodeError::OutOfBounds);
    }
    if i >= ty_len {
        return Err(NodeError::InvalidType);
    }
    if i >= tys.len() {
        return Err(NodeError::OutOfBounds);
    }
    Ok(tys[i])
}

/// TMRs `(tmrs[x], tmrs[y])`: `OutOfBounds` if `ty_len` exceeds `tys` or
/// `tmrs`, `InvalidType` if `x` or `y` is not below `ty_len`.
fn ty_tmrs(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    x: u32,
    y: u32,
) -> Result<([u8; 32], [u8; 32]), NodeError> {
    let (i, j) = (x as usize, y as usize);
    if ty_len > tys.len() || ty_len > tmrs.len() {
        return Err(NodeError::OutOfBounds);
    }
    if i >= ty_len || j >= ty_len {
        return Err(NodeError::InvalidType);
    }
    if i >= tmrs.len() || j >= tmrs.len() {
        return Err(NodeError::OutOfBounds);
    }
    Ok((tmrs[i], tmrs[j]))
}

/// The TMRs returned by [`tmrs_abcd`].
type TmrsAbcd = ([u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32]);

/// TMRs `(A, B, C, D, P)` of the four types `A`, `B`, `C`, `D` in the AMR of a
/// `case`, `assertl`, `assertr`, or `disconnect` node, and of its source or
/// target product `P = tys[p]`.
fn tmrs_abcd(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    p: u32,
) -> Result<TmrsAbcd, NodeError> {
    let (ta, tb) = match ty_tmrs(tys, tmrs, ty_len, a, b) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let (tc, td) = match ty_tmrs(tys, tmrs, ty_len, c, d) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    match ty_tmrs(tys, tmrs, ty_len, p, p) {
        Ok((tp, _)) => Ok((ta, tb, tc, td, tp)),
        Err(e) => Err(e),
    }
}

/// Children `(left, right)` of `tys[idx]` if its tag is `tag`, otherwise
/// `err`.
pub(crate) fn ty_split(
    tys: &[TyEntry],
    ty_len: usize,
    idx: u32,
    tag: u32,
    err: NodeError,
) -> Result<(u32, u32), NodeError> {
    match ty_entry(tys, ty_len, idx) {
        Ok(e) if e.tag == tag => Ok((e.left, e.right)),
        Ok(_) => Err(err),
        Err(e) => Err(e),
    }
}

/// `Ok` if `tys[idx]` is the product `tys[left] × tys[right]`, otherwise
/// `TypeMismatch`.
fn ty_expect_prod(
    tys: &[TyEntry],
    ty_len: usize,
    idx: u32,
    left: u32,
    right: u32,
) -> Result<(), NodeError> {
    match ty_split(tys, ty_len, idx, TY_PROD, NodeError::TypeMismatch) {
        Ok((l, r)) if l == left && r == right => Ok(()),
        Ok(_) => Err(NodeError::TypeMismatch),
        Err(e) => Err(e),
    }
}

/// `(A, B, C)` of `tys[idx] = (A + B) × C`, otherwise `InvalidType`.
fn ty_case_split(tys: &[TyEntry], ty_len: usize, idx: u32) -> Result<(u32, u32, u32), NodeError> {
    let (ab, c) = match ty_split(tys, ty_len, idx, TY_PROD, NodeError::InvalidType) {
        Ok(lr) => lr,
        Err(e) => return Err(e),
    };
    match ty_split(tys, ty_len, ab, TY_SUM, NodeError::InvalidType) {
        Ok((a, b)) => Ok((a, b, c)),
        Err(e) => Err(e),
    }
}

/// Whether `tys[idx]` is the unit type `1`.
pub(crate) fn ty_is_unit(tys: &[TyEntry], ty_len: usize, idx: u32) -> bool {
    match ty_entry(tys, ty_len, idx) {
        Ok(e) => e.tag == TY_UNIT,
        Err(_) => false,
    }
}

/// Whether `tys[idx]` is the word type `2^(2^n)` (`Ty.word n`): `n` nested
/// products whose two halves are one shared entry, over `1 + 1`.
pub(crate) fn ty_is_word(tys: &[TyEntry], ty_len: usize, idx: u32, n: u32) -> bool {
    let mut cur = idx;
    let mut i = 0;
    while i < n {
        let e = match ty_entry(tys, ty_len, cur) {
            Ok(e) => e,
            Err(_) => return false,
        };
        if e.tag != TY_PROD || e.left != e.right {
            return false;
        }
        cur = e.left;
        i += 1;
    }
    match ty_split(tys, ty_len, cur, TY_SUM, NodeError::InvalidType) {
        Ok((l, r)) => ty_is_unit(tys, ty_len, l) && ty_is_unit(tys, ty_len, r),
        Err(_) => false,
    }
}

/// Node `idx` and its roots: `OutOfBounds` if `node_len` exceeds `nodes` or
/// `roots`, `InvalidChild` if `idx >= node_len`.
fn child(
    nodes: &[Node],
    roots: &[NodeRoots],
    node_len: usize,
    idx: u32,
) -> Result<(Node, NodeRoots), NodeError> {
    let i = idx as usize;
    if node_len > nodes.len() || node_len > roots.len() {
        return Err(NodeError::OutOfBounds);
    }
    if i >= node_len {
        return Err(NodeError::InvalidChild);
    }
    if i >= nodes.len() || i >= roots.len() {
        return Err(NodeError::OutOfBounds);
    }
    Ok((nodes[i], roots[i]))
}

/// The node `op` with arrow `src_ty ⊢ tgt_ty`; `aux1` and `aux2` are zero.
fn mk_node(op: u32, left: u32, right: u32, src_ty: u32, tgt_ty: u32, aux0: u32) -> Node {
    Node {
        op,
        left,
        right,
        src_ty,
        tgt_ty,
        aux0,
        aux1: 0,
        aux2: 0,
    }
}

/// Roots of a node `A ⊢ B` with TMRs `a` and `b`; the IHR is
/// `ihr_finalize(imr, a, b)` (`Ihr::from_imr`).
fn mk_roots(cmr: [u8; 32], imr: [u8; 32], amr: [u8; 32], a: &[u8; 32], b: &[u8; 32]) -> NodeRoots {
    NodeRoots {
        cmr,
        imr,
        ihr: ihr_finalize(&imr, a, b),
        amr,
    }
}

/// Stores `node` and `r` at slot `*node_len` and returns its index.
fn store_node(
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    node: Node,
    r: NodeRoots,
) -> Result<u32, NodeError> {
    let i = *node_len;
    if i >= nodes.len() || i >= roots.len() || i > u32::MAX as usize {
        return Err(NodeError::CapacityExceeded);
    }
    nodes[i] = node;
    roots[i] = r;
    *node_len = i + 1;
    Ok(i as u32)
}

/// Appends `iden : A ⊢ A` with `A = tys[a]`.
pub fn node_push_iden(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    a: u32,
) -> Result<u32, NodeError> {
    let (ta, _) = match ty_tmrs(tys, tmrs, ty_len, a, a) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_iden();
    let r = mk_roots(imr, imr, amr_iden(&ta), &ta, &ta);
    let node = mk_node(OP_IDEN, 0, 0, a, a, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `unit : A ⊢ 1` with `A = tys[a]` and `1 = tys[unit_ty]`.
pub fn node_push_unit(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    a: u32,
    unit_ty: u32,
) -> Result<u32, NodeError> {
    let (ta, tu) = match ty_tmrs(tys, tmrs, ty_len, a, unit_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    if !ty_is_unit(tys, ty_len, unit_ty) {
        return Err(NodeError::InvalidType);
    }
    let imr = cmr_unit();
    let r = mk_roots(imr, imr, amr_unit(&ta), &ta, &tu);
    let node = mk_node(OP_UNIT, 0, 0, a, unit_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `injl t : A ⊢ B + C`, where `t : A ⊢ B` and `B + C = tys[sum_ty]`.
pub fn node_push_injl(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    t: u32,
    sum_ty: u32,
) -> Result<u32, NodeError> {
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (b, c) = match ty_split(tys, ty_len, sum_ty, TY_SUM, NodeError::InvalidType) {
        Ok(bc) => bc,
        Err(e) => return Err(e),
    };
    if b != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, ts) = match ty_tmrs(tys, tmrs, ty_len, nt.src_ty, sum_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let (tb, tc) = match ty_tmrs(tys, tmrs, ty_len, b, c) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_injl(&rt.imr);
    let amr = amr_injl(&ta, &tb, &tc, &rt.amr);
    let r = mk_roots(cmr_injl(&rt.cmr), imr, amr, &ta, &ts);
    let node = mk_node(OP_INJL, t, 0, nt.src_ty, sum_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `injr t : A ⊢ B + C`, where `t : A ⊢ C` and `B + C = tys[sum_ty]`.
pub fn node_push_injr(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    t: u32,
    sum_ty: u32,
) -> Result<u32, NodeError> {
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (b, c) = match ty_split(tys, ty_len, sum_ty, TY_SUM, NodeError::InvalidType) {
        Ok(bc) => bc,
        Err(e) => return Err(e),
    };
    if c != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, ts) = match ty_tmrs(tys, tmrs, ty_len, nt.src_ty, sum_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let (tb, tc) = match ty_tmrs(tys, tmrs, ty_len, b, c) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_injr(&rt.imr);
    let amr = amr_injr(&ta, &tb, &tc, &rt.amr);
    let r = mk_roots(cmr_injr(&rt.cmr), imr, amr, &ta, &ts);
    let node = mk_node(OP_INJR, t, 0, nt.src_ty, sum_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `take t : A × B ⊢ C`, where `t : A ⊢ C` and `A × B = tys[prod_ty]`.
pub fn node_push_take(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    t: u32,
    prod_ty: u32,
) -> Result<u32, NodeError> {
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (a, b) = match ty_split(tys, ty_len, prod_ty, TY_PROD, NodeError::InvalidType) {
        Ok(ab) => ab,
        Err(e) => return Err(e),
    };
    if a != nt.src_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (tp, tc) = match ty_tmrs(tys, tmrs, ty_len, prod_ty, nt.tgt_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let (ta, tb) = match ty_tmrs(tys, tmrs, ty_len, a, b) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_take(&rt.imr);
    let amr = amr_take(&ta, &tb, &tc, &rt.amr);
    let r = mk_roots(cmr_take(&rt.cmr), imr, amr, &tp, &tc);
    let node = mk_node(OP_TAKE, t, 0, prod_ty, nt.tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `drop t : A × B ⊢ C`, where `t : B ⊢ C` and `A × B = tys[prod_ty]`.
pub fn node_push_drop(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    t: u32,
    prod_ty: u32,
) -> Result<u32, NodeError> {
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (a, b) = match ty_split(tys, ty_len, prod_ty, TY_PROD, NodeError::InvalidType) {
        Ok(ab) => ab,
        Err(e) => return Err(e),
    };
    if b != nt.src_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (tp, tc) = match ty_tmrs(tys, tmrs, ty_len, prod_ty, nt.tgt_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let (ta, tb) = match ty_tmrs(tys, tmrs, ty_len, a, b) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_drop(&rt.imr);
    let amr = amr_drop(&ta, &tb, &tc, &rt.amr);
    let r = mk_roots(cmr_drop(&rt.cmr), imr, amr, &tp, &tc);
    let node = mk_node(OP_DROP, t, 0, prod_ty, nt.tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `comp s t : A ⊢ C`, where `s : A ⊢ B` and `t : B ⊢ C`.
pub fn node_push_comp(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    s: u32,
    t: u32,
) -> Result<u32, NodeError> {
    let (ns, rs) = match child(nodes, roots, *node_len, s) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    if ns.tgt_ty != nt.src_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, tc) = match ty_tmrs(tys, tmrs, ty_len, ns.src_ty, nt.tgt_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let (tb, _) = match ty_tmrs(tys, tmrs, ty_len, ns.tgt_ty, ns.tgt_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_comp(&rs.imr, &rt.imr);
    let amr = amr_comp(&ta, &tb, &tc, &rs.amr, &rt.amr);
    let r = mk_roots(cmr_comp(&rs.cmr, &rt.cmr), imr, amr, &ta, &tc);
    let node = mk_node(OP_COMP, s, t, ns.src_ty, nt.tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `case s t : (A + B) × C ⊢ D`, where `s : A × C ⊢ D`,
/// `t : B × C ⊢ D`, and `(A + B) × C = tys[prod_ab_c]`.
pub fn node_push_case(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    s: u32,
    t: u32,
    prod_ab_c: u32,
) -> Result<u32, NodeError> {
    let (ns, rs) = match child(nodes, roots, *node_len, s) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (a, b, c) = match ty_case_split(tys, ty_len, prod_ab_c) {
        Ok(abc) => abc,
        Err(e) => return Err(e),
    };
    if let Err(e) = ty_expect_prod(tys, ty_len, ns.src_ty, a, c) {
        return Err(e);
    }
    if let Err(e) = ty_expect_prod(tys, ty_len, nt.src_ty, b, c) {
        return Err(e);
    }
    if ns.tgt_ty != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let d = ns.tgt_ty;
    let (ta, tb, tc, td, tp) = match tmrs_abcd(tys, tmrs, ty_len, a, b, c, d, prod_ab_c) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_case(&rs.imr, &rt.imr);
    let amr = amr_case(&ta, &tb, &tc, &td, &rs.amr, &rt.amr);
    let r = mk_roots(cmr_case(&rs.cmr, &rt.cmr), imr, amr, &tp, &td);
    let node = mk_node(OP_CASE, s, t, prod_ab_c, d, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `assertl s cmr_r : (A + B) × C ⊢ D`, where `s : A × C ⊢ D`, the
/// pruned right branch has CMR `cmr_r`, and `(A + B) × C = tys[prod_ab_c]`.
pub fn node_push_assertl(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    s: u32,
    cmr_r: &[u8; 32],
    prod_ab_c: u32,
) -> Result<u32, NodeError> {
    let (ns, rs) = match child(nodes, roots, *node_len, s) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (a, b, c) = match ty_case_split(tys, ty_len, prod_ab_c) {
        Ok(abc) => abc,
        Err(e) => return Err(e),
    };
    if let Err(e) = ty_expect_prod(tys, ty_len, ns.src_ty, a, c) {
        return Err(e);
    }
    let d = ns.tgt_ty;
    let (ta, tb, tc, td, tp) = match tmrs_abcd(tys, tmrs, ty_len, a, b, c, d, prod_ab_c) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_case(&rs.imr, cmr_r);
    let amr = amr_assertl(&ta, &tb, &tc, &td, &rs.amr, cmr_r);
    let r = mk_roots(cmr_case(&rs.cmr, cmr_r), imr, amr, &tp, &td);
    let node = mk_node(OP_ASSERTL, s, 0, prod_ab_c, d, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `assertr cmr_l t : (A + B) × C ⊢ D`, where the pruned left branch
/// has CMR `cmr_l`, `t : B × C ⊢ D`, and `(A + B) × C = tys[prod_ab_c]`.
pub fn node_push_assertr(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    cmr_l: &[u8; 32],
    t: u32,
    prod_ab_c: u32,
) -> Result<u32, NodeError> {
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (a, b, c) = match ty_case_split(tys, ty_len, prod_ab_c) {
        Ok(abc) => abc,
        Err(e) => return Err(e),
    };
    if let Err(e) = ty_expect_prod(tys, ty_len, nt.src_ty, b, c) {
        return Err(e);
    }
    let d = nt.tgt_ty;
    let (ta, tb, tc, td, tp) = match tmrs_abcd(tys, tmrs, ty_len, a, b, c, d, prod_ab_c) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_case(cmr_l, &rt.imr);
    let amr = amr_assertr(&ta, &tb, &tc, &td, cmr_l, &rt.amr);
    let r = mk_roots(cmr_case(cmr_l, &rt.cmr), imr, amr, &tp, &td);
    let node = mk_node(OP_ASSERTR, 0, t, prod_ab_c, d, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `pair s t : A ⊢ B × C`, where `s : A ⊢ B`, `t : A ⊢ C`, and
/// `B × C = tys[prod_bc]`.
pub fn node_push_pair(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    s: u32,
    t: u32,
    prod_bc: u32,
) -> Result<u32, NodeError> {
    let (ns, rs) = match child(nodes, roots, *node_len, s) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (b, c) = match ty_split(tys, ty_len, prod_bc, TY_PROD, NodeError::InvalidType) {
        Ok(bc) => bc,
        Err(e) => return Err(e),
    };
    if ns.src_ty != nt.src_ty || b != ns.tgt_ty || c != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, tp) = match ty_tmrs(tys, tmrs, ty_len, ns.src_ty, prod_bc) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let (tb, tc) = match ty_tmrs(tys, tmrs, ty_len, b, c) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_pair(&rs.imr, &rt.imr);
    let amr = amr_pair(&ta, &tb, &tc, &rs.amr, &rt.amr);
    let r = mk_roots(cmr_pair(&rs.cmr, &rt.cmr), imr, amr, &ta, &tp);
    let node = mk_node(OP_PAIR, s, t, ns.src_ty, prod_bc, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `disconnect s t : A ⊢ B × D`, where `s : 2^256 × A ⊢ B × C`,
/// `t : C ⊢ D`, and `B × D = tys[prod_bd]`. The `2^256` factor must be a
/// `Ty.word 8` entry.
pub fn node_push_disconnect(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    s: u32,
    t: u32,
    prod_bd: u32,
) -> Result<u32, NodeError> {
    let (ns, rs) = match child(nodes, roots, *node_len, s) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (nt, rt) = match child(nodes, roots, *node_len, t) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (b, d) = match ty_split(tys, ty_len, prod_bd, TY_PROD, NodeError::InvalidType) {
        Ok(bd) => bd,
        Err(e) => return Err(e),
    };
    let (w, a) = match ty_split(tys, ty_len, ns.src_ty, TY_PROD, NodeError::TypeMismatch) {
        Ok(wa) => wa,
        Err(e) => return Err(e),
    };
    if !ty_is_word(tys, ty_len, w, 8) {
        return Err(NodeError::TypeMismatch);
    }
    let c = nt.src_ty;
    if let Err(e) = ty_expect_prod(tys, ty_len, ns.tgt_ty, b, c) {
        return Err(e);
    }
    if d != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, tb, tc, td, tp) = match tmrs_abcd(tys, tmrs, ty_len, a, b, c, d, prod_bd) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = imr_disconnect(&rs.imr, &rt.imr);
    let amr = amr_disconnect(&ta, &tb, &tc, &td, &rs.amr, &rt.amr);
    let r = mk_roots(cmr_disconnect(&rs.cmr), imr, amr, &ta, &tp);
    let node = mk_node(OP_DISCONNECT, s, t, a, prod_bd, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `witness v : A ⊢ B` with `A = tys[src_ty]` and `B = tys[tgt_ty]`,
/// where `value_hash` is the SHA-256 of the value encoding of `v`, and the
/// caller stores the padded Bit Machine encoding (`val_len` bits) at `val_offset`.
pub fn node_push_witness(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    src_ty: u32,
    tgt_ty: u32,
    val_offset: u32,
    val_len: u32,
    value_hash: &[u8; 32],
) -> Result<u32, NodeError> {
    let (ta, tb) = match ty_tmrs(tys, tmrs, ty_len, src_ty, tgt_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = imr_witness(value_hash, &tb);
    let r = mk_roots(
        cmr_witness(),
        imr,
        amr_witness(&ta, &tb, value_hash),
        &ta,
        &tb,
    );
    let node = mk_node(OP_WITNESS, val_offset, val_len, src_ty, tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends `fail (h1 || h2) : A ⊢ B` with `A = tys[src_ty]` and
/// `B = tys[tgt_ty]`.
pub fn node_push_fail(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    src_ty: u32,
    tgt_ty: u32,
    h1: &[u8; 32],
    h2: &[u8; 32],
) -> Result<u32, NodeError> {
    let (ta, tb) = match ty_tmrs(tys, tmrs, ty_len, src_ty, tgt_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let imr = cmr_fail(h1, h2);
    let r = mk_roots(imr, imr, amr_fail(h1, h2), &ta, &tb);
    let node = mk_node(OP_FAIL, 0, 0, src_ty, tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends the constant `word n w : 1 ⊢ 2^(2^n)` with `1 = tys[unit_ty]`,
/// `2^(2^n) = tys[word_ty]`, and `n < 32`, whose `2^n` bits the caller keeps
/// at `bit_offset`. `word_cmr` is `Cmr::const_word(w)`, which is also the IMR
/// and AMR (`Imr::const_word`, `Amr::const_word`).
pub fn node_push_word(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    unit_ty: u32,
    word_ty: u32,
    n: u32,
    bit_offset: u32,
    word_cmr: &[u8; 32],
) -> Result<u32, NodeError> {
    let (tu, tw) = match ty_tmrs(tys, tmrs, ty_len, unit_ty, word_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    if n >= 32 || !ty_is_unit(tys, ty_len, unit_ty) || !ty_is_word(tys, ty_len, word_ty, n) {
        return Err(NodeError::InvalidType);
    }
    let r = mk_roots(*word_cmr, *word_cmr, *word_cmr, &tu, &tw);
    let node = mk_node(OP_WORD, bit_offset, 0, unit_ty, word_ty, n);
    store_node(nodes, roots, node_len, node, r)
}

/// Appends a jet `A ⊢ B` with `A = tys[src_ty]`, `B = tys[tgt_ty]`, caller
/// identifier `jet_id`, and CMR `jet_cmr`, which is also its IMR and AMR
/// (`Imr::jet`, `Amr::jet`).
///
/// This low-level primitive leaves the correspondence between arrow, ID and
/// CMR unchecked. For core jets use [`crate::jets::core::node_push_core_jet`].
pub fn node_push_jet(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    src_ty: u32,
    tgt_ty: u32,
    jet_id: u32,
    jet_cmr: &[u8; 32],
) -> Result<u32, NodeError> {
    let (ta, tb) = match ty_tmrs(tys, tmrs, ty_len, src_ty, tgt_ty) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    let r = mk_roots(*jet_cmr, *jet_cmr, *jet_cmr, &ta, &tb);
    let node = mk_node(OP_JET, 0, 0, src_ty, tgt_ty, jet_id);
    store_node(nodes, roots, node_len, node, r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merkle::cmr_jet;
    use crate::sha256::hash_bytes;
    use crate::types::{ty_push_prod, ty_push_sum, ty_push_unit, ty_push_word, ty_unit_entry};

    const TY_CAP: usize = 64;
    const NODE_CAP: usize = 32;

    struct Arena {
        tys: [TyEntry; TY_CAP],
        tmrs: [[u8; 32]; TY_CAP],
        ty_len: usize,
        nodes: [Node; NODE_CAP],
        roots: [NodeRoots; NODE_CAP],
        node_len: usize,
    }

    /// Calls `node_push_$f` on the whole arena of `$a`.
    macro_rules! push {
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

    impl Arena {
        fn new() -> Self {
            Arena {
                tys: [ty_unit_entry(); TY_CAP],
                tmrs: [[0; 32]; TY_CAP],
                ty_len: 0,
                nodes: [mk_node(0, 0, 0, 0, 0, 0); NODE_CAP],
                roots: [NodeRoots {
                    cmr: [0; 32],
                    imr: [0; 32],
                    ihr: [0; 32],
                    amr: [0; 32],
                }; NODE_CAP],
                node_len: 0,
            }
        }
        fn unit(&mut self) -> u32 {
            ty_push_unit(&mut self.tys, &mut self.tmrs, &mut self.ty_len).unwrap()
        }
        fn sum(&mut self, l: u32, r: u32) -> u32 {
            ty_push_sum(&mut self.tys, &mut self.tmrs, &mut self.ty_len, l, r).unwrap()
        }
        fn prod(&mut self, l: u32, r: u32) -> u32 {
            ty_push_prod(&mut self.tys, &mut self.tmrs, &mut self.ty_len, l, r).unwrap()
        }
        fn word(&mut self, n: u32) -> u32 {
            ty_push_word(&mut self.tys, &mut self.tmrs, &mut self.ty_len, n).unwrap()
        }
        fn tmr(&self, ty: u32) -> [u8; 32] {
            self.tmrs[ty as usize]
        }
        fn node(&self, i: u32) -> Node {
            self.nodes[i as usize]
        }
        fn roots(&self, i: u32) -> NodeRoots {
            self.roots[i as usize]
        }
        /// Asserts that `root` is the last node, has arrow `src ⊢ tgt`, and
        /// has CMR, AMR, and IHR `want`.
        fn assert_program(&self, name: &str, root: u32, src: u32, tgt: u32, want: [&str; 3]) {
            assert_eq!(root as usize + 1, self.node_len, "{name}: root is last");
            let n = self.node(root);
            assert_eq!((n.src_ty, n.tgt_ty), (src, tgt), "{name}: arrow");
            let r = self.roots(root);
            assert_eq!(r.cmr, hex32(want[0]), "{name}: CMR");
            assert_eq!(r.amr, hex32(want[1]), "{name}: AMR");
            assert_eq!(r.ihr, hex32(want[2]), "{name}: IHR");
            assert_eq!(r.ihr, ihr_finalize(&r.imr, &self.tmr(src), &self.tmr(tgt)));
        }
    }

    fn hex32(s: &str) -> [u8; 32] {
        assert_eq!(s.len(), 64);
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
        }
        out
    }

    /// CMR of `Core::Verify : 2 ⊢ 1`.
    const VERIFY_CMR: &str = "cdca2a05e52cefa59dc7a5b0dae22098fb896e3913bfdd446b594e1f9250783e";
    /// CMR of `Core::Eq32 : 2^64 ⊢ 2`.
    const EQ32_CMR: &str = "f5d6edc8b6164e125bbbef08c9e08a1e6fd492f5bdca6fdc8b5f5a6f05c5ab96";
    /// The pruned-branch CMR in `assert_lr`.
    const DEADBEEF: &str = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef";

    // The five programs below are the consensus test vectors of
    // `rust-simplicity/src/node/redeem.rs`; every unconstrained type variable
    // is finalized to `1`, as `RedeemNode::decode` does.

    /// `shared_grandchild`: id1 = iden; cp2 = comp id1 id1; cp3 = comp cp2 cp2;
    /// main = comp cp3 cp2.
    #[test]
    fn shared_grandchild() {
        let mut a = Arena::new();
        let one = a.unit();
        let id1 = push!(a, node_push_iden, one).unwrap();
        let cp2 = push!(a, node_push_comp, id1, id1).unwrap();
        let cp3 = push!(a, node_push_comp, cp2, cp2).unwrap();
        let main = push!(a, node_push_comp, cp3, cp2).unwrap();
        a.assert_program(
            "shared_grandchild",
            main,
            one,
            one,
            [
                "8a54101335ca2cf7e933d74cdb15f99becc4e540799ba5e2d19c00c9d7219e71",
                "74e868bd640c250bc45522085158a9723fc7e277bb16a8d582c4012ebbb1f6f1",
                "39b8f72bd1539de87d26673890603d6548cfc8b68571d996bdf9b1d8b557bd35",
            ],
        );
    }

    /// `assert_lr`, first program. Its encoding decodes to
    /// input0 = pair (injl unit) (injl unit) : 1 ⊢ 2 × 2 (the upstream comment
    /// says `pair (injl unit) unit`); asst = assertl unit h : 2 × 2 ⊢ 1;
    /// main = comp input0 asst.
    #[test]
    fn assertl() {
        let mut a = Arena::new();
        let one = a.unit();
        let two = a.sum(one, one);
        let one_two = a.prod(one, two);
        let two_two = a.prod(two, two);
        let h = hex32(DEADBEEF);
        let unit = push!(a, node_push_unit, one, one).unwrap();
        let bit = push!(a, node_push_injl, unit, two).unwrap();
        let input0 = push!(a, node_push_pair, bit, bit, two_two).unwrap();
        let unit12 = push!(a, node_push_unit, one_two, one).unwrap();
        let asst = push!(a, node_push_assertl, unit12, &h, two_two).unwrap();
        let main = push!(a, node_push_comp, input0, asst).unwrap();
        assert_eq!(
            a.node(asst),
            mk_node(OP_ASSERTL, unit12, 0, two_two, one, 0)
        );
        a.assert_program(
            "assertl",
            main,
            one,
            one,
            [
                "abdd773fc7a503908739b4a63198416fdd470948830cb5a6516b98fe0a3bfa85",
                "1362ee53ae75218ed51dc4bd46cdbfa585f934ac6c6c3ff787e27dce91ccd80b",
                "251c6778129e0f12da3f2388ab30184e815e9d9456b5931e54802a6715d9ca42",
            ],
        );
    }

    /// `assert_lr`, second program: input1 = pair (injr unit) (injr unit);
    /// asst = assertr h unit : 2 × 2 ⊢ 1; main = comp input1 asst.
    #[test]
    fn assertr() {
        let mut a = Arena::new();
        let one = a.unit();
        let two = a.sum(one, one);
        let one_two = a.prod(one, two);
        let two_two = a.prod(two, two);
        let h = hex32(DEADBEEF);
        let unit = push!(a, node_push_unit, one, one).unwrap();
        let bit = push!(a, node_push_injr, unit, two).unwrap();
        let input1 = push!(a, node_push_pair, bit, bit, two_two).unwrap();
        let unit12 = push!(a, node_push_unit, one_two, one).unwrap();
        let asst = push!(a, node_push_assertr, &h, unit12, two_two).unwrap();
        let main = push!(a, node_push_comp, input1, asst).unwrap();
        assert_eq!(
            a.node(asst),
            mk_node(OP_ASSERTR, 0, unit12, two_two, one, 0)
        );
        a.assert_program(
            "assertr",
            main,
            one,
            one,
            [
                "f6c678dfb180b94567a9d524e05fbc893f6905e0e3db931ff01dc2701e783d4c",
                "212d4fa3dbe2b33db1e11bb6f4cc973be5de0896a3775387a06056483b8feb0f",
                "7a583edcc733b6bba66998110be403ac61fab2d93fc09ba3c84ab2509b538043",
            ],
        );
    }

    /// `disconnect`, with T = 2^256 × 1: id1 = iden : T ⊢ T; pr2 = pair id1 id1;
    /// disc3 = disconnect pr2 pr2 : 1 ⊢ T × (T × T); ut4 = unit;
    /// main = comp disc3 ut4.
    #[test]
    fn disconnect() {
        let mut a = Arena::new();
        let one = a.unit();
        let w8 = a.word(8);
        let t = a.prod(w8, one);
        let tt = a.prod(t, t);
        let t_tt = a.prod(t, tt);
        let id1 = push!(a, node_push_iden, t).unwrap();
        let pr2 = push!(a, node_push_pair, id1, id1, tt).unwrap();
        let disc3 = push!(a, node_push_disconnect, pr2, pr2, t_tt).unwrap();
        let ut4 = push!(a, node_push_unit, t_tt, one).unwrap();
        let main = push!(a, node_push_comp, disc3, ut4).unwrap();
        assert_eq!(
            a.node(disc3),
            mk_node(OP_DISCONNECT, pr2, pr2, one, t_tt, 0)
        );
        a.assert_program(
            "disconnect",
            main,
            one,
            one,
            [
                "afe8f5f8bd3f64bfa51d2f29ffa22523604d9654c0d9862dbf2dc67ba097cbb2",
                "15239708cb7b448cedc6a0b6401dce86ed74084056dd95831928860dd0c3ca67",
                "9cdacb48b16e108ccbd6bcbce459a64056df285c2dc6e02dca6d13c4b1530fb0",
            ],
        );
        // The CMR commits to the left branch only; the IMR to both.
        let (rd, rp) = (a.roots(disc3), a.roots(pr2));
        assert_eq!(rd.cmr, cmr_disconnect(&rp.cmr));
        assert_eq!(rd.imr, imr_disconnect(&rp.imr, &rp.imr));
    }

    /// `decode_shared_witnesses`: wit = witness 0xdeadbeef : 1 ⊢ 2^32;
    /// main = comp (comp (pair wit wit) jet_eq_32) jet_verify.
    #[test]
    fn decode_shared_witnesses() {
        let mut a = Arena::new();
        let one = a.unit();
        let two = a.sum(one, one);
        let w32 = a.word(5);
        let w64 = a.prod(w32, w32);
        let value_hash = hash_bytes(&[0xde, 0xad, 0xbe, 0xef]);
        let wit = push!(a, node_push_witness, one, w32, 0, 32, &value_hash).unwrap();
        let pr = push!(a, node_push_pair, wit, wit, w64).unwrap();
        let eq = push!(a, node_push_jet, w64, two, 1, &hex32(EQ32_CMR)).unwrap();
        let eqw = push!(a, node_push_comp, pr, eq).unwrap();
        let verify = push!(a, node_push_jet, two, one, 2, &hex32(VERIFY_CMR)).unwrap();
        let main = push!(a, node_push_comp, eqw, verify).unwrap();
        assert_eq!(a.node(wit), mk_node(OP_WITNESS, 0, 32, one, w32, 0));
        assert_eq!(a.node(eq), mk_node(OP_JET, 0, 0, w64, two, 1));
        a.assert_program(
            "decode_shared_witnesses",
            main,
            one,
            one,
            [
                "ee2d966aeccfba7f1f1e54bc130237a6ae575db9c1132193d513aeb14b18151a",
                "1f98ab7a78af799dc2efd3f4288a5934f288a73502b79db581eaf7342798a415",
                "ce44dd4dfa9589ee67ad70fd1122421baf0b37b2b18d244702c93a9cf032dd17",
            ],
        );
    }

    /// A jet's CMR is the IHR of its specification wrapped by `cmr_jet`; checks
    /// per-node IHRs of `take`, `assertr`, `fail`, and `injl` against upstream.
    #[test]
    fn jet_and_word_specifications() {
        let mut a = Arena::new();
        let one = a.unit();
        let two = a.sum(one, one);
        let two_one = a.prod(two, one);
        let one_one = a.prod(one, one);

        // `Core::Verify`: comp (pair iden unit) (assertr cmr(fail 0) (take iden)) : 2 ⊢ 1.
        let fail = push!(a, node_push_fail, one_one, one, &[0; 32], &[0; 32]).unwrap();
        let fail_cmr = a.roots(fail).cmr;
        assert_eq!(fail_cmr, cmr_fail(&[0; 32], &[0; 32]));
        assert_eq!(a.roots(fail).imr, fail_cmr);
        assert_eq!(a.roots(fail).amr, amr_fail(&[0; 32], &[0; 32]));
        let iden2 = push!(a, node_push_iden, two).unwrap();
        let unit2 = push!(a, node_push_unit, two, one).unwrap();
        let pair = push!(a, node_push_pair, iden2, unit2, two_one).unwrap();
        let iden1 = push!(a, node_push_iden, one).unwrap();
        let take = push!(a, node_push_take, iden1, one_one).unwrap();
        let asst = push!(a, node_push_assertr, &fail_cmr, take, two_one).unwrap();
        let spec = push!(a, node_push_comp, pair, asst).unwrap();
        assert_eq!(a.node(take), mk_node(OP_TAKE, iden1, 0, one_one, one, 0));
        assert_eq!(cmr_jet(44, &a.roots(spec).ihr), hex32(VERIFY_CMR));

        // `Cmr::const_word(&Word::u1(0))`: the IHR of the scribe `injl unit : 1 ⊢ 2`
        // as a weight-1 jet.
        let unit1 = push!(a, node_push_unit, one, one).unwrap();
        let bit0 = push!(a, node_push_injl, unit1, two).unwrap();
        let word_cmr = cmr_jet(1, &a.roots(bit0).ihr);
        assert_eq!(
            word_cmr,
            hex32("a51cfd799d0bc368f48208032fc3881953f35aa7fd2b985cb237cbad143e30d2")
        );

        // `word` and `jet` nodes take their CMR as IMR and AMR, and bind it to
        // their arrow only in the IHR (`RedeemData::new`).
        let w = push!(a, node_push_word, one, two, 0, 7, &word_cmr).unwrap();
        assert_eq!(a.node(w), mk_node(OP_WORD, 7, 0, one, two, 0));
        let want = NodeRoots {
            cmr: word_cmr,
            imr: word_cmr,
            ihr: ihr_finalize(&word_cmr, &a.tmr(one), &a.tmr(two)),
            amr: word_cmr,
        };
        assert_eq!(a.roots(w), want);
        let jet_cmr = hex32(VERIFY_CMR);
        let j = push!(a, node_push_jet, two, one, 9, &jet_cmr).unwrap();
        let want = NodeRoots {
            cmr: jet_cmr,
            imr: jet_cmr,
            ihr: ihr_finalize(&jet_cmr, &a.tmr(two), &a.tmr(one)),
            amr: jet_cmr,
        };
        assert_eq!(a.roots(j), want);
        assert_ne!(want.ihr, jet_cmr);

        // `word 5` over a `ty_push_word` entry.
        let w32 = a.word(5);
        let w = push!(a, node_push_word, one, w32, 5, 64, &[7; 32]).unwrap();
        assert_eq!(a.node(w), mk_node(OP_WORD, 64, 0, one, w32, 5));
    }

    /// `drop`, `injr`, and `case` against the Merkle primitives; `case`,
    /// `assertl`, and `assertr` share CMR and IMR but not AMR.
    #[test]
    fn case_and_assertions() {
        let mut a = Arena::new();
        let one = a.unit();
        let two = a.sum(one, one);
        let one_two = a.prod(one, two);
        let two_two = a.prod(two, two);
        let (t1, t2, t12, t22) = (a.tmr(one), a.tmr(two), a.tmr(one_two), a.tmr(two_two));

        // s = drop iden : 1 × 2 ⊢ 2; t = injr (unit) ∘ ... : 1 × 2 ⊢ 2.
        let iden = push!(a, node_push_iden, two).unwrap();
        let s = push!(a, node_push_drop, iden, one_two).unwrap();
        let unit = push!(a, node_push_unit, one_two, one).unwrap();
        let t = push!(a, node_push_injr, unit, two).unwrap();
        let (rs, rt) = (a.roots(s), a.roots(t));
        assert_eq!(a.node(s), mk_node(OP_DROP, iden, 0, one_two, two, 0));
        assert_eq!(rs.cmr, cmr_drop(&cmr_iden()));
        assert_eq!(rs.amr, amr_drop(&t1, &t2, &t2, &amr_iden(&t2)));
        assert_eq!(rs.ihr, ihr_finalize(&rs.imr, &t12, &t2));
        assert_eq!(rt.cmr, cmr_injr(&cmr_unit()));
        assert_eq!(rt.amr, amr_injr(&t12, &t1, &t1, &amr_unit(&t12)));

        let case = push!(a, node_push_case, s, t, two_two).unwrap();
        let al = push!(a, node_push_assertl, s, &rt.cmr, two_two).unwrap();
        let ar = push!(a, node_push_assertr, &rs.cmr, t, two_two).unwrap();
        assert_eq!(a.node(case), mk_node(OP_CASE, s, t, two_two, two, 0));
        let (rc, rl, rr) = (a.roots(case), a.roots(al), a.roots(ar));
        assert_eq!(rc.cmr, cmr_case(&rs.cmr, &rt.cmr));
        assert_eq!(rc.amr, amr_case(&t1, &t1, &t2, &t2, &rs.amr, &rt.amr));
        assert_eq!(rc.ihr, ihr_finalize(&rc.imr, &t22, &t2));
        assert_eq!((rl.cmr, rl.imr, rl.ihr), (rc.cmr, rc.imr, rc.ihr));
        assert_eq!((rr.cmr, rr.imr, rr.ihr), (rc.cmr, rc.imr, rc.ihr));
        assert_eq!(rl.amr, amr_assertl(&t1, &t1, &t2, &t2, &rs.amr, &rt.cmr));
        assert_eq!(rr.amr, amr_assertr(&t1, &t1, &t2, &t2, &rs.cmr, &rt.amr));
        assert!(rc.amr != rl.amr && rc.amr != rr.amr && rl.amr != rr.amr);
    }

    #[test]
    fn layout() {
        assert_eq!(core::mem::size_of::<Node>(), 32);
        assert_eq!(core::mem::align_of::<Node>(), 4);
        assert_eq!(core::mem::size_of::<NodeRoots>(), 128);
        assert_eq!(core::mem::align_of::<NodeRoots>(), 1);
        assert_eq!(core::mem::size_of::<NodeError>(), 1);
        let codes = [
            NodeError::OutOfBounds,
            NodeError::InvalidChild,
            NodeError::InvalidType,
            NodeError::TypeMismatch,
            NodeError::CapacityExceeded,
        ];
        for (code, e) in (1u8..).zip(codes) {
            assert_eq!(e as u8, code);
        }
    }

    /// Asserts that `node_push_$f` fails with `$want` and leaves the arena unchanged.
    macro_rules! fails {
        ($a:expr, $want:expr, $f:ident $(, $arg:expr)* $(,)?) => {{
            let before = ($a.node_len, $a.nodes, $a.roots);
            assert_eq!(push!($a, $f $(, $arg)*), Err($want));
            assert_eq!(($a.node_len, $a.nodes, $a.roots), before);
        }};
    }

    #[test]
    fn error_paths() {
        let mut a = Arena::new();
        let one = a.unit();
        let two = a.sum(one, one);
        let one_two = a.prod(one, two);
        let two_two = a.prod(two, two);
        let w7 = a.word(7);
        let w7_one = a.prod(w7, one);
        let w8 = a.word(8);
        let w8_one = a.prod(w8, one);
        let w8_two = a.prod(w8, two);
        // `2^128 × 2^128` with unshared halves: equal TMR to `w8`, but not `Ty.word 8`
        // by index.
        let w7b = a.word(7);
        let w8_unshared = a.prod(w7, w7b);
        assert_eq!(a.tmr(w8_unshared), a.tmr(w8));
        let w8u_one = a.prod(w8_unshared, one);
        let bad_ty = a.ty_len as u32;
        let id1 = push!(a, node_push_iden, one).unwrap();
        let id2 = push!(a, node_push_iden, two).unwrap();
        let unit12 = push!(a, node_push_unit, one_two, one).unwrap();
        let s8 = push!(a, node_push_iden, w8_one).unwrap();
        let s7 = push!(a, node_push_iden, w7_one).unwrap();
        let s8u = push!(a, node_push_iden, w8u_one).unwrap();
        let bad_node = a.node_len as u32;
        let h = [0; 32];

        // InvalidChild: a child index not below `node_len`.
        let e = NodeError::InvalidChild;
        fails!(a, e, node_push_comp, id1, bad_node);
        fails!(a, e, node_push_comp, bad_node, id1);
        fails!(a, e, node_push_injl, u32::MAX, two);
        fails!(a, e, node_push_assertl, bad_node, &h, two_two);
        fails!(a, e, node_push_assertr, &h, bad_node, two_two);
        fails!(a, e, node_push_disconnect, s8, bad_node, w8_one);

        // InvalidType: a type index not below `ty_len`, or a type parameter of
        // the wrong shape.
        let e = NodeError::InvalidType;
        fails!(a, e, node_push_iden, bad_ty);
        fails!(a, e, node_push_witness, one, bad_ty, 0, 0, &h);
        fails!(a, e, node_push_fail, bad_ty, one, &h, &h);
        fails!(a, e, node_push_jet, one, u32::MAX, 0, &h);
        fails!(a, e, node_push_unit, one, two);
        fails!(a, e, node_push_injl, id1, one_two);
        fails!(a, e, node_push_injr, id1, bad_ty);
        fails!(a, e, node_push_take, id1, two);
        fails!(a, e, node_push_drop, id1, one);
        fails!(a, e, node_push_case, unit12, unit12, one_two);
        fails!(a, e, node_push_assertr, &h, unit12, two);
        fails!(a, e, node_push_pair, id1, id1, two);
        fails!(a, e, node_push_disconnect, s8, id1, two);
        fails!(a, e, node_push_word, one, two, 32, 0, &h);
        fails!(a, e, node_push_word, one, w8, 7, 0, &h);
        fails!(a, e, node_push_word, one, w8_one, 9, 0, &h);
        fails!(a, e, node_push_word, one, w8_unshared, 8, 0, &h);
        fails!(a, e, node_push_word, one, one_two, 1, 0, &h);
        fails!(a, e, node_push_word, two, two, 0, 0, &h);

        // TypeMismatch: child arrows that do not fit the typing rule.
        let e = NodeError::TypeMismatch;
        fails!(a, e, node_push_comp, id1, id2);
        fails!(a, e, node_push_injl, id2, two);
        fails!(a, e, node_push_injr, id2, two);
        fails!(a, e, node_push_take, id2, one_two);
        fails!(a, e, node_push_drop, id1, one_two);
        fails!(a, e, node_push_pair, id1, id2, two_two);
        fails!(a, e, node_push_pair, id2, id2, one_two);
        // `case`: `s` source not `A × C`, `t` source not `B × C`, unequal targets.
        fails!(a, e, node_push_case, id2, unit12, two_two);
        fails!(a, e, node_push_case, unit12, id2, two_two);
        let drop2 = push!(a, node_push_drop, id2, one_two).unwrap();
        fails!(a, e, node_push_case, unit12, drop2, two_two);
        fails!(a, e, node_push_assertl, id1, &h, two_two);
        fails!(a, e, node_push_assertr, &h, id2, two_two);
        // `disconnect s t`: `s : 2^256 × A ⊢ B × C`, `t : C ⊢ D`, `B × D = tys[prod_bd]`.
        fails!(a, e, node_push_disconnect, id1, id1, w8_one);
        fails!(a, e, node_push_disconnect, s7, id1, w8_one);
        fails!(a, e, node_push_disconnect, s8u, id1, w8_one);
        fails!(a, e, node_push_disconnect, s8, id2, w8_one);
        fails!(a, e, node_push_disconnect, s8, id1, two_two);
        fails!(a, e, node_push_disconnect, s8, id1, w8_two);
        let d = push!(a, node_push_disconnect, s8, id1, w8_one).unwrap();
        assert_eq!(a.node(d), mk_node(OP_DISCONNECT, s8, id1, one, w8_one, 0));

        // OutOfBounds: `ty_len` past a type slice, `node_len` past a node slice.
        let e = Err(NodeError::OutOfBounds);
        let len = a.node_len;
        let mut l = len;
        let (tys, tmrs, ty_len) = (&a.tys, &a.tmrs, a.ty_len);
        let (nodes, roots) = (&mut a.nodes, &mut a.roots);
        assert_eq!(
            node_push_iden(&tys[..2], tmrs, ty_len, nodes, roots, &mut l, one),
            e
        );
        assert_eq!(
            node_push_iden(tys, &tmrs[..2], ty_len, nodes, roots, &mut l, one),
            e
        );
        let r = node_push_comp(tys, tmrs, ty_len, &mut nodes[..1], roots, &mut l, id1, id1);
        assert_eq!(r, e);
        let r = node_push_pair(
            tys,
            tmrs,
            ty_len,
            nodes,
            &mut roots[..1],
            &mut l,
            id1,
            id1,
            two,
        );
        assert_eq!(r, e);
        let r = node_push_case(
            &tys[..3],
            tmrs,
            ty_len,
            nodes,
            roots,
            &mut l,
            unit12,
            unit12,
            two_two,
        );
        assert_eq!(r, e);

        // CapacityExceeded: no free slot in `nodes` or `roots`.
        let e = Err(NodeError::CapacityExceeded);
        assert_eq!(
            node_push_iden(tys, tmrs, ty_len, &mut nodes[..len], roots, &mut l, one),
            e
        );
        let r = node_push_comp(
            tys,
            tmrs,
            ty_len,
            nodes,
            &mut roots[..len],
            &mut l,
            id1,
            id1,
        );
        assert_eq!(r, e);
        let r = node_push_jet(
            tys,
            tmrs,
            ty_len,
            &mut nodes[..1],
            roots,
            &mut l,
            one,
            one,
            0,
            &h,
        );
        assert_eq!(r, e);
        assert_eq!(l, len);

        // An arena fills up exactly.
        let mut b = Arena::new();
        let one = b.unit();
        for i in 0..NODE_CAP {
            assert_eq!(push!(b, node_push_iden, one), Ok(i as u32));
        }
        fails!(b, NodeError::CapacityExceeded, node_push_iden, one);
        assert_eq!(b.node_len, NODE_CAP);
    }
}
