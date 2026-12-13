//! Type-checked Simplicity DAG nodes and their Merkle roots.
//!
//! The caller owns parallel `nodes` and `roots` slices with a common live prefix `..node_len`.
//! Children precede their parents and may be shared.
//! The source and target of each node index the type arena built by [`crate::types`].
//! Type equality means equal indices, so repeated types must share an entry.
//!
//! Each `node_push_*` checks the corresponding typing rule from `Simplicity.Term` in `Spec/Term.lean`.
//! A successful push appends a node and the four roots computed as in `rust-simplicity`'s `RedeemData::new`.
//! [`ihr_finalize`] binds the IMR to the node's arrow `A ⊢ B`.
//! A failed push preserves `node_len` and the entire live prefix.
//!
//! Track A verifies the constructors.
//! Track B uses the same `#[repr(C)]` [`Node`] layout for `r4s_total_cells`.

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

/// A combinator with arrow `src_ty ⊢ tgt_ty`.
///
/// | `op` | `left` | `right` | `aux0` |
/// |---|---|---|---|
/// | `iden`, `unit`, `fail` | 0 | 0 | 0 |
/// | `injl`, `injr`, `take`, `drop` | child | 0 | 0 |
/// | `comp`, `case`, `pair`, `disconnect` | left child | right child | 0 |
/// | `assertl` | left child | 0 | 0 |
/// | `assertr` | 0 | right child | 0 |
/// | `witness` | bit offset | bit length | 0 |
/// | `word` | bit offset | 0 | `n` |
/// | `jet` | 0 | 0 | jet ID |
///
/// The reserved fields `aux1` and `aux2` are zero.
/// The roots alone commit to hidden branches, `fail` entropy and the values of `witness` and `word`.
// Exclude dynamic formatting and test comparisons from extraction.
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
    /// Identity hash root binding the IMR to the node's arrow.
    pub ihr: [u8; 32],
    /// Annotated Merkle root.
    pub amr: [u8; 32],
}

/// Node arena errors.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(u8)]
pub enum NodeError {
    /// `ty_len` exceeds `tys` or `tmrs`, or `node_len` exceeds `nodes` or `roots` when a child is read.
    OutOfBounds = 1,
    /// A child index is not below `node_len`.
    InvalidChild = 2,
    /// A type index or shape is invalid, or a word has `n >= 32`.
    InvalidType = 3,
    /// The children's arrows do not fit the combinator's typing rule.
    /// Types are compared by arena index, so structurally equal duplicate entries also fail with `TypeMismatch`.
    TypeMismatch = 4,
    /// `nodes` or `roots` has no free slot at `node_len`, or `node_len` does not fit a `u32`.
    CapacityExceeded = 5,
}

/// Read `tys[idx]` or return `OutOfBounds` for an oversized arena and `InvalidType` for an invalid index.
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

/// Read both type roots, checking the lengths of `tys` and `tmrs` before the indices `x` and `y`.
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

/// Read the four type roots needed for the AMR of a case, assertion or disconnect.
/// The fifth root belongs to the source or target product `P = tys[p]`.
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
    let (ta, tb) = checked!(t: ty_tmrs(tys, tmrs, ty_len, a, b));
    let (tc, td) = checked!(t: ty_tmrs(tys, tmrs, ty_len, c, d));
    let (tp, _) = checked!(p: ty_tmrs(tys, tmrs, ty_len, p, p));
    Ok((ta, tb, tc, td, tp))
}

/// Children `(left, right)` of `tys[idx]` if its tag is `tag`, otherwise `err`.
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

/// `Ok` if `tys[idx]` is the product `tys[left] × tys[right]`, otherwise `TypeMismatch`.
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
    let (ab, c) = checked!(lr: ty_split(tys, ty_len, idx, TY_PROD, NodeError::InvalidType));
    let (a, b) = checked!(p: ty_split(tys, ty_len, ab, TY_SUM, NodeError::InvalidType));
    Ok((a, b, c))
}

/// Whether `tys[idx]` is the unit type `1`.
pub(crate) fn ty_is_unit(tys: &[TyEntry], ty_len: usize, idx: u32) -> bool {
    match ty_entry(tys, ty_len, idx) {
        Ok(e) => e.tag == TY_UNIT,
        Err(_) => false,
    }
}

/// Check whether `tys[idx]` represents `Ty.word n`.
/// The word has `n` nested products with shared halves over `1 + 1`.
pub(crate) fn ty_is_word(tys: &[TyEntry], ty_len: usize, idx: u32, n: u32) -> bool {
    let mut cur = idx;
    let mut i = 0;
    while i < n {
        let Ok(e) = ty_entry(tys, ty_len, cur) else {
            return false;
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

/// Fetch a child and its roots, checking both slice lengths before the child index.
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

/// Build a node with arrow `src_ty ⊢ tgt_ty` and zeroed reserved fields.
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

/// Compute the roots for `A ⊢ B` using `ihr_finalize(imr, a, b)` for the IHR.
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

/// Append `iden` with arrow `A ⊢ A`, where `A = tys[a]`.
pub fn node_push_iden(
    tys: &[TyEntry],
    tmrs: &[[u8; 32]],
    ty_len: usize,
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    node_len: &mut usize,
    a: u32,
) -> Result<u32, NodeError> {
    let (ta, _) = checked!(t: ty_tmrs(tys, tmrs, ty_len, a, a));
    let imr = cmr_iden();
    let r = mk_roots(imr, imr, amr_iden(&ta), &ta, &ta);
    let node = mk_node(OP_IDEN, 0, 0, a, a, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `unit` with arrow `A ⊢ 1`, where `A = tys[a]` and `1 = tys[unit_ty]`.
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
    let (ta, tu) = checked!(t: ty_tmrs(tys, tmrs, ty_len, a, unit_ty));
    if !ty_is_unit(tys, ty_len, unit_ty) {
        return Err(NodeError::InvalidType);
    }
    let imr = cmr_unit();
    let r = mk_roots(imr, imr, amr_unit(&ta), &ta, &tu);
    let node = mk_node(OP_UNIT, 0, 0, a, unit_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `injl t` with arrow `A ⊢ B + C`, where `t` has arrow `A ⊢ B` and `B + C = tys[sum_ty]`.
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
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    let (b, c) = checked!(bc: ty_split(tys, ty_len, sum_ty, TY_SUM, NodeError::InvalidType));
    if b != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, ts) = checked!(t: ty_tmrs(tys, tmrs, ty_len, nt.src_ty, sum_ty));
    let (tb, tc) = checked!(t: ty_tmrs(tys, tmrs, ty_len, b, c));
    let imr = cmr_injl(&rt.imr);
    let amr = amr_injl(&ta, &tb, &tc, &rt.amr);
    let r = mk_roots(cmr_injl(&rt.cmr), imr, amr, &ta, &ts);
    let node = mk_node(OP_INJL, t, 0, nt.src_ty, sum_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `injr t` with arrow `A ⊢ B + C`, where `t` has arrow `A ⊢ C` and `B + C = tys[sum_ty]`.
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
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    let (b, c) = checked!(bc: ty_split(tys, ty_len, sum_ty, TY_SUM, NodeError::InvalidType));
    if c != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, ts) = checked!(t: ty_tmrs(tys, tmrs, ty_len, nt.src_ty, sum_ty));
    let (tb, tc) = checked!(t: ty_tmrs(tys, tmrs, ty_len, b, c));
    let imr = cmr_injr(&rt.imr);
    let amr = amr_injr(&ta, &tb, &tc, &rt.amr);
    let r = mk_roots(cmr_injr(&rt.cmr), imr, amr, &ta, &ts);
    let node = mk_node(OP_INJR, t, 0, nt.src_ty, sum_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `take t` with arrow `A × B ⊢ C`, where `t` has arrow `A ⊢ C` and `A × B = tys[prod_ty]`.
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
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    let (a, b) = checked!(ab: ty_split(tys, ty_len, prod_ty, TY_PROD, NodeError::InvalidType));
    if a != nt.src_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (tp, tc) = checked!(t: ty_tmrs(tys, tmrs, ty_len, prod_ty, nt.tgt_ty));
    let (ta, tb) = checked!(t: ty_tmrs(tys, tmrs, ty_len, a, b));
    let imr = cmr_take(&rt.imr);
    let amr = amr_take(&ta, &tb, &tc, &rt.amr);
    let r = mk_roots(cmr_take(&rt.cmr), imr, amr, &tp, &tc);
    let node = mk_node(OP_TAKE, t, 0, prod_ty, nt.tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `drop t` with arrow `A × B ⊢ C`, where `t` has arrow `B ⊢ C` and `A × B = tys[prod_ty]`.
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
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    let (a, b) = checked!(ab: ty_split(tys, ty_len, prod_ty, TY_PROD, NodeError::InvalidType));
    if b != nt.src_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (tp, tc) = checked!(t: ty_tmrs(tys, tmrs, ty_len, prod_ty, nt.tgt_ty));
    let (ta, tb) = checked!(t: ty_tmrs(tys, tmrs, ty_len, a, b));
    let imr = cmr_drop(&rt.imr);
    let amr = amr_drop(&ta, &tb, &tc, &rt.amr);
    let r = mk_roots(cmr_drop(&rt.cmr), imr, amr, &tp, &tc);
    let node = mk_node(OP_DROP, t, 0, prod_ty, nt.tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Compose `s` and `t` with arrows `A ⊢ B` and `B ⊢ C` to obtain `A ⊢ C`.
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
    let (ns, rs) = checked!(c: child(nodes, roots, *node_len, s));
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    if ns.tgt_ty != nt.src_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, tc) = checked!(t: ty_tmrs(tys, tmrs, ty_len, ns.src_ty, nt.tgt_ty));
    let (tb, _) = checked!(t: ty_tmrs(tys, tmrs, ty_len, ns.tgt_ty, ns.tgt_ty));
    let imr = cmr_comp(&rs.imr, &rt.imr);
    let amr = amr_comp(&ta, &tb, &tc, &rs.amr, &rt.amr);
    let r = mk_roots(cmr_comp(&rs.cmr, &rt.cmr), imr, amr, &ta, &tc);
    let node = mk_node(OP_COMP, s, t, ns.src_ty, nt.tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `case s t` with input `tys[prod_ab_c] = (A + B) × C`.
/// The branches must have arrows `A × C ⊢ D` and `B × C ⊢ D`.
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
    let (ns, rs) = checked!(c: child(nodes, roots, *node_len, s));
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    let (a, b, c) = checked!(abc: ty_case_split(tys, ty_len, prod_ab_c));
    checked!(ty_expect_prod(tys, ty_len, ns.src_ty, a, c));
    checked!(ty_expect_prod(tys, ty_len, nt.src_ty, b, c));
    if ns.tgt_ty != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let d = ns.tgt_ty;
    let (ta, tb, tc, td, tp) = checked!(t: tmrs_abcd(tys, tmrs, ty_len, a, b, c, d, prod_ab_c));
    let imr = cmr_case(&rs.imr, &rt.imr);
    let amr = amr_case(&ta, &tb, &tc, &td, &rs.amr, &rt.amr);
    let r = mk_roots(cmr_case(&rs.cmr, &rt.cmr), imr, amr, &tp, &td);
    let node = mk_node(OP_CASE, s, t, prod_ab_c, d, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `assertl` with input `tys[prod_ab_c] = (A + B) × C`.
/// The live branch `s` has arrow `A × C ⊢ D` and `cmr_r` commits to the hidden right branch.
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
    let (ns, rs) = checked!(c: child(nodes, roots, *node_len, s));
    let (a, b, c) = checked!(abc: ty_case_split(tys, ty_len, prod_ab_c));
    checked!(ty_expect_prod(tys, ty_len, ns.src_ty, a, c));
    let d = ns.tgt_ty;
    let (ta, tb, tc, td, tp) = checked!(t: tmrs_abcd(tys, tmrs, ty_len, a, b, c, d, prod_ab_c));
    let imr = cmr_case(&rs.imr, cmr_r);
    let amr = amr_assertl(&ta, &tb, &tc, &td, &rs.amr, cmr_r);
    let r = mk_roots(cmr_case(&rs.cmr, cmr_r), imr, amr, &tp, &td);
    let node = mk_node(OP_ASSERTL, s, 0, prod_ab_c, d, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `assertr` with input `tys[prod_ab_c] = (A + B) × C`.
/// The live branch `t` has arrow `B × C ⊢ D` and `cmr_l` commits to the hidden left branch.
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
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    let (a, b, c) = checked!(abc: ty_case_split(tys, ty_len, prod_ab_c));
    checked!(ty_expect_prod(tys, ty_len, nt.src_ty, b, c));
    let d = nt.tgt_ty;
    let (ta, tb, tc, td, tp) = checked!(t: tmrs_abcd(tys, tmrs, ty_len, a, b, c, d, prod_ab_c));
    let imr = cmr_case(cmr_l, &rt.imr);
    let amr = amr_assertr(&ta, &tb, &tc, &td, cmr_l, &rt.amr);
    let r = mk_roots(cmr_case(cmr_l, &rt.cmr), imr, amr, &tp, &td);
    let node = mk_node(OP_ASSERTR, 0, t, prod_ab_c, d, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Pair `s` and `t` with arrows `A ⊢ B` and `A ⊢ C` to produce `tys[prod_bc] = B × C`.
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
    let (ns, rs) = checked!(c: child(nodes, roots, *node_len, s));
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    let (b, c) = checked!(bc: ty_split(tys, ty_len, prod_bc, TY_PROD, NodeError::InvalidType));
    if ns.src_ty != nt.src_ty || b != ns.tgt_ty || c != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, tp) = checked!(t: ty_tmrs(tys, tmrs, ty_len, ns.src_ty, prod_bc));
    let (tb, tc) = checked!(t: ty_tmrs(tys, tmrs, ty_len, b, c));
    let imr = cmr_pair(&rs.imr, &rt.imr);
    let amr = amr_pair(&ta, &tb, &tc, &rs.amr, &rt.amr);
    let r = mk_roots(cmr_pair(&rs.cmr, &rt.cmr), imr, amr, &ta, &tp);
    let node = mk_node(OP_PAIR, s, t, ns.src_ty, prod_bc, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append `disconnect s t` with arrow `A ⊢ B × D` and output `tys[prod_bd]`.
/// The children must have arrows `2^256 × A ⊢ B × C` and `C ⊢ D`.
/// The `2^256` factor must be a `Ty.word 8` entry.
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
    let (ns, rs) = checked!(c: child(nodes, roots, *node_len, s));
    let (nt, rt) = checked!(c: child(nodes, roots, *node_len, t));
    let (b, d) = checked!(bd: ty_split(tys, ty_len, prod_bd, TY_PROD, NodeError::InvalidType));
    let (w, a) = checked!(wa: ty_split(tys, ty_len, ns.src_ty, TY_PROD, NodeError::TypeMismatch));
    if !ty_is_word(tys, ty_len, w, 8) {
        return Err(NodeError::TypeMismatch);
    }
    let c = nt.src_ty;
    checked!(ty_expect_prod(tys, ty_len, ns.tgt_ty, b, c));
    if d != nt.tgt_ty {
        return Err(NodeError::TypeMismatch);
    }
    let (ta, tb, tc, td, tp) = checked!(t: tmrs_abcd(tys, tmrs, ty_len, a, b, c, d, prod_bd));
    let imr = imr_disconnect(&rs.imr, &rt.imr);
    let amr = amr_disconnect(&ta, &tb, &tc, &td, &rs.amr, &rt.amr);
    let r = mk_roots(cmr_disconnect(&rs.cmr), imr, amr, &ta, &tp);
    let node = mk_node(OP_DISCONNECT, s, t, a, prod_bd, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append a witness with arrow `A ⊢ B` given by `src_ty` and `tgt_ty`.
/// Supply the SHA-256 hash of its compact encoding in `value_hash`.
/// The caller stores the `val_len` padded bits at `val_offset` for the Bit Machine.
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
    let (ta, tb) = checked!(t: ty_tmrs(tys, tmrs, ty_len, src_ty, tgt_ty));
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

/// Append `fail (h1 || h2)` with arrow `A ⊢ B`, where `A = tys[src_ty]` and `B = tys[tgt_ty]`.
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
    let (ta, tb) = checked!(t: ty_tmrs(tys, tmrs, ty_len, src_ty, tgt_ty));
    let imr = cmr_fail(h1, h2);
    let r = mk_roots(imr, imr, amr_fail(h1, h2), &ta, &tb);
    let node = mk_node(OP_FAIL, 0, 0, src_ty, tgt_ty, 0);
    store_node(nodes, roots, node_len, node, r)
}

/// Append a constant word with arrow `1 ⊢ 2^(2^n)` given by `unit_ty` and `word_ty`, where `n < 32`.
/// The caller supplies `2^n` bits at `bit_offset`.
/// The commitment `word_cmr` also serves as the IMR and AMR.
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
    let (tu, tw) = checked!(t: ty_tmrs(tys, tmrs, ty_len, unit_ty, word_ty));
    if n >= 32 || !ty_is_unit(tys, ty_len, unit_ty) || !ty_is_word(tys, ty_len, word_ty, n) {
        return Err(NodeError::InvalidType);
    }
    let r = mk_roots(*word_cmr, *word_cmr, *word_cmr, &tu, &tw);
    let node = mk_node(OP_WORD, bit_offset, 0, unit_ty, word_ty, n);
    store_node(nodes, roots, node_len, node, r)
}

/// Append a jet with arrow `src_ty ⊢ tgt_ty`, identifier `jet_id` and commitment `jet_cmr`.
/// The commitment also serves as the IMR and AMR.
///
/// The caller is responsible for matching the arrow, identifier and commitment.
/// For checked pushes use [`crate::jets::core::node_push_core_jet`], [`crate::jets::bitcoin::node_push_bitcoin_jet`] or [`crate::jets::elements::node_push_elements_jet`].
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
    let (ta, tb) = checked!(t: ty_tmrs(tys, tmrs, ty_len, src_ty, tgt_ty));
    let r = mk_roots(*jet_cmr, *jet_cmr, *jet_cmr, &ta, &tb);
    let node = mk_node(OP_JET, 0, 0, src_ty, tgt_ty, jet_id);
    store_node(nodes, roots, node_len, node, r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merkle::cmr_jet;
    use crate::sha256::hash_bytes;
    use crate::test_arena::{Arena, hex32, roots, try_push};

    macro_rules! fails {
        ($a:expr, $want:expr, $f:ident $(, $arg:expr)*) => {{
            let before = ($a.node_len, $a.nodes.clone(), $a.roots.clone());
            assert_eq!(try_push!($a, $f $(, $arg)*), Err($want));
            assert_eq!(($a.node_len, &$a.nodes, &$a.roots), (before.0, &before.1, &before.2));
        }};
    }

    fn assert_program_roots(a: &Arena, root: u32, want: [&str; 3]) {
        assert_eq!(root as usize + 1, a.node_len);
        let (n, r) = (a.node(root), a.roots(root));
        assert_eq!((n.src_ty, n.tgt_ty), (a.one, a.one));
        assert_eq!([r.cmr, r.amr, r.ihr], want.map(hex32));
        let unit = a.tmr(a.one);
        assert_eq!(r.ihr, ihr_finalize(&r.imr, &unit, &unit));
    }

    fn leaf_roots(a: &Arena, src: u32, tgt: u32, cmr: [u8; 32]) -> NodeRoots {
        NodeRoots {
            cmr,
            imr: cmr,
            ihr: ihr_finalize(&cmr, &a.tmr(src), &a.tmr(tgt)),
            amr: cmr,
        }
    }

    #[test]
    fn shared_grandchild_vector() {
        let mut a = Arena::new();
        let one = a.one;
        let id1 = a.iden(one);
        let cp2 = a.comp(id1, id1);
        let cp4 = a.comp(cp2, cp2);
        let main = a.comp(cp4, cp2);
        assert_program_roots(&a, main, roots::SHARED_GRANDCHILD);
    }

    #[test]
    fn disconnect_vector() {
        let mut a = Arena::new();
        let (one, w8) = (a.one, a.word(8));
        let t = a.prod(w8, one);
        let tt = a.prod(t, t);
        let t_tt = a.prod(t, tt);
        let id1 = a.iden(t);
        let pr2 = a.pair(id1, id1, tt);
        let disc3 = a.disconnect(pr2, pr2, t_tt);
        let ut4 = a.unit(t_tt);
        let main = a.comp(disc3, ut4);
        assert_eq!(
            a.node(disc3),
            mk_node(OP_DISCONNECT, pr2, pr2, one, t_tt, 0)
        );
        assert_program_roots(&a, main, roots::DISCONNECT);
        let (rd, rp) = (a.roots(disc3), a.roots(pr2));
        assert_eq!(rd.cmr, cmr_disconnect(&rp.cmr));
        assert_eq!(rd.imr, imr_disconnect(&rp.imr, &rp.imr));
    }

    #[test]
    fn shared_witness_vector() {
        let mut a = Arena::new();
        let (one, w32) = (a.one, a.word(5));
        let (two, w64) = (a.sum(one, one), a.prod(w32, w32));
        let vh = hash_bytes(&[0xde, 0xad, 0xbe, 0xef]);
        let wit = try_push!(a, node_push_witness, one, w32, 0, 32, &vh).unwrap();
        let pr = a.pair(wit, wit, w64);
        let eq = try_push!(a, node_push_jet, w64, two, 1, &hex32(roots::EQ32_CMR)).unwrap();
        let eqw = a.comp(pr, eq);
        let ver = try_push!(a, node_push_jet, two, one, 2, &hex32(roots::VERIFY_CMR)).unwrap();
        let main = a.comp(eqw, ver);
        assert_eq!(a.node(wit), mk_node(OP_WITNESS, 0, 32, one, w32, 0));
        assert_eq!(a.node(eq), mk_node(OP_JET, 0, 0, w64, two, 1));
        assert_program_roots(&a, main, roots::SHARED_WITNESS);
    }

    #[test]
    fn assert_combinator_vectors() {
        for (is_right, want) in [(false, roots::ASSERT_LEFT), (true, roots::ASSERT_RIGHT)] {
            let mut a = Arena::new();
            let (one, h) = (a.one, hex32(roots::HIDDEN_CMR));
            let two = a.sum(one, one);
            let (one_two, two_two) = (a.prod(one, two), a.prod(two, two));
            let unit = a.unit(one);
            let bit = if is_right {
                a.injr(unit, two)
            } else {
                a.injl(unit, two)
            };
            let inp = a.pair(bit, bit, two_two);
            let u12 = a.unit(one_two);
            let (asst, exp) = if is_right {
                (
                    try_push!(a, node_push_assertr, &h, u12, two_two).unwrap(),
                    mk_node(OP_ASSERTR, 0, u12, two_two, one, 0),
                )
            } else {
                (
                    try_push!(a, node_push_assertl, u12, &h, two_two).unwrap(),
                    mk_node(OP_ASSERTL, u12, 0, two_two, one, 0),
                )
            };
            assert_eq!(a.node(asst), exp);
            let main = a.comp(inp, asst);
            assert_program_roots(&a, main, want);
        }
    }

    #[test]
    fn jet_word_and_fail_specs() {
        let mut a = Arena::new();
        let one = a.one;
        let two = a.sum(one, one);
        let (t21, t11) = (a.prod(two, one), a.prod(one, one));
        let fail = try_push!(a, node_push_fail, t11, one, &[0; 32], &[0; 32]).unwrap();
        let rf = a.roots(fail);
        assert_eq!(rf.cmr, cmr_fail(&[0; 32], &[0; 32]));
        assert_eq!(rf.imr, rf.cmr);
        assert_eq!(rf.amr, amr_fail(&[0; 32], &[0; 32]));

        let (id2, u2, id1) = (a.iden(two), a.unit(two), a.iden(one));
        let (pr, tk) = (a.pair(id2, u2, t21), a.take(id1, t11));
        let asst = try_push!(a, node_push_assertr, &rf.cmr, tk, t21).unwrap();
        let spec = a.comp(pr, asst);
        assert_eq!(a.node(tk), mk_node(OP_TAKE, id1, 0, t11, one, 0));
        assert_eq!(cmr_jet(44, &a.roots(spec).ihr), hex32(roots::VERIFY_CMR));

        let u1 = a.unit(one);
        let bit0 = a.injl(u1, two);
        let wcmr = cmr_jet(1, &a.roots(bit0).ihr);
        assert_eq!(
            wcmr,
            hex32("a51cfd799d0bc368f48208032fc3881953f35aa7fd2b985cb237cbad143e30d2")
        );
        let w = try_push!(a, node_push_word, one, two, 0, 7, &wcmr).unwrap();
        assert_eq!(a.node(w), mk_node(OP_WORD, 7, 0, one, two, 0));
        assert_eq!(a.roots(w), leaf_roots(&a, one, two, wcmr));

        let jcmr = hex32(roots::VERIFY_CMR);
        let j = try_push!(a, node_push_jet, two, one, 9, &jcmr).unwrap();
        let jr = leaf_roots(&a, two, one, jcmr);
        assert_eq!(a.roots(j), jr);
        assert_ne!(jr.ihr, jcmr);

        let w32 = a.word(5);
        let w5 = try_push!(a, node_push_word, one, w32, 5, 64, &[7; 32]).unwrap();
        assert_eq!(a.node(w5), mk_node(OP_WORD, 64, 0, one, w32, 5));
    }

    #[test]
    fn case_and_assert_merkle_identities() {
        let mut a = Arena::new();
        let one = a.one;
        let two = a.sum(one, one);
        let (t12, t22) = (a.prod(one, two), a.prod(two, two));
        let (t1, t2, tm12, tm22) = (a.tmr(one), a.tmr(two), a.tmr(t12), a.tmr(t22));
        let u12 = a.unit(t12);
        let id2 = a.iden(two);
        assert_ne!(
            id2, 0,
            "DROP must distinguish its child from the unused slot"
        );
        let s = a.drop(id2, t12);
        let t = a.injr(u12, two);
        let (rs, rt) = (a.roots(s), a.roots(t));
        assert_eq!(a.node(s), mk_node(OP_DROP, id2, 0, t12, two, 0));
        assert_eq!(rs.cmr, cmr_drop(&cmr_iden()));
        assert_eq!(rs.amr, amr_drop(&t1, &t2, &t2, &amr_iden(&t2)));
        assert_eq!(rs.ihr, ihr_finalize(&rs.imr, &tm12, &t2));
        assert_eq!(rt.cmr, cmr_injr(&cmr_unit()));
        assert_eq!(rt.amr, amr_injr(&tm12, &t1, &t1, &amr_unit(&tm12)));

        let cs = a.case(s, t, t22);
        let al = try_push!(a, node_push_assertl, s, &rt.cmr, t22).unwrap();
        let ar = try_push!(a, node_push_assertr, &rs.cmr, t, t22).unwrap();
        assert_eq!(a.node(cs), mk_node(OP_CASE, s, t, t22, two, 0));
        let swapped = a.case(t, s, t22);
        assert_eq!(a.node(swapped), mk_node(OP_CASE, t, s, t22, two, 0));
        let (rc, rl, rr) = (a.roots(cs), a.roots(al), a.roots(ar));
        assert_eq!(rc.cmr, cmr_case(&rs.cmr, &rt.cmr));
        assert_eq!(rc.amr, amr_case(&t1, &t1, &t2, &t2, &rs.amr, &rt.amr));
        assert_eq!(rc.ihr, ihr_finalize(&rc.imr, &tm22, &t2));
        assert_eq!((rl.cmr, rl.imr, rl.ihr), (rc.cmr, rc.imr, rc.ihr));
        assert_eq!((rr.cmr, rr.imr, rr.ihr), (rc.cmr, rc.imr, rc.ihr));
        assert_eq!(rl.amr, amr_assertl(&t1, &t1, &t2, &t2, &rs.amr, &rt.cmr));
        assert_eq!(rr.amr, amr_assertr(&t1, &t1, &t2, &t2, &rs.cmr, &rt.amr));
        assert!(rc.amr != rl.amr && rc.amr != rr.amr && rl.amr != rr.amr);
    }

    #[test]
    fn layout_and_argument_errors() {
        use NodeError::*;
        use core::mem::{align_of, size_of};
        assert_eq!((size_of::<Node>(), align_of::<Node>()), (32, 4));
        assert_eq!((size_of::<NodeRoots>(), align_of::<NodeRoots>()), (128, 1));
        assert_eq!(size_of::<NodeError>(), 1);
        for (c, e) in (1u8..).zip([
            OutOfBounds,
            InvalidChild,
            InvalidType,
            TypeMismatch,
            CapacityExceeded,
        ]) {
            assert_eq!(e as u8, c);
        }

        let mut a = Arena::new();
        let (one, w7, w8, w7b) = (a.one, a.word(7), a.word(8), a.word(7));
        let two = a.sum(one, one);
        let (t12, t22, w7_1) = (a.prod(one, two), a.prod(two, two), a.prod(w7, one));
        let (w8_1, w8_2, w8u) = (a.prod(w8, one), a.prod(w8, two), a.prod(w7, w7b));
        assert_eq!(a.tmr(w8u), a.tmr(w8));
        let (w8u_1, bad_ty, h) = (a.prod(w8u, one), a.ty_len as u32, [0; 32]);
        let (id1, id2, u12) = (a.iden(one), a.iden(two), a.unit(t12));
        let (s8, s7, s8u) = (a.iden(w8_1), a.iden(w7_1), a.iden(w8u_1));
        let bad_n = a.node_len as u32;

        fails!(a, InvalidChild, node_push_comp, id1, bad_n);
        fails!(a, InvalidChild, node_push_comp, bad_n, id1);
        fails!(a, InvalidChild, node_push_injl, u32::MAX, two);
        fails!(a, InvalidChild, node_push_assertl, bad_n, &h, t22);
        fails!(a, InvalidChild, node_push_assertr, &h, bad_n, t22);
        fails!(a, InvalidChild, node_push_disconnect, s8, bad_n, w8_1);

        fails!(a, InvalidType, node_push_iden, bad_ty);
        fails!(a, InvalidType, node_push_witness, one, bad_ty, 0, 0, &h);
        fails!(a, InvalidType, node_push_fail, bad_ty, one, &h, &h);
        fails!(a, InvalidType, node_push_jet, one, u32::MAX, 0, &h);
        fails!(a, InvalidType, node_push_unit, one, two);
        fails!(a, InvalidType, node_push_injl, id1, t12);
        fails!(a, InvalidType, node_push_injr, id1, bad_ty);
        fails!(a, InvalidType, node_push_take, id1, two);
        fails!(a, InvalidType, node_push_drop, id1, one);
        fails!(a, InvalidType, node_push_case, u12, u12, t12);
        fails!(a, InvalidType, node_push_assertr, &h, u12, two);
        fails!(a, InvalidType, node_push_pair, id1, id1, two);
        fails!(a, InvalidType, node_push_disconnect, s8, id1, two);
        for (src, tgt, n) in [
            (one, two, 32),
            (one, w8, 7),
            (one, w8_1, 9),
            (one, w8u, 8),
            (one, t12, 1),
            (two, two, 0),
        ] {
            fails!(a, InvalidType, node_push_word, src, tgt, n, 0, &h);
        }

        fails!(a, TypeMismatch, node_push_comp, id1, id2);
        fails!(a, TypeMismatch, node_push_injl, id2, two);
        fails!(a, TypeMismatch, node_push_injr, id2, two);
        fails!(a, TypeMismatch, node_push_take, id2, t12);
        fails!(a, TypeMismatch, node_push_drop, id1, t12);
        fails!(a, TypeMismatch, node_push_pair, id1, id2, t22);
        fails!(a, TypeMismatch, node_push_pair, id2, id2, t12);
        fails!(a, TypeMismatch, node_push_case, id2, u12, t22);
        fails!(a, TypeMismatch, node_push_case, u12, id2, t22);
        let d2 = a.drop(id2, t12);
        fails!(a, TypeMismatch, node_push_case, u12, d2, t22);
        fails!(a, TypeMismatch, node_push_assertl, id1, &h, t22);
        fails!(a, TypeMismatch, node_push_assertr, &h, id2, t22);
        for (s, t, bd) in [
            (id1, id1, w8_1),
            (s7, id1, w8_1),
            (s8u, id1, w8_1),
            (s8, id2, w8_1),
            (s8, id1, t22),
            (s8, id1, w8_2),
        ] {
            fails!(a, TypeMismatch, node_push_disconnect, s, t, bd);
        }
        let d = a.disconnect(s8, id1, w8_1);
        assert_eq!(a.node(d), mk_node(OP_DISCONNECT, s8, id1, one, w8_1, 0));
    }

    #[test]
    fn arena_bounds_and_capacity_errors() {
        use NodeError::{CapacityExceeded, OutOfBounds};
        let mut a = Arena::new();
        let (one, h) = (a.one, [0; 32]);
        let two = a.sum(one, one);
        let (t12, t22) = (a.prod(one, two), a.prod(two, two));
        let (id1, u12) = (a.iden(one), a.unit(t12));

        let (len, tys, tmrs, tl) = (a.node_len, &a.tys, &a.tmrs, a.ty_len);
        let (count, nodes, roots) = (&mut a.node_len, &mut a.nodes, &mut a.roots);
        assert_eq!(
            node_push_iden(&tys[..2], tmrs, tl, nodes, roots, count, one),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_iden(tys, &tmrs[..2], tl, nodes, roots, count, one),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_comp(tys, tmrs, tl, &mut nodes[..1], roots, count, id1, id1),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_pair(tys, tmrs, tl, nodes, &mut roots[..1], count, id1, id1, two),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_case(&tys[..3], tmrs, tl, nodes, roots, count, u12, u12, t22),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_iden(tys, tmrs, tl, &mut nodes[..len], roots, count, one),
            Err(CapacityExceeded)
        );
        assert_eq!(
            node_push_comp(tys, tmrs, tl, nodes, &mut roots[..len], count, id1, id1),
            Err(CapacityExceeded)
        );
        let short = &mut nodes[..1];
        assert_eq!(
            node_push_jet(tys, tmrs, tl, short, roots, count, one, one, 0, &h),
            Err(CapacityExceeded)
        );
        assert_eq!(*count, len);

        let mut b = Arena::new();
        b.nodes.truncate(32);
        b.roots.truncate(32);
        for i in 0..32u32 {
            assert_eq!(try_push!(b, node_push_iden, b.one), Ok(i));
        }
        fails!(b, CapacityExceeded, node_push_iden, b.one);
        assert_eq!(b.node_len, 32);
    }
}
