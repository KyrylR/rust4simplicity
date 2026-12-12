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
//! Every function is written for Hax/Charon/Aeneas extraction: every slice
//! index is guarded immediately before access, and there are no iterators,
//! closures, recursion, `?`, `unwrap`, or heap allocation. Track B shares
//! `#[repr(C)]` [`Node`] layout for `r4s_total_cells`; pushes are Track A only.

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
/// Leaves the arrow/ID/CMR correspondence unchecked. For checked pushes use
/// [`crate::jets::core::node_push_core_jet`], [`crate::jets::bitcoin::node_push_bitcoin_jet`], or [`crate::jets::elements::node_push_elements_jet`].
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
    use crate::test_arena::{Arena, hex32};

    const VERIFY_CMR: &str = "cdca2a05e52cefa59dc7a5b0dae22098fb896e3913bfdd446b594e1f9250783e";
    const EQ32_CMR: &str = "f5d6edc8b6164e125bbbef08c9e08a1e6fd492f5bdca6fdc8b5f5a6f05c5ab96";
    const DEADBEEF: &str = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef";

    macro_rules! push {
        ($a:expr, $f:ident $(, $arg:expr)*) => {
            $f(&$a.tys, &$a.tmrs, $a.ty_len, &mut $a.nodes, &mut $a.roots, &mut $a.node_len $(, $arg)*)
        };
    }
    macro_rules! fails {
        ($a:expr, $want:expr, $f:ident $(, $arg:expr)*) => {{
            let before = ($a.node_len, $a.nodes.clone(), $a.roots.clone());
            assert_eq!(push!($a, $f $(, $arg)*), Err($want));
            assert_eq!(($a.node_len, &$a.nodes, &$a.roots), (before.0, &before.1, &before.2));
        }};
    }

    fn assert_prog(a: &Arena, root: u32, src: u32, tgt: u32, want: [&str; 3]) {
        assert_eq!(root as usize + 1, a.node_len);
        let (n, r) = (a.node(root), a.roots(root));
        assert_eq!((n.src_ty, n.tgt_ty), (src, tgt));
        assert_eq!([r.cmr, r.amr, r.ihr], want.map(hex32));
        assert_eq!(r.ihr, ihr_finalize(&r.imr, &a.tmr(src), &a.tmr(tgt)));
    }

    #[test]
    fn consensus_program_vectors_and_specs() {
        // shared_grandchild
        let mut a = Arena::new();
        let one = a.one;
        let id1 = a.iden(one);
        let cp2 = a.comp(id1, id1);
        let cp3 = a.comp(cp2, cp2);
        let main = a.comp(cp3, cp2);
        assert_prog(
            &a,
            main,
            one,
            one,
            [
                "8a54101335ca2cf7e933d74cdb15f99becc4e540799ba5e2d19c00c9d7219e71",
                "74e868bd640c250bc45522085158a9723fc7e277bb16a8d582c4012ebbb1f6f1",
                "39b8f72bd1539de87d26673890603d6548cfc8b68571d996bdf9b1d8b557bd35",
            ],
        );

        // assertl & assertr
        for (is_right, want) in [
            (
                false,
                [
                    "abdd773fc7a503908739b4a63198416fdd470948830cb5a6516b98fe0a3bfa85",
                    "1362ee53ae75218ed51dc4bd46cdbfa585f934ac6c6c3ff787e27dce91ccd80b",
                    "251c6778129e0f12da3f2388ab30184e815e9d9456b5931e54802a6715d9ca42",
                ],
            ),
            (
                true,
                [
                    "f6c678dfb180b94567a9d524e05fbc893f6905e0e3db931ff01dc2701e783d4c",
                    "212d4fa3dbe2b33db1e11bb6f4cc973be5de0896a3775387a06056483b8feb0f",
                    "7a583edcc733b6bba66998110be403ac61fab2d93fc09ba3c84ab2509b538043",
                ],
            ),
        ] {
            let mut a = Arena::new();
            let (one, h) = (a.one, hex32(DEADBEEF));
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
                    push!(a, node_push_assertr, &h, u12, two_two).unwrap(),
                    mk_node(OP_ASSERTR, 0, u12, two_two, one, 0),
                )
            } else {
                (
                    push!(a, node_push_assertl, u12, &h, two_two).unwrap(),
                    mk_node(OP_ASSERTL, u12, 0, two_two, one, 0),
                )
            };
            assert_eq!(a.node(asst), exp);
            let main = a.comp(inp, asst);
            assert_prog(&a, main, one, one, want);
        }

        // disconnect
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
        assert_prog(
            &a,
            main,
            one,
            one,
            [
                "afe8f5f8bd3f64bfa51d2f29ffa22523604d9654c0d9862dbf2dc67ba097cbb2",
                "15239708cb7b448cedc6a0b6401dce86ed74084056dd95831928860dd0c3ca67",
                "9cdacb48b16e108ccbd6bcbce459a64056df285c2dc6e02dca6d13c4b1530fb0",
            ],
        );
        let (rd, rp) = (a.roots(disc3), a.roots(pr2));
        assert_eq!(rd.cmr, cmr_disconnect(&rp.cmr));
        assert_eq!(rd.imr, imr_disconnect(&rp.imr, &rp.imr));

        // decode_shared_witnesses
        let mut a = Arena::new();
        let (one, w32) = (a.one, a.word(5));
        let (two, w64) = (a.sum(one, one), a.prod(w32, w32));
        let vh = hash_bytes(&[0xde, 0xad, 0xbe, 0xef]);
        let wit = push!(a, node_push_witness, one, w32, 0, 32, &vh).unwrap();
        let pr = a.pair(wit, wit, w64);
        let eq = push!(a, node_push_jet, w64, two, 1, &hex32(EQ32_CMR)).unwrap();
        let eqw = a.comp(pr, eq);
        let ver = push!(a, node_push_jet, two, one, 2, &hex32(VERIFY_CMR)).unwrap();
        let main = a.comp(eqw, ver);
        assert_eq!(a.node(wit), mk_node(OP_WITNESS, 0, 32, one, w32, 0));
        assert_eq!(a.node(eq), mk_node(OP_JET, 0, 0, w64, two, 1));
        assert_prog(
            &a,
            main,
            one,
            one,
            [
                "ee2d966aeccfba7f1f1e54bc130237a6ae575db9c1132193d513aeb14b18151a",
                "1f98ab7a78af799dc2efd3f4288a5934f288a73502b79db581eaf7342798a415",
                "ce44dd4dfa9589ee67ad70fd1122421baf0b37b2b18d244702c93a9cf032dd17",
            ],
        );

        // Jet & word specifications + case/assertl/assertr Merkle identities
        let mut a = Arena::new();
        let one = a.one;
        let two = a.sum(one, one);
        let (t21, t11) = (a.prod(two, one), a.prod(one, one));
        let (t12, t22) = (a.prod(one, two), a.prod(two, two));
        let fail = push!(a, node_push_fail, t11, one, &[0; 32], &[0; 32]).unwrap();
        let rf = a.roots(fail);
        assert_eq!(rf.cmr, cmr_fail(&[0; 32], &[0; 32]));
        assert_eq!(rf.imr, rf.cmr);
        assert_eq!(rf.amr, amr_fail(&[0; 32], &[0; 32]));
        let (id2, u2, id1) = (a.iden(two), a.unit(two), a.iden(one));
        let (pr, tk) = (a.pair(id2, u2, t21), a.take(id1, t11));
        let asst = push!(a, node_push_assertr, &rf.cmr, tk, t21).unwrap();
        let spec = a.comp(pr, asst);
        assert_eq!(a.node(tk), mk_node(OP_TAKE, id1, 0, t11, one, 0));
        assert_eq!(cmr_jet(44, &a.roots(spec).ihr), hex32(VERIFY_CMR));
        let u1 = a.unit(one);
        let bit0 = a.injl(u1, two);
        let wcmr = cmr_jet(1, &a.roots(bit0).ihr);
        assert_eq!(
            wcmr,
            hex32("a51cfd799d0bc368f48208032fc3881953f35aa7fd2b985cb237cbad143e30d2")
        );
        let w = push!(a, node_push_word, one, two, 0, 7, &wcmr).unwrap();
        let wr = NodeRoots {
            cmr: wcmr,
            imr: wcmr,
            ihr: ihr_finalize(&wcmr, &a.tmr(one), &a.tmr(two)),
            amr: wcmr,
        };
        assert_eq!(a.node(w), mk_node(OP_WORD, 7, 0, one, two, 0));
        assert_eq!(a.roots(w), wr);
        let jcmr = hex32(VERIFY_CMR);
        let j = push!(a, node_push_jet, two, one, 9, &jcmr).unwrap();
        let jr = NodeRoots {
            cmr: jcmr,
            imr: jcmr,
            ihr: ihr_finalize(&jcmr, &a.tmr(two), &a.tmr(one)),
            amr: jcmr,
        };
        assert_eq!(a.roots(j), jr);
        assert_ne!(jr.ihr, jcmr);
        let w32 = a.word(5);
        let w5 = push!(a, node_push_word, one, w32, 5, 64, &[7; 32]).unwrap();
        assert_eq!(a.node(w5), mk_node(OP_WORD, 64, 0, one, w32, 5));

        let (t1, t2, tm12, tm22) = (a.tmr(one), a.tmr(two), a.tmr(t12), a.tmr(t22));
        let s = a.drop(id2, t12);
        let u12 = a.unit(t12);
        let t = a.injr(u12, two);
        let (rs, rt) = (a.roots(s), a.roots(t));
        assert_eq!(a.node(s), mk_node(OP_DROP, id2, 0, t12, two, 0));
        assert_eq!(rs.cmr, cmr_drop(&cmr_iden()));
        assert_eq!(rs.amr, amr_drop(&t1, &t2, &t2, &amr_iden(&t2)));
        assert_eq!(rs.ihr, ihr_finalize(&rs.imr, &tm12, &t2));
        assert_eq!(rt.cmr, cmr_injr(&cmr_unit()));
        assert_eq!(rt.amr, amr_injr(&tm12, &t1, &t1, &amr_unit(&tm12)));
        let cs = a.case(s, t, t22);
        let al = push!(a, node_push_assertl, s, &rt.cmr, t22).unwrap();
        let ar = push!(a, node_push_assertr, &rs.cmr, t, t22).unwrap();
        assert_eq!(a.node(cs), mk_node(OP_CASE, s, t, t22, two, 0));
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
    fn layout_and_error_paths() {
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

        let (len, tys, tmrs, tl) = (a.node_len, &a.tys, &a.tmrs, a.ty_len);
        let (mut l, nodes, roots) = (len, &mut a.nodes, &mut a.roots);
        assert_eq!(
            node_push_iden(&tys[..2], tmrs, tl, nodes, roots, &mut l, one),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_iden(tys, &tmrs[..2], tl, nodes, roots, &mut l, one),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_comp(tys, tmrs, tl, &mut nodes[..1], roots, &mut l, id1, id1),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_pair(tys, tmrs, tl, nodes, &mut roots[..1], &mut l, id1, id1, two),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_case(&tys[..3], tmrs, tl, nodes, roots, &mut l, u12, u12, t22),
            Err(OutOfBounds)
        );
        assert_eq!(
            node_push_iden(tys, tmrs, tl, &mut nodes[..len], roots, &mut l, one),
            Err(CapacityExceeded)
        );
        assert_eq!(
            node_push_comp(tys, tmrs, tl, nodes, &mut roots[..len], &mut l, id1, id1),
            Err(CapacityExceeded)
        );
        assert_eq!(
            node_push_jet(
                tys,
                tmrs,
                tl,
                &mut nodes[..1],
                roots,
                &mut l,
                one,
                one,
                0,
                &h
            ),
            Err(CapacityExceeded)
        );
        assert_eq!(l, len);

        let mut b = Arena::new();
        b.nodes.truncate(32);
        b.roots.truncate(32);
        for i in 0..32u32 {
            assert_eq!(push!(b, node_push_iden, b.one), Ok(i));
        }
        fails!(b, CapacityExceeded, node_push_iden, b.one);
        assert_eq!(b.node_len, 32);
    }
}
