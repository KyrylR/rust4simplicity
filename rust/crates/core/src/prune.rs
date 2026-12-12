//! Checked pruning of one successful Core program. A decoded arena stores
//! padded witnesses, while the wire encoding stores only selected sum tags.
//! All buffers are caller-owned. Discard partial output on any error.

#![allow(
    clippy::question_mark,
    clippy::too_many_arguments,
    clippy::redundant_pattern_matching,
    reason = "explicit failures and separate scratch slices for extraction"
)]

use crate::admission::{VISIT_LEFT, VISIT_RIGHT, check_coverage};
use crate::bit_machine::{CallStep, ExecError, Frame, exec_into_tracked};
use crate::codec::{self, BitReader, BitWriter, Mode, WireNode};
use crate::infer::{self, Branch, InferError, Lengths, Var};
use crate::merkle;
use crate::node::{Node, NodeRoots};
use crate::types::{TY_PROD, TY_SUM, TY_UNIT, TyEntry};

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub enum PruneError {
    Workspace,
    Inference(InferError),
    Execution(ExecError),
    PruningFailed,
}
use PruneError::{PruningFailed, Workspace};

const NONE: u32 = u32::MAX;

// A compressed binary trie. The high bit denotes a leaf. Each inserted
// key supplies space for its own leaf and at most one new fork. Searches
// are bounded by 256 even for deliberately chosen hidden commitments.
const LEAF: u32 = 1 << 31;

#[derive(Clone, Copy)]
pub struct Key {
    digest: [u8; 32],
    value: u32,
    bit: u32,
    zero: u32,
    one: u32,
}

pub const EMPTY_KEY: Key = Key {
    digest: [0; 32],
    value: 0,
    bit: 0,
    zero: 0,
    one: 0,
};

fn difference(a: &[u8; 32], b: &[u8; 32]) -> u32 {
    let mut left = 32u32;
    let mut split = 256;
    while left > 0 {
        left -= 1;
        let i = 31u32.wrapping_sub(left) & 31;
        let d = a[i as usize] ^ b[i as usize];
        if d != 0 {
            split = i.wrapping_mul(8).wrapping_add(codec::log2(d as u32) ^ 7);
            break;
        }
    }
    split
}

fn zero(key: &[u8; 32], bit: u32) -> bool {
    key[((bit >> 3u32) & 31) as usize] & (0x80u8 >> (bit & 7)) == 0
}

fn descend(keys: &[Key], root: u32, key: &[u8; 32], stop: u32) -> (u32, u32) {
    let mut edge = root;
    let mut parent = NONE;
    let mut left = 256u32;
    while left > 0 {
        left -= 1;
        if edge >= LEAF {
            break;
        }
        if edge as usize >= keys.len() {
            break;
        }
        let fork = keys[edge as usize];
        if fork.bit >= stop {
            break;
        }
        parent = edge;
        edge = if zero(key, fork.bit) {
            fork.zero
        } else {
            fork.one
        };
    }
    (parent, edge)
}

fn intern(
    keys: &mut [Key],
    root: &mut u32,
    digest: [u8; 32],
    value: u32,
) -> Result<u32, PruneError> {
    let mut entry = EMPTY_KEY;
    entry.digest = digest;
    entry.value = value;
    if *root == NONE {
        *root = LEAF | value;
    } else {
        let (_, leaf) = descend(keys, *root, &digest, 256);
        let i = (leaf & !LEAF) as usize;
        if i >= keys.len() {
            return Err(Workspace);
        }
        let found = keys[i];
        let split = difference(&found.digest, &digest);
        if split == 256 {
            return Ok(found.value);
        }
        let (parent, child) = descend(keys, *root, &digest, split);
        entry.bit = split;
        if zero(&digest, split) {
            entry.zero = LEAF | value;
            entry.one = child;
        } else {
            entry.zero = child;
            entry.one = LEAF | value;
        }
        if parent == NONE {
            *root = value;
        } else if (parent as usize) < keys.len() {
            let mut p = keys[parent as usize];
            if p.zero == child {
                p.zero = value;
            } else {
                p.one = value;
            }
            keys[parent as usize] = p;
        }
    }
    if value as usize >= keys.len() {
        return Err(Workspace);
    }
    keys[value as usize] = entry;
    Ok(value)
}

fn index(map: &[u32], i: u32) -> u32 {
    if (i as usize) < map.len() {
        map[i as usize]
    } else {
        NONE
    }
}

// Redirect both representations to the first postorder representative.
// Assertions retain their hidden wire edge, which has no live index.
fn share_row(
    wire: &mut [WireNode],
    map: &[u32],
    nodes: &mut [Node],
    roots: &[NodeRoots],
    first: &[u32],
    keys: &mut [Key],
    root: &mut u32,
    i: u32,
) -> Result<u32, PruneError> {
    if i as usize >= wire.len() {
        return Err(Workspace);
    }
    let mut n = wire[i as usize];
    if n.tag == codec::HIDDEN {
        return Ok(i);
    }
    let id = index(map, i) as usize;
    if id >= roots.len() {
        return Err(Workspace);
    }
    if id >= nodes.len() {
        return Err(Workspace);
    }
    let mut live = nodes[id];
    if n.tag < codec::IDEN {
        n.left = index(first, n.left);
        let l = index(map, n.left);
        if l != NONE {
            live.left = l;
        }
    }
    if n.tag <= codec::DISCONNECT {
        n.right = index(first, n.right);
        let r = index(map, n.right);
        if r != NONE {
            live.right = r;
        }
    }
    nodes[id] = live;
    wire[i as usize] = n;
    let rep = match intern(keys, root, roots[id].ihr, i) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let j = index(map, rep) as usize;
    if j >= roots.len() {
        return Err(Workspace);
    }
    if difference(&roots[id].cmr, &roots[j].cmr) != 256 {
        return Err(PruningFailed);
    }
    Ok(rep)
}

fn share(
    wire: &mut [WireNode],
    count: u32,
    map: &[u32],
    nodes: &mut [Node],
    roots: &[NodeRoots],
    first: &mut [u32],
    keys: &mut [Key],
) -> Result<u32, PruneError> {
    let mut root = NONE;
    let mut left = count;
    let mut result = Err(PruningFailed);
    while left > 0 {
        let i = count.wrapping_sub(left);
        left -= 1;
        if i as usize >= first.len() {
            result = Err(Workspace);
            break;
        }
        result = share_row(wire, map, nodes, roots, first, keys, &mut root, i);
        match result {
            Ok(rep) => first[i as usize] = rep,
            Err(_) => break,
        }
    }
    result
}

/// Pending wire record. Child indices become output indices in DFS order.
#[derive(Clone, Copy)]
pub struct Pending {
    old: u32,
    edge: u32,
    record: WireNode,
}
pub const EMPTY_PENDING: Pending = Pending {
    old: 0,
    edge: 0,
    record: codec::EMPTY_WIRE,
};

fn digest(
    n: WireNode,
    i: u32,
    hidden: &[[u8; 32]],
    map: &[u32],
    roots: &[NodeRoots],
) -> Result<[u8; 32], PruneError> {
    if n.tag == codec::HIDDEN {
        if n.left as usize >= hidden.len() {
            return Err(Workspace);
        }
        Ok(hidden[n.left as usize])
    } else {
        let j = index(map, i) as usize;
        if j >= roots.len() {
            return Err(Workspace);
        }
        Ok(roots[j].cmr)
    }
}

fn hide(
    wire: &[WireNode],
    map: &[u32],
    mask: &[u8],
    i: u32,
    edge: u32,
) -> Result<bool, PruneError> {
    if i as usize >= wire.len() {
        return Err(Workspace);
    }
    let n = wire[i as usize];
    if n.tag != codec::CASE {
        return Ok(false);
    }
    if n.left as usize >= wire.len() {
        return Err(PruningFailed);
    }
    if n.right as usize >= wire.len() {
        return Err(PruningFailed);
    }
    let l = wire[n.left as usize].tag == codec::HIDDEN;
    let r = wire[n.right as usize].tag == codec::HIDDEN;
    if l || r {
        return Ok(if edge == 0 { l } else { r });
    }
    let live = index(map, i) as usize;
    if live >= mask.len() {
        return Err(Workspace);
    }
    let flags = mask[live] & (VISIT_LEFT | VISIT_RIGHT);
    if flags == 0 {
        return Err(PruningFailed);
    }
    let side = if edge == 0 { VISIT_LEFT } else { VISIT_RIGHT };
    Ok(flags & side == 0)
}

// Recompute from emitted edges. Leaves have unchanged payloads.
fn commitment(n: WireNode, original: [u8; 32], cmrs: &[[u8; 32]]) -> Result<[u8; 32], PruneError> {
    if n.tag >= codec::IDEN {
        return Ok(original);
    }
    if n.left as usize >= cmrs.len() {
        return Err(PruningFailed);
    }
    let l = &cmrs[n.left as usize];
    let h = match n.tag {
        codec::INJL => merkle::cmr_injl(l),
        codec::INJR => merkle::cmr_injr(l),
        codec::TAKE => merkle::cmr_take(l),
        codec::DROP => merkle::cmr_drop(l),
        codec::DISCONNECT => merkle::cmr_disconnect(l),
        _ => {
            if n.right as usize >= cmrs.len() {
                return Err(PruningFailed);
            }
            let r = &cmrs[n.right as usize];
            match n.tag {
                codec::COMP => merkle::cmr_comp(l, r),
                codec::CASE => merkle::cmr_case(l, r),
                codec::PAIR => merkle::cmr_pair(l, r),
                _ => return Err(PruningFailed),
            }
        }
    };
    Ok(h)
}

fn emit(
    out: &mut [WireNode],
    cmrs: &mut [[u8; 32]],
    count: &mut u32,
    n: WireNode,
    cmr: [u8; 32],
) -> Result<u32, PruneError> {
    let i = *count;
    if i >= codec::DAG_LEN_MAX {
        return Err(PruningFailed);
    }
    if i as usize >= out.len() {
        return Err(Workspace);
    }
    if i as usize >= cmrs.len() {
        return Err(Workspace);
    }
    out[i as usize] = n;
    cmrs[i as usize] = cmr;
    *count = i.wrapping_add(1);
    Ok(i)
}

fn emit_hidden(
    keys: &mut [Key],
    root: &mut u32,
    out: &mut [WireNode],
    cmrs: &mut [[u8; 32]],
    count: &mut u32,
    cmr: [u8; 32],
) -> Result<u32, PruneError> {
    let id = match intern(keys, root, cmr, *count) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if id != *count {
        return Ok(id);
    }
    emit(
        out,
        cmrs,
        count,
        WireNode {
            tag: codec::HIDDEN,
            left: id,
            right: 0,
        },
        cmr,
    )
}

fn walk(
    wire: &[WireNode],
    hidden: &[[u8; 32]],
    map: &[u32],
    roots: &[NodeRoots],
    mask: &[u8],
    stack: &mut [Pending],
    sp: &mut u32,
    old_to_new: &mut [u32],
    keys: &mut [Key],
    root: &mut u32,
    out: &mut [WireNode],
    cmrs: &mut [[u8; 32]],
    count: &mut u32,
) -> Result<(), PruneError> {
    let top = sp.wrapping_sub(1) as usize;
    if top >= stack.len() {
        return Err(Workspace);
    }
    let mut p = stack[top];
    let mut n = p.record;
    let first = p.edge == 0 && n.tag < codec::IDEN;
    let second = p.edge == 1 && n.tag <= codec::DISCONNECT;
    if first || second {
        let c = if first { n.left } else { n.right };
        if c >= p.old {
            return Err(PruningFailed);
        }
        if c as usize >= wire.len() {
            return Err(Workspace);
        }
        let child = wire[c as usize];
        let drop = match hide(wire, map, mask, p.old, p.edge) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut id = index(old_to_new, c);
        if drop {
            let cmr = match digest(child, c, hidden, map, roots) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            id = match emit_hidden(keys, root, out, cmrs, count, cmr) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if child.tag == codec::HIDDEN {
                if c as usize >= old_to_new.len() {
                    return Err(Workspace);
                }
                old_to_new[c as usize] = id;
            }
        } else if id == NONE {
            if *sp as usize >= stack.len() {
                return Err(Workspace);
            }
            stack[*sp as usize] = Pending {
                old: c,
                edge: 0,
                record: child,
            };
            *sp = sp.wrapping_add(1);
            return Ok(());
        }
        if first {
            n.left = id;
        } else {
            n.right = id;
        }
        p.edge = p.edge.wrapping_add(1);
        p.record = n;
        stack[top] = p;
    } else {
        if n.tag == codec::WITNESS {
            n.left = index(map, p.old);
        }
        let old = match digest(n, p.old, hidden, map, roots) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let h = match commitment(n, old, cmrs) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if difference(&old, &h) != 256 {
            return Err(PruningFailed);
        }
        if p.old as usize >= old_to_new.len() {
            return Err(Workspace);
        }
        match emit(out, cmrs, count, n, h) {
            Ok(id) => old_to_new[p.old as usize] = id,
            Err(e) => return Err(e),
        }
        *sp = sp.wrapping_sub(1);
    }
    Ok(())
}

/// Traverse the retained edges of a decoded, shared DAG after execution.
/// Use the wire-to-live map from inference. Output hidden records index
/// `cmrs` directly. A retained witness's unused left field records its old
/// live index for projection. Unreachable wire indices map to u32::MAX.
/// Allow one stack and mapping row per input record, and one key, CMR and
/// output slot per emitted record (at most twice the input count).
pub fn prune_wire_dag_into(
    wire: &[WireNode],
    root_idx: u32,
    hidden: &[[u8; 32]],
    map: &[u32],
    roots: &[NodeRoots],
    visit_mask: &[u8],
    stack: &mut [Pending],
    old_to_new: &mut [u32],
    keys: &mut [Key],
    out: &mut [WireNode],
    cmrs: &mut [[u8; 32]],
) -> Result<u32, PruneError> {
    if root_idx >= codec::DAG_LEN_MAX {
        return Err(PruningFailed);
    }
    if root_idx as usize >= wire.len() {
        return Err(Workspace);
    }
    if stack.is_empty() {
        return Err(Workspace);
    }
    let n = wire[root_idx as usize];
    if n.tag == codec::HIDDEN {
        return Err(PruningFailed);
    }
    stack[0] = Pending {
        old: root_idx,
        edge: 0,
        record: n,
    };
    let len = root_idx.wrapping_add(1);
    if len as usize > old_to_new.len() {
        return Err(Workspace);
    }
    let mut left = len;
    while left > 0 {
        left -= 1;
        if (left as usize) < old_to_new.len() {
            old_to_new[left as usize] = NONE;
        }
    }
    let mut sp = 1;
    let mut root = NONE;
    let mut count = 0;
    // One push and pop per node and at most two completed edges.
    let mut fuel = len.wrapping_mul(4);
    let mut status = Ok(());
    while fuel > 0 {
        fuel -= 1;
        status = walk(
            wire, hidden, map, roots, visit_mask, stack, &mut sp, old_to_new, keys, &mut root, out,
            cmrs, &mut count,
        );
        if let Err(_) = status {
            break;
        }
        if sp == 0 {
            break;
        }
    }
    if let Err(e) = status {
        return Err(e);
    }
    if sp == 0 {
        Ok(count)
    } else {
        Err(PruningFailed)
    }
}

// A zero-width product can still have an incompatible shape. Check it
// without expanding a shared type into a tree. Each old type owns two
// free stack words for the last target checked and the pending parent.
// When many different targets reuse one source, the optional bitmap
// remembers every visited pair. A full traversal then expands each pair
// at most once. Descending indices prevent a pending pair being revisited.
fn empty_shape(
    old: &[TyEntry],
    start: u32,
    new: &[TyEntry],
    target: u32,
    stack: &mut [u32],
    base: u32,
) -> Result<(), PruneError> {
    if start >= LEAF {
        return Err(PruningFailed);
    }
    if target >= LEAF {
        return Err(PruningFailed);
    }
    let count = start.wrapping_add(1);
    let columns = (target as u64).wrapping_add(1);
    let pairs = (count as u64).wrapping_mul(columns);
    let end = (base as u64).wrapping_add(2u64.wrapping_mul(count as u64));
    if end > stack.len() as u64 {
        return Err(Workspace);
    }
    let limit = end.wrapping_add(pairs.wrapping_add(31) >> 5u32);
    let dense = limit <= stack.len() as u64;
    let mut left = if dense { limit } else { end };
    while left > base as u64 {
        left -= 1;
        if (left as usize) < stack.len() {
            stack[left as usize] = NONE;
        }
    }
    let mut a = start;
    let mut b = target;
    let mut parent = NONE;
    let mut status = Err(PruningFailed);
    let mut steps = pairs.wrapping_mul(2).wrapping_add(2);
    while steps > 0 {
        steps -= 1;
        if steps == 0 {
            status = Err(Workspace);
            break;
        }
        if a as usize >= old.len() {
            break;
        }
        if b as usize >= new.len() {
            break;
        }
        let src = old[a as usize];
        let dst = new[b as usize];
        let i = base.wrapping_add(a.wrapping_mul(2));
        let j = i.wrapping_add(1);
        let mut expand = dst.tag != TY_UNIT && index(stack, i) != b;
        if expand && dense {
            let pair = (a as u64).wrapping_mul(columns).wrapping_add(b as u64);
            let slot = end.wrapping_add(pair >> 5u32) as usize;
            if slot >= stack.len() {
                status = Err(Workspace);
                break;
            }
            let bit = 1u32 << ((pair as u32) & 31);
            expand = stack[slot] & bit != 0;
            stack[slot] &= !bit;
        }
        if expand {
            if src.tag != TY_PROD {
                break;
            }
            if dst.tag != TY_PROD {
                break;
            }
            if src.left >= a {
                break;
            }
            if src.right >= a {
                break;
            }
            if dst.left >= b {
                break;
            }
            if dst.right >= b {
                break;
            }
            if i as usize >= stack.len() {
                status = Err(Workspace);
                break;
            }
            if j as usize >= stack.len() {
                status = Err(Workspace);
                break;
            }
            stack[i as usize] = b;
            stack[j as usize] = parent;
            parent = a;
            a = src.left;
            b = dst.left;
        } else {
            if parent == NONE {
                status = Ok(());
                break;
            }
            let k = base.wrapping_add(parent.wrapping_mul(2));
            let previous = index(stack, k);
            if parent as usize >= old.len() {
                break;
            }
            if previous as usize >= new.len() {
                break;
            }
            a = old[parent as usize].right;
            b = new[previous as usize].right;
            parent = index(stack, k.wrapping_add(1));
        }
    }
    status
}

// Project directly from a compact stream, or from the decoder's padded
// payloads (random access is needed after reordering shared witnesses).
fn project(
    old: &[TyEntry],
    old_ty: u32,
    new: &[TyEntry],
    new_ty: u32,
    padded: bool,
    reader: &mut BitReader,
    data: &[u8],
    writer: &mut BitWriter,
    out: &mut [u8],
    stack: &mut [u32],
) -> Result<(), PruneError> {
    if old_ty as usize >= old.len() {
        return Err(PruningFailed);
    }
    let width = old[old_ty as usize].bit_width;
    if width > codec::MAX_WITNESS_CELLS {
        return Err(PruningFailed);
    }
    // At most width tags and width-1 productive forks. Count both
    // children of a product, including the zero-width subtrees we skip.
    let mut steps = (4u64.wrapping_mul(width as u64).wrapping_add(3))
        .wrapping_mul((old_ty as u64).wrapping_add(1));
    let mut sp = 0u32;
    let mut a = old_ty;
    let mut b = new_ty;
    let mut status = Err(PruningFailed);
    while steps > 0 {
        steps -= 1;
        if a as usize >= old.len() {
            break;
        }
        if b as usize >= new.len() {
            break;
        }
        let src = old[a as usize];
        let dst = new[b as usize];
        let erase = dst.tag == TY_UNIT;
        if !erase && src.tag != dst.tag {
            break;
        }
        if src.bit_width == 0 {
            if dst.bit_width != 0 {
                break;
            }
            if !erase && let Err(e) = empty_shape(old, a, new, b, stack, sp) {
                status = Err(e);
                break;
            }
            if sp == 0 {
                status = Ok(());
                break;
            }
            sp = sp.wrapping_sub(2);
            let next = sp.wrapping_add(1);
            if sp as usize >= stack.len() {
                break;
            }
            if next as usize >= stack.len() {
                break;
            }
            a = stack[sp as usize];
            b = stack[next as usize];
        } else if src.tag == TY_PROD {
            if src.left >= a {
                break;
            }
            if src.right >= a {
                break;
            }
            let next = sp.wrapping_add(1);
            if sp as usize >= stack.len() {
                status = Err(Workspace);
                break;
            }
            if next as usize >= stack.len() {
                status = Err(Workspace);
                break;
            }
            stack[sp as usize] = src.right;
            stack[next as usize] = if erase { b } else { dst.right };
            sp = sp.wrapping_add(2);
            a = src.left;
            if !erase {
                b = dst.left;
            }
        } else if src.tag == TY_SUM {
            let tag = match reader.read(data, 1) {
                Ok(t) => t,
                Err(_) => break,
            };
            let child = if tag == 0 { src.left } else { src.right };
            if child >= a {
                break;
            }
            if child as usize >= old.len() {
                break;
            }
            if padded {
                let child_width = old[child as usize].bit_width;
                if child_width >= src.bit_width {
                    break;
                }
                let pad = src.bit_width.wrapping_sub(child_width).wrapping_sub(1);
                reader.pos = reader.pos.wrapping_add(pad as u64);
            }
            a = child;
            if !erase {
                if let Err(_) = writer.write(out, tag, 1) {
                    status = Err(Workspace);
                    break;
                }
                b = if tag == 0 { dst.left } else { dst.right };
            }
        } else {
            break;
        }
    }
    status
}

/// Consume one compact value, including erased subtrees. Keep only the
/// selected sum arm and project products left to right. Use two scratch
/// words per entry of the old, finalized type arena. For highly shared
/// zero-width products, allow an additional bit per old/new type pair
/// to avoid `Workspace` when a source has many different projections.
pub fn project_witness_value_into(
    old: &[TyEntry],
    old_ty: u32,
    new: &[TyEntry],
    new_ty: u32,
    reader: &mut BitReader,
    compact: &[u8],
    writer: &mut BitWriter,
    out: &mut [u8],
    stack: &mut [u32],
) -> Result<(), PruneError> {
    project(
        old, old_ty, new, new_ty, false, reader, compact, writer, out, stack,
    )
}

fn witnesses(
    wire: &[WireNode],
    count: u32,
    vars: &[Var],
    old: &[TyEntry],
    nodes: &[Node],
    padded: &[u8],
    new: &[TyEntry],
    work: &mut [u32],
    out: &mut [u8],
) -> Result<u64, PruneError> {
    let mut w = BitWriter::new(0);
    let mut left = count;
    let mut status = Ok(());
    while left > 0 {
        let i = count.wrapping_sub(left);
        left -= 1;
        if i as usize >= wire.len() {
            status = Err(Workspace);
            break;
        }
        let n = wire[i as usize];
        if n.tag == codec::WITNESS {
            if n.left as usize >= nodes.len() {
                status = Err(PruningFailed);
                break;
            }
            let src = nodes[n.left as usize];
            let target = match infer::arrow(vars, i) {
                Ok((_, t)) => t,
                Err(_) => {
                    status = Err(PruningFailed);
                    break;
                }
            };
            let mut r = BitReader::new(src.left as u64);
            status = project(
                old, src.tgt_ty, new, target, true, &mut r, padded, &mut w, out, work,
            );
            if let Err(_) = status {
                break;
            }
        }
    }
    if let Err(e) = status {
        return Err(e);
    }
    match w.finish(out) {
        Ok(n) => Ok(n),
        Err(_) => Err(Workspace),
    }
}

fn fill(mask: &mut [u8], value: u8) {
    let mut left = mask.len();
    while left > 0 {
        left -= 1;
        if left < mask.len() {
            mask[left] = value;
        }
    }
}

fn run(
    len: Lengths,
    root: u32,
    tys: &[TyEntry],
    nodes: &[Node],
    roots: &[NodeRoots],
    padded: &[u8],
    program: &[u8],
    cells: &mut [u8],
    reads: &mut [Frame],
    writes: &mut [Frame],
    calls: &mut [CallStep],
    fuel: u32,
    mask: &mut [u8],
) -> Result<(), PruneError> {
    fill(mask, 0);
    match exec_into_tracked(
        tys, len.types, nodes, roots, len.nodes, root, padded, program, cells, reads, writes,
        calls, fuel, mask,
    ) {
        Ok(_) => Ok(()),
        Err(e) => Err(PruneError::Execution(e)),
    }
}

fn bytes(bits: u64) -> usize {
    ((bits >> 3u32).wrapping_add((bits & 7 != 0) as u64)) as usize
}

/// Lengths in bits, excluding zero padding in the last byte.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct Pruned {
    pub program_bits: u64,
    pub witness_bits: u64,
    pub decoded: Lengths,
    pub roots: NodeRoots,
}

// Rebuild under the fresh arrows. Post-projection identities may now
// coincide. Emit one representative per IHR, with no further hiding.
fn rebuild(
    wire: &mut [WireNode],
    count: u32,
    hidden: &[[u8; 32]],
    program: &[u8],
    compact: &[u8],
    network: &[[u8; 32]],
    vars: &mut [Var],
    work: &mut [u32],
    tree: &mut [Branch],
    map: &mut [u32],
    tys: &mut [TyEntry],
    tmrs: &mut [[u8; 32]],
    nodes: &mut [Node],
    roots: &mut [NodeRoots],
    padded: &mut [u8],
    keys: &mut [Key],
    stack: &mut [Pending],
    mask: &mut [u8],
    out: &mut [WireNode],
    cmrs: &mut [[u8; 32]],
) -> Result<(u32, NodeRoots), PruneError> {
    let len = match infer::assemble(
        wire,
        count,
        hidden,
        program,
        compact,
        Mode::Redeem,
        network,
        vars,
        work,
        tree,
        map,
        tys,
        tmrs,
        nodes,
        roots,
        padded,
    ) {
        Ok(v) => v,
        Err(e) => return Err(PruneError::Inference(e)),
    };
    let last = len.nodes.wrapping_sub(1);
    if last >= roots.len() {
        return Err(PruningFailed);
    }
    let expected = roots[last];
    let root = match share(wire, count, map, nodes, roots, work, keys) {
        Ok(i) => i,
        Err(e) => return Err(e),
    };
    fill(mask, VISIT_LEFT | VISIT_RIGHT);
    match prune_wire_dag_into(
        wire, root, hidden, map, roots, mask, stack, work, keys, out, cmrs,
    ) {
        Ok(n) => Ok((n, expected)),
        Err(e) => Err(e),
    }
}

/// Prune one closed program and publish only a checked encoding. Pass
/// the same selector and commitment table as [infer::decode_and_build_arena].
/// The two wire and digest buffers alternate roles. Allow up to twice the
/// input record count for each, the traversal stack, keys and map. Size
/// both type arenas and inference scratch per [infer::infer_types]. The
/// work slice also serves [project_witness_value_into] for each witness.
/// VM buffers and step limit must suffice independently for both runs.
/// On success the original wire buffer, live arena and mask describe
/// the replay. Admission with a spend's budget remains a separate check.
pub fn prune_core_program_into(
    program: &[u8],
    compact: &[u8],
    leading_zero: bool,
    network: &[[u8; 32]],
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
    padded: &mut [u8],
    cells: &mut [u8],
    reads: &mut [Frame],
    writes: &mut [Frame],
    calls: &mut [CallStep],
    fuel: u32,
    mask: &mut [u8],
    keys: &mut [Key],
    stack: &mut [Pending],
    retained: &mut [WireNode],
    cmrs: &mut [[u8; 32]],
    fresh: &mut [TyEntry],
    program_out: &mut [u8],
    witness_out: &mut [u8],
) -> Result<Pruned, PruneError> {
    let count = match infer::decode_for_assembly(
        program,
        Mode::Redeem,
        leading_zero,
        network,
        wire,
        hidden,
        map,
    ) {
        Ok((n, _)) => n,
        Err(e) => return Err(PruneError::Inference(InferError::Program(e))),
    };
    let len = match infer::assemble(
        wire,
        count,
        hidden,
        program,
        compact,
        Mode::Redeem,
        network,
        vars,
        work,
        tree,
        map,
        tys,
        tmrs,
        nodes,
        roots,
        padded,
    ) {
        Ok(v) => v,
        Err(e) => return Err(PruneError::Inference(e)),
    };
    let last = len.nodes.wrapping_sub(1);
    if last >= roots.len() {
        return Err(PruningFailed);
    }
    let original = roots[last].cmr;
    let root = match share(wire, len.wire, map, nodes, roots, work, keys) {
        Ok(i) => i,
        Err(e) => return Err(e),
    };
    if let Err(e) = run(
        len,
        index(map, root),
        tys,
        nodes,
        roots,
        padded,
        program,
        cells,
        reads,
        writes,
        calls,
        fuel,
        mask,
    ) {
        return Err(e);
    }
    let count = match prune_wire_dag_into(
        wire, root, hidden, map, roots, mask, stack, work, keys, retained, cmrs,
    ) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if let Err(e) = infer::infer_types(retained, count, vars, work, tree, fresh, tmrs) {
        return Err(PruneError::Inference(e));
    }
    let size = match witnesses(
        retained,
        count,
        vars,
        tys,
        nodes,
        padded,
        fresh,
        work,
        witness_out,
    ) {
        Ok(n) => bytes(n),
        Err(e) => return Err(e),
    };
    if size > witness_out.len() {
        return Err(Workspace);
    }
    let (n, expected) = match rebuild(
        retained,
        count,
        cmrs,
        program,
        &witness_out[..size],
        network,
        vars,
        work,
        tree,
        map,
        fresh,
        tmrs,
        nodes,
        roots,
        padded,
        keys,
        stack,
        mask,
        wire,
        hidden,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if difference(&expected.cmr, &original) != 256 {
        return Err(PruningFailed);
    }
    if let Err(e) = infer::infer_types(wire, n, vars, work, tree, tys, tmrs) {
        return Err(PruneError::Inference(e));
    }
    let witness_bits = match witnesses(wire, n, vars, fresh, nodes, padded, tys, work, witness_out)
    {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if n as usize > wire.len() {
        return Err(Workspace);
    }
    let program_bits = match codec::encode_wire_dag(
        &wire[..n as usize],
        hidden,
        program,
        Mode::Redeem,
        leading_zero,
        work,
        program_out,
    ) {
        Ok(v) => v,
        Err(_) => return Err(Workspace),
    };
    let p = bytes(program_bits);
    let w = bytes(witness_bits);
    if p > program_out.len() {
        return Err(Workspace);
    }
    if w > witness_out.len() {
        return Err(Workspace);
    }
    let encoded = &program_out[..p];
    // Strict replay checks all wire identities after fresh inference.
    let decoded = match infer::decode_and_build_arena(
        encoded,
        &witness_out[..w],
        Mode::Redeem,
        leading_zero,
        network,
        wire,
        hidden,
        vars,
        work,
        tree,
        map,
        tys,
        tmrs,
        nodes,
        roots,
        padded,
    ) {
        Ok(v) => v,
        Err(_) => return Err(PruningFailed),
    };
    let i = decoded.nodes.wrapping_sub(1);
    if i >= roots.len() {
        return Err(PruningFailed);
    }
    let actual = roots[i];
    if difference(&actual.cmr, &original) != 256 {
        return Err(PruningFailed);
    }
    if difference(&actual.ihr, &expected.ihr) != 256 {
        return Err(PruningFailed);
    }
    if let Err(_) = run(
        decoded, i as u32, tys, nodes, roots, padded, encoded, cells, reads, writes, calls, fuel,
        mask,
    ) {
        return Err(PruningFailed);
    }
    if let Err(_) = check_coverage(nodes, decoded.nodes, mask) {
        return Err(PruningFailed);
    }
    Ok(Pruned {
        program_bits,
        witness_bits,
        decoded,
        roots: actual,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::admission::{
        HIDDEN_BOUNDS, VISIT_EXEC, check_consensus_admission, consensus_bounds_into,
    };
    use crate::codec::*;
    use crate::infer::{EMPTY_BRANCH, EMPTY_VAR, PREDEFINED};
    use crate::jets::catalog::{CORE_JET_COSTS, JET_IS_ZERO_8, JET_VERIFY};
    use crate::node::{OP_ASSERTL, OP_ASSERTR, OP_CASE, OP_DISCONNECT, OP_WITNESS};
    use crate::test_arena::Arena;
    use crate::types::ty_unit_entry;

    fn n(tag: u32, left: u32, right: u32) -> WireNode {
        WireNode { tag, left, right }
    }

    fn encode(wire: &[WireNode], hidden_hash: [u8; 32]) -> Vec<u8> {
        let mut p = vec![0; 1024];
        let size = encode_wire_dag(
            wire,
            &[hidden_hash],
            &[],
            Mode::Redeem,
            false,
            &mut vec![0; wire.len()],
            &mut p,
        )
        .unwrap();
        p.truncate(bytes(size));
        p
    }

    struct Output {
        program: Vec<u8>,
        witness: Vec<u8>,
        nodes: Vec<Node>,
        mask: Vec<u8>,
        result: Pruned,
    }

    fn prune(p: &[u8], w: &[u8]) -> Result<Output, PruneError> {
        let mut a = Arena::new();
        let count = 2 * decode_natural(&mut BitReader::new(0), p).unwrap() as usize;
        let v = 6 * count + PREDEFINED as usize;
        let mut program = vec![0xff; 2048];
        let mut witness = vec![0xff; 128];
        let mut mask = vec![0xff; count];
        let frame = Frame {
            start: 0,
            cursor: 0,
            end: 0,
            _pad: 0,
        };
        let result = match prune_core_program_into(
            p,
            w,
            false,
            &[],
            &mut vec![EMPTY_WIRE; count],
            &mut vec![[0; 32]; count],
            &mut vec![EMPTY_VAR; v],
            &mut vec![0; 2 * v + 2],
            &mut vec![EMPTY_BRANCH; v],
            &mut vec![0; count],
            &mut a.tys,
            &mut a.tmrs,
            &mut a.nodes,
            &mut a.roots,
            &mut [0xff; 128],
            &mut [0xff; 1024],
            &mut [frame; 64],
            &mut [frame; 64],
            &mut [CallStep { tag: 0, arg: 0 }; 128],
            1000,
            &mut mask,
            &mut vec![EMPTY_KEY; count],
            &mut vec![EMPTY_PENDING; count],
            &mut vec![EMPTY_WIRE; count],
            &mut vec![[0; 32]; count],
            &mut vec![ty_unit_entry(); v + 1],
            &mut program,
            &mut witness,
        ) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        let len = result.decoded.nodes;
        a.nodes.truncate(len);
        mask.truncate(len);
        program.truncate(bytes(result.program_bits));
        witness.truncate(bytes(result.witness_bits));
        let b = consensus_bounds_into(
            &a.tys,
            &a.nodes,
            &CORE_JET_COSTS,
            64,
            &mut vec![HIDDEN_BOUNDS; len],
        )
        .unwrap();
        check_consensus_admission(b, 0, 4_000_050).unwrap();
        check_coverage(&a.nodes, len, &mask).unwrap();
        for i in 0..len {
            assert!(a.roots[..i].iter().all(|r| r.ihr != a.roots[i].ihr));
        }
        Ok(Output {
            program,
            witness,
            nodes: a.nodes,
            mask,
            result,
        })
    }

    #[test]
    fn shared_case_accumulates_both_directions() {
        // Two calls, one per direction. The second encoding writes out
        // the case twice. Equal IHRs must share the same visit mask.
        for duplicate in [false, true] {
            let mut wire = vec![
                EMPTY_WIRE,
                n(INJL, 0, 0),
                n(PAIR, 1, 0),
                EMPTY_WIRE,
                n(CASE, 3, 3),
                n(COMP, 2, 4),
                n(INJR, 0, 0),
                n(PAIR, 6, 0),
            ];
            let c = if duplicate {
                wire.push(n(CASE, 3, 3));
                8
            } else {
                4
            };
            let i = wire.len() as u32;
            wire.extend([n(COMP, 7, c), n(PAIR, 5, i), n(COMP, i + 1, 3)]);
            let out = prune(&encode(&wire, [0; 32]), &[]).unwrap();
            let flags = out
                .nodes
                .iter()
                .zip(&out.mask)
                .filter_map(|(node, f)| (node.op == OP_CASE).then_some(*f))
                .collect::<Vec<_>>();
            assert_eq!(flags, [VISIT_EXEC | VISIT_LEFT | VISIT_RIGHT]);
            assert_eq!(prune(&out.program, &[]).unwrap().program, out.program);
        }
    }

    #[test]
    fn unused_constraint_erases_witness() {
        // Both arms share drop iden. Only the right one requires a bit.
        let wire = [
            n(WITNESS, 0, 0),
            n(WITNESS, 0, 0),
            n(PAIR, 0, 1),
            n(IDEN, 0, 0),
            n(DROP, 3, 0),
            EMPTY_WIRE,
            n(COMP, 4, 5),
            n(JET, JET_VERIFY, 0),
            n(COMP, 4, 7),
            n(CASE, 6, 8),
            n(COMP, 2, 9),
        ];
        let p = encode(&wire, [0; 32]);
        let left = prune(&p, &[0x40]).unwrap();
        assert_eq!(left.result.witness_bits, 1);
        assert_eq!(left.witness, [0]);
        assert!(
            left.nodes
                .iter()
                .any(|n| n.op == OP_WITNESS && n.right == 0)
        );
        assert!(left.nodes.iter().any(|n| n.op == OP_ASSERTL));
        let right = prune(&p, &[0xc0]).unwrap();
        assert_eq!(right.result.roots.cmr, left.result.roots.cmr);
        assert!(right.nodes.iter().any(|n| n.op == OP_ASSERTR));
        // Both original witnesses now represent the same true bit.
        assert_eq!(right.result.witness_bits, 1);
        assert_eq!(right.witness, [0x80]);
        assert!(matches!(
            prune(&p, &[0x80]),
            Err(PruneError::Execution(ExecError::JetFailed))
        ));
    }

    #[test]
    fn projection_skips_old_sum_padding_before_the_next_product_field() {
        // (1 + 2^8) × 2. The left arm verifies the final bit, the right
        // arm needs only the byte. The old left value has eight pad bits.
        let wire = [
            n(WITNESS, 0, 0),
            n(JET, JET_VERIFY, 0),
            n(DROP, 1, 0),
            n(JET, JET_IS_ZERO_8, 0),
            n(TAKE, 3, 0),
            n(COMP, 4, 1),
            n(CASE, 2, 5),
            n(COMP, 0, 6),
        ];
        let p = encode(&wire, [0; 32]);
        let left = prune(&p, &[0x40]).unwrap();
        assert_eq!(left.result.witness_bits, 2);
        assert_eq!(left.witness, [0x40]);
        let right = prune(&p, &[0x80, 0x40]).unwrap();
        assert_eq!(right.result.witness_bits, 9);
        assert_eq!(right.witness, [0x80, 0]);
        assert_eq!(left.result.roots.cmr, right.result.roots.cmr);
    }

    #[test]
    fn equal_parent_identities_with_differently_typed_children() {
        // Each comp (injl unit) unit has the same IHR. Only the first
        // injection is constrained to 1 + 2 by a dead take verify.
        let wire = [
            EMPTY_WIRE,
            n(INJL, 0, 0),
            EMPTY_WIRE,
            n(COMP, 1, 2),
            n(INJL, 0, 0),
            EMPTY_WIRE,
            n(COMP, 4, 5),
            n(PAIR, 3, 6),
            n(PAIR, 1, 0),
            EMPTY_WIRE,
            n(JET, JET_VERIFY, 0),
            n(TAKE, 10, 0),
            n(CASE, 9, 11),
            n(COMP, 8, 12),
            n(PAIR, 7, 13),
            EMPTY_WIRE,
            n(COMP, 14, 15),
        ];
        let out = prune(&encode(&wire, [0; 32]), &[]).unwrap();
        assert_eq!(
            out.nodes
                .iter()
                .filter(|n| n.op == crate::node::OP_INJL)
                .count(),
            1
        );
        assert_eq!(prune(&out.program, &[]).unwrap().program, out.program);
    }

    #[test]
    fn pruning_merges_duplicates_before_strict_replay() {
        assert_eq!(prune(&[0xa8, 0x40, 0x20], &[]).unwrap().program, [0x88, 0]);
        let w = n(WITNESS, 0, 0);
        let h = n(HIDDEN, 0, 0);
        let case = n(CASE, 1, 2);
        let input = [w, EMPTY_WIRE, h, case, h, n(CASE, 3, 4), n(COMP, 0, 5)];
        let shared = [w, EMPTY_WIRE, h, case, n(CASE, 3, 2), n(COMP, 0, 4)];
        let cmr = [0x55; 32];
        let out = prune(&encode(&input, cmr), &[0]).unwrap();
        assert_eq!(out.program, encode(&shared, cmr));
        assert_eq!(out.witness, [0]);
    }

    #[test]
    fn assertions_preserve_existing_hidden_commitments() {
        for tag in [INJL, INJR] {
            let mut wire = [
                EMPTY_WIRE,
                n(tag, 0, 0),
                n(PAIR, 1, 0),
                EMPTY_WIRE,
                n(HIDDEN, 0, 0),
                n(CASE, 3, 4),
                n(COMP, 2, 5),
            ];
            if tag == INJR {
                wire.swap(3, 4);
            }
            let p = encode(&wire, [0xa5; 32]);
            let out = prune(&p, &[]).unwrap();
            assert_eq!(out.program, p);
            assert!(out.mask.iter().all(|f| *f == VISIT_EXEC));
        }
    }

    #[test]
    fn retained_case_needs_a_direction_and_the_original_cmr() {
        let mut a = Arena::new();
        let bit = a.sum(a.one, a.one);
        let src = a.prod(bit, a.one);
        let arg = a.prod(a.one, a.one);
        let u = a.unit(arg);
        let root = a.case(u, u, src);
        let wire = [EMPTY_WIRE, n(CASE, 0, 0)];
        let check = |flags, roots: &[NodeRoots]| {
            prune_wire_dag_into(
                &wire,
                root,
                &[],
                &[0, 1],
                roots,
                &[1, flags],
                &mut [EMPTY_PENDING; 2],
                &mut [0; 2],
                &mut [EMPTY_KEY; 3],
                &mut [EMPTY_WIRE; 3],
                &mut [[0; 32]; 3],
            )
        };
        assert_eq!(check(VISIT_EXEC, &a.roots), Err(PruningFailed));
        assert_eq!(check(VISIT_EXEC | VISIT_RIGHT, &a.roots), Ok(3));
        a.roots[root as usize].cmr[0] ^= 1;
        assert_eq!(check(VISIT_EXEC | VISIT_LEFT, &a.roots), Err(PruningFailed));
    }

    #[test]
    fn compact_projection_consumes_erased_tags_and_only_the_selected_arm() {
        let mut a = Arena::new();
        let bit = a.sum(a.one, a.one);
        let pair = a.prod(bit, bit);
        let old = a.sum(pair, bit);
        let keep_second = a.prod(a.one, bit);
        let new = a.sum(keep_second, pair);
        let project_one = |input, ty| {
            let mut r = BitReader::new(0);
            let mut w = BitWriter::new(0);
            let mut out = [0];
            let result = project_witness_value_into(
                &a.tys,
                old,
                &a.tys,
                ty,
                &mut r,
                &[input],
                &mut w,
                &mut out,
                &mut [0; 12],
            );
            (result, r.pos, w.pos, out[0])
        };
        assert_eq!(project_one(0x20, new), (Ok(()), 3, 2, 0x40));
        assert_eq!(project_one(0xc0, a.one), (Ok(()), 2, 0, 0));
        assert_eq!(project_one(0xc0, new).0, Err(PruningFailed));
        assert_eq!(project_one(0x20, pair).0, Err(PruningFailed));
    }

    #[test]
    fn zero_width_products_still_require_compatible_shapes() {
        let mut a = Arena::new();
        let pair = a.prod(a.one, a.one);
        let deeper = a.prod(pair, pair);
        let mut t = deeper;
        for _ in 0..64 {
            t = a.prod(t, t);
        }
        let check = |old, new| {
            project_witness_value_into(
                &a.tys,
                old,
                &a.tys,
                new,
                &mut BitReader::new(0),
                &[],
                &mut BitWriter::new(0),
                &mut [],
                &mut [0; 160],
            )
        };
        assert_eq!(check(t, t), Ok(()));
        assert_eq!(check(deeper, pair), Ok(()));
        assert_eq!(check(pair, deeper), Err(PruningFailed));
    }

    #[test]
    fn zero_width_type_can_project_to_many_shared_shapes() {
        let mut old = Arena::new();
        let mut new = Arena::new();
        let mut full = old.prod(old.one, old.one);
        full = old.prod(full, full);
        let mut a = new.prod(new.one, new.one);
        let mut b = new.prod(a, new.one);
        let mut c = new.prod(new.one, a);
        for _ in 0..32 {
            full = old.prod(full, full);
            (a, b, c) = (new.prod(a, b), new.prod(a, c), new.prod(a, a));
        }
        let mut work = vec![0; 2 * old.ty_len + (old.ty_len * new.ty_len).div_ceil(32)];
        assert_eq!(
            project_witness_value_into(
                &old.tys,
                full,
                &new.tys,
                a,
                &mut BitReader::new(0),
                &[],
                &mut BitWriter::new(0),
                &mut [],
                &mut work,
            ),
            Ok(())
        );
    }

    #[test]
    fn case_and_assertion_use_one_representative() {
        // An assertion and case can have equal IHRs without a collision.
        for assertion_first in [true, false] {
            let mut wire = vec![EMPTY_WIRE, n(INJL, 0, 0), n(PAIR, 1, 0), EMPTY_WIRE];
            for assertion in [assertion_first, !assertion_first] {
                if assertion {
                    wire.push(n(HIDDEN, 0, 0));
                }
                let i = wire.len() as u32;
                wire.push(n(CASE, 3, if assertion { i - 1 } else { 3 }));
                wire.push(n(COMP, 2, i));
            }
            wire.extend([
                n(PAIR, if assertion_first { 6 } else { 5 }, 8),
                n(COMP, 9, 3),
            ]);
            let p = encode(&wire, merkle::cmr_unit());
            let out = prune(&p, &[]).unwrap();
            assert_eq!(out.nodes.iter().filter(|n| n.op == OP_ASSERTL).count(), 1);
            assert!(out.nodes.iter().all(|n| n.op != OP_CASE));
        }
    }

    #[test]
    fn disconnect_keeps_both_children() {
        let wire = [
            EMPTY_WIRE,
            n(PAIR, 0, 0),
            EMPTY_WIRE,
            n(DISCONNECT, 1, 2),
            EMPTY_WIRE,
            n(COMP, 3, 4),
        ];
        let p = encode(&wire, [0; 32]);
        let out = prune(&p, &[]).unwrap();
        assert_eq!(out.program, p);
        assert_eq!(out.nodes[3].op, OP_DISCONNECT);
        assert_eq!(out.mask, [VISIT_EXEC; 6]);
    }
}
