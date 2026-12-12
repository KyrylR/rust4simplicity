//! Checked pruning of closed Core, Bitcoin and Elements programs. A decoded
//! arena stores padded witnesses, while the wire stores only selected sum tags.
//! All buffers are caller-owned. Discard partial output on any error.

#![allow(
    clippy::question_mark,
    clippy::too_many_arguments,
    clippy::redundant_pattern_matching,
    reason = "explicit failures and separate scratch slices for extraction"
)]

use crate::admission::{VISIT_LEFT, VISIT_RIGHT, check_coverage};
use crate::bit_machine::{self, CallStep, ExecError, Frame};
use crate::codec::{self, BitReader, BitWriter, Mode, Profile, WireNode};
use crate::infer::{self, Branch, InferError, Lengths, Var};
use crate::node::{Node, NodeRoots};
use crate::types::{TY_PROD, TY_SUM, TY_UNIT, TyEntry};
use crate::{jets, merkle};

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

// Keep the wire alphabet, commitments and both executions tied to one run.
#[derive(Clone, Copy)]
enum Run<'a> {
    Core(bool),
    Bitcoin(&'a jets::bitcoin::BitcoinRun<'a>),
    Elements(&'a jets::elements::ElementsRun<'a>),
}

fn profile(env: Run) -> Profile {
    match env {
        Run::Core(zero) => Profile::Core(zero),
        Run::Bitcoin(_) => Profile::Bitcoin,
        Run::Elements(_) => Profile::Elements,
    }
}

fn decode(
    program: &[u8],
    profile: Profile,
    network: &[[u8; 32]],
    wire: &mut [WireNode],
    hidden: &mut [[u8; 32]],
    map: &mut [u32],
) -> Result<(u32, u32), codec::CodecError> {
    match profile {
        Profile::Core(zero) => {
            infer::decode_for_assembly(program, Mode::Redeem, zero, network, wire, hidden, map)
        }
        _ => codec::decode_profile(program, Mode::Redeem, profile, wire, hidden, map),
    }
}

fn run(
    env: Run,
    lengths: Lengths,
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
) -> Result<Frame, ExecError> {
    fill(mask, 0);
    macro_rules! tracked {
        ($exec:ident $(, $run:ident)?) => {
            bit_machine::$exec(
                tys, lengths.types, nodes, roots, lengths.nodes, root, padded, program,
                cells, reads, writes, calls, fuel, mask $(, $run)?,
            )
        };
    }
    match env {
        Run::Core(_) => tracked!(exec_into_tracked),
        Run::Bitcoin(btc) => tracked!(exec_into_bitcoin_tracked, btc),
        Run::Elements(elm) => tracked!(exec_into_elements_tracked, elm),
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

// Replay through the same strict entry points available to the caller.
fn strict(
    program: &[u8],
    compact: &[u8],
    profile: Profile,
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
) -> Result<Lengths, InferError> {
    macro_rules! build {
        ($assemble:ident $(, $arg:ident)*) => {
            infer::$assemble(
                program, compact, Mode::Redeem, $($arg,)* wire, hidden, vars, work, tree, map,
                tys, tmrs, nodes, roots, padded,
            )
        };
    }
    match profile {
        Profile::Core(zero) => build!(decode_and_build_arena, zero, network),
        Profile::Bitcoin => build!(assemble_bitcoin_program_into),
        Profile::Elements => build!(assemble_elements_program_into),
    }
}

fn prune_program_into(
    program: &[u8],
    compact: &[u8],
    env: Run,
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
    let profile = profile(env);
    let count = match decode(program, profile, network, wire, hidden, map) {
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
        env,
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
        return Err(PruneError::Execution(e));
    }
    let count = match prune_wire_dag_into(
        wire, root, hidden, map, roots, mask, stack, work, keys, retained, cmrs,
    ) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if let Err(e) = infer::infer_types_for(profile, retained, count, vars, work, tree, fresh, tmrs)
    {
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
    if let Err(e) = infer::infer_types_for(profile, wire, n, vars, work, tree, tys, tmrs) {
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
    let program_bits = match codec::encode_profile(
        &wire[..n as usize],
        hidden,
        program,
        Mode::Redeem,
        profile,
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
    let decoded = match strict(
        encoded,
        &witness_out[..w],
        profile,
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
        env, decoded, i as u32, tys, nodes, roots, padded, encoded, cells, reads, writes, calls,
        fuel, mask,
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

macro_rules! entry {
    ($(#[$doc:meta])* $name:ident, $env:expr, $network:expr, $($arg:ident: $ty:ty),+) => {
        $(#[$doc])*
        pub fn $name(
            program: &[u8],
            compact: &[u8],
            $($arg: $ty,)+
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
            prune_program_into(
                program, compact, $env, $network, wire, hidden, vars, work, tree, map, tys, tmrs, nodes,
                roots, padded, cells, reads, writes, calls, fuel, mask, keys, stack, retained,
                cmrs, fresh, program_out, witness_out,
            )
        }
    };
}

entry! {
/// Prune one closed program and publish only a checked encoding. Pass
/// the same selector and commitment table as [infer::decode_and_build_arena].
/// The two wire and digest buffers alternate roles. Allow up to twice the
/// input record count for each, the traversal stack, keys and map. Size
/// both type arenas and inference scratch per [infer::infer_types]. The
/// work slice also serves [project_witness_value_into] for each witness.
/// VM buffers and step limit must suffice independently for both runs.
/// On success the original wire buffer, live arena and mask describe
/// the replay. Admission with a spend's budget remains a separate check.
prune_core_program_into, Run::Core(leading_zero), network, leading_zero: bool, network: &[[u8; 32]]
}

entry! {
/// Prune a Bitcoin program with the catalog of [infer::assemble_bitcoin_program_into].
/// Both executions use `bitcoin`. See [prune_core_program_into] for workspace requirements.
prune_bitcoin_program_into, Run::Bitcoin(bitcoin), &jets::bitcoin::BITCOIN_JET_CMRS, bitcoin: &jets::bitcoin::BitcoinRun
}

entry! {
/// Prune an Elements program with the catalog of [infer::assemble_elements_program_into].
/// Both executions use `elements`. See [prune_core_program_into] for workspace requirements.
prune_elements_program_into, Run::Elements(elements), &jets::elements::ELEMENTS_JET_CMRS, elements: &jets::elements::ElementsRun
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::admission::{
        HIDDEN_BOUNDS, VISIT_EXEC, check_consensus_admission, consensus_bounds_profile_into,
    };
    use crate::codec::*;
    use crate::infer::{EMPTY_BRANCH, EMPTY_VAR, PREDEFINED};
    use crate::jets::catalog::{JET_IS_ZERO_8, JET_VERIFY};
    use crate::jets::tx::{BaseInputView, HeaderView, OptHash, TapView};
    use crate::node::{
        OP_ASSERTL, OP_ASSERTR, OP_CASE, OP_DISCONNECT, OP_INJL, OP_JET, OP_WITNESS,
    };
    use crate::test_arena::{Arena, ZERO_FRAME, ZERO_STEP, assemble};
    use crate::types::ty_unit_entry;

    fn n(tag: u32, left: u32, right: u32) -> WireNode {
        WireNode { tag, left, right }
    }
    fn wire_of(rows: &[(u32, u32, u32)]) -> Vec<WireNode> {
        rows.iter().map(|&(t, l, r)| n(t, l, r)).collect()
    }
    fn encode(wire: &[WireNode], hidden: [u8; 32]) -> Vec<u8> {
        encode_for(Profile::Core(false), wire, hidden)
    }

    fn encode_for(profile: Profile, wire: &[WireNode], hidden: [u8; 32]) -> Vec<u8> {
        let (mut p, mut st) = (vec![0; 1024], vec![0; wire.len()]);
        let sz =
            encode_profile(wire, &[hidden], &[], Mode::Redeem, profile, &mut st, &mut p).unwrap();
        p.truncate(bytes(sz));
        p
    }

    struct Out {
        program: Vec<u8>,
        witness: Vec<u8>,
        nodes: Vec<Node>,
        mask: Vec<u8>,
        result: Pruned,
    }

    fn prune(p: &[u8], w: &[u8]) -> Result<Out, PruneError> {
        prune_for(Run::Core(false), p, w)
    }

    fn prune_for(env: Run, p: &[u8], w: &[u8]) -> Result<Out, PruneError> {
        let mut a = Arena::new();
        let c = 2 * decode_natural(&mut BitReader::new(0), p).unwrap() as usize;
        let v = 6 * c + PREDEFINED as usize;
        let (mut program, mut witness, mut mask) =
            (vec![0xff; 2048], vec![0xff; 128], vec![0xff; c]);
        let (mut w0, mut h0, mut v0) = (vec![EMPTY_WIRE; c], vec![[0; 32]; c], vec![EMPTY_VAR; v]);
        let (mut st, mut br, mut map) = (vec![0; 2 * v + 2], vec![EMPTY_BRANCH; v], vec![0; c]);
        let (mut rf, mut wf, mut cs) = ([ZERO_FRAME; 64], [ZERO_FRAME; 64], [ZERO_STEP; 128]);
        let (mut k, mut pend, mut w1) = (
            vec![EMPTY_KEY; c],
            vec![EMPTY_PENDING; c],
            vec![EMPTY_WIRE; c],
        );
        let (mut h1, mut pt) = (vec![[0; 32]; c], vec![ty_unit_entry(); v + 1]);
        macro_rules! apply {
            ($prune:ident, $($arg:expr),+) => {
                $prune(
                    p, w, $($arg,)+ &mut w0, &mut h0, &mut v0, &mut st, &mut br, &mut map,
                    &mut a.tys, &mut a.tmrs, &mut a.nodes, &mut a.roots, &mut [0xff; 128],
                    &mut [0xff; 1024], &mut rf, &mut wf, &mut cs, 1000, &mut mask, &mut k,
                    &mut pend, &mut w1, &mut h1, &mut pt, &mut program, &mut witness,
                )
            };
        }
        let result = match env {
            Run::Core(zero) => apply!(prune_core_program_into, zero, &[]),
            Run::Bitcoin(btc) => apply!(prune_bitcoin_program_into, btc),
            Run::Elements(elm) => apply!(prune_elements_program_into, elm),
        }?;
        let len = result.decoded.nodes;
        a.nodes.truncate(len);
        mask.truncate(len);
        program.truncate(bytes(result.program_bits));
        witness.truncate(bytes(result.witness_bits));
        let mut rows = vec![HIDDEN_BOUNDS; len];
        let b = consensus_bounds_profile_into(
            profile(env),
            &a.tys,
            &a.nodes,
            &a.roots[..len],
            64,
            &mut rows,
        )
        .unwrap();
        check_consensus_admission(b, 0, 4_000_050).unwrap();
        check_coverage(&a.nodes, len, &mask).unwrap();
        for i in 0..len {
            assert!(a.roots[..i].iter().all(|r| r.ihr != a.roots[i].ihr));
        }
        Ok(Out {
            program,
            witness,
            nodes: a.nodes,
            mask,
            result,
        })
    }

    const HEADER: HeaderView = HeaderView {
        version: 2,
        lock_time: 0,
        txid: [0; 32],
    };
    const TAP: TapView<'static> = TapView {
        leaf_version: 0xbe,
        internal_key: [1; 32],
        script_cmr: [2; 32],
        path: &[],
    };
    const ABSENT: OptHash = OptHash {
        present: false,
        digest: [0; 32],
    };

    fn input(sequence: u32) -> BaseInputView {
        BaseInputView {
            prev_txid: [3; 32],
            vout: 0,
            sequence,
            script_sig_hash: [0; 32],
            annex_hash: ABSENT,
            spent_script_hash: [0; 32],
        }
    }

    fn check_network(env: Run, changed: Run, is_final: u32) {
        // The left arm checks the transaction. Only the right arm needs
        // the second witness bit, which disappears when that arm is hidden.
        let wire = wire_of(&[
            (WITNESS, 0, 0),
            (UNIT, 0, 0),
            (JET, is_final, 0),
            (COMP, 1, 2),
            (JET, JET_VERIFY, 0),
            (COMP, 3, 4),
            (DROP, 4, 0),
            (CASE, 5, 6),
            (COMP, 0, 7),
        ]);
        let profile = profile(env);
        let p = encode_for(profile, &wire, [0; 32]);
        let (original, _, before) = assemble(profile, &p, &[0x40], Mode::Redeem).unwrap();
        let out = prune_for(env, &p, &[0x40]).unwrap();
        assert_eq!(out.result.roots.cmr, original.roots[before.nodes - 1].cmr);
        assert_eq!((before.witness_bits, out.result.witness_bits), (2, 1));
        assert_eq!(out.witness, [0]);
        assert!(
            out.nodes
                .iter()
                .any(|n| n.op == OP_JET && n.aux0 == is_final)
        );
        assert!(out.nodes.iter().any(|n| n.op == OP_ASSERTL));
        assert!(out.nodes.iter().all(|n| n.op != OP_CASE));

        // Use the public strict assembler on the emitted bytes and replay
        // in a fresh arena. Redeem mode also checks hidden identities.
        let (a, bits, sz) = assemble(profile, &out.program, &out.witness, Mode::Redeem).unwrap();
        assert_eq!(sz, out.result.decoded);
        assert_eq!(a.roots[sz.nodes - 1], out.result.roots);
        let mut mask = vec![0; sz.nodes];
        run(
            env,
            sz,
            (sz.nodes - 1) as u32,
            &a.tys,
            &a.nodes,
            &a.roots,
            &bits,
            &out.program,
            &mut [0; 128],
            &mut [ZERO_FRAME; 8],
            &mut [ZERO_FRAME; 8],
            &mut [ZERO_STEP; 32],
            100,
            &mut mask,
        )
        .unwrap();
        assert_eq!(out.mask, mask);
        check_coverage(&a.nodes, sz.nodes, &mask).unwrap();

        for (env, program, witness) in [
            (changed, &p, 0x40),
            (changed, &out.program, 0),
            (env, &p, 0x80),
        ] {
            assert!(matches!(
                prune_for(env, program, &[witness]),
                Err(PruneError::Execution(ExecError::JetFailed))
            ));
        }
        assert!(prune_for(Run::Core(true), &p, &[0x40]).is_err());
    }

    #[test]
    fn prune_bitcoin_checks_finality_and_projects_witness() {
        use jets::bitcoin::*;
        let inputs = [u32::MAX, 0].map(|seq| BitcoinInputView {
            base: input(seq),
            value: 1,
        });
        let caches = inputs.each_ref().map(|row| {
            prepare_bitcoin_cache(&BitcoinTxView {
                header: HEADER,
                inputs: std::slice::from_ref(row),
                outputs: &[],
            })
        });
        let [good, bad] = caches.each_ref().map(|c| c.run(&TAP, 0).unwrap());
        check_network(Run::Bitcoin(&good), Run::Bitcoin(&bad), JET_TX_IS_FINAL);
    }

    #[test]
    fn prune_elements_checks_finality_and_projects_witness() {
        use jets::elements::*;
        let issuance = RawIssuance {
            blinding_nonce: [0; 32],
            asset_entropy: [0; 32],
            amount: Amount::None,
            inflation_keys: Amount::None,
            amount_range_proof: &[],
            inflation_keys_range_proof: &[],
        };
        let inputs = [u32::MAX, 0].map(|seq| {
            prepare_input(
                input(seq),
                ABSENT,
                Confidential::Explicit([1; 32]),
                Amount::Explicit(1),
                &issuance,
            )
        });
        let caches = inputs.each_ref().map(|row| {
            prepare_elements_cache(
                &ElementsTxView {
                    header: HEADER,
                    inputs: std::slice::from_ref(row),
                    outputs: &[],
                    data: &[],
                },
                &mut [],
            )
            .unwrap()
        });
        let [good, bad] = caches.each_ref().map(|c| c.run(&TAP, [4; 32], 0).unwrap());
        check_network(Run::Elements(&good), Run::Elements(&bad), JET_TX_IS_FINAL);
    }

    #[test]
    fn pruning_cases_sharing_and_witnesses() {
        for dup in [false, true] {
            let mut w = wire_of(&[
                (UNIT, 0, 0),
                (INJL, 0, 0),
                (PAIR, 1, 0),
                (UNIT, 0, 0),
                (CASE, 3, 3),
                (COMP, 2, 4),
                (INJR, 0, 0),
                (PAIR, 6, 0),
            ]);
            let c = if dup {
                w.push(n(CASE, 3, 3));
                8
            } else {
                4
            };
            let i = w.len() as u32;
            w.extend([n(COMP, 7, c), n(PAIR, 5, i), n(COMP, i + 1, 3)]);
            let out = prune(&encode(&w, [0; 32]), &[]).unwrap();
            let flags: Vec<_> = out
                .nodes
                .iter()
                .zip(&out.mask)
                .filter_map(|(x, f)| (x.op == OP_CASE).then_some(*f))
                .collect();
            assert_eq!(flags, [VISIT_EXEC | VISIT_LEFT | VISIT_RIGHT]);
            assert_eq!(prune(&out.program, &[]).unwrap().program, out.program);
        }

        // Unused constraint erases witness
        let w1 = wire_of(&[
            (WITNESS, 0, 0),
            (WITNESS, 0, 0),
            (PAIR, 0, 1),
            (IDEN, 0, 0),
            (DROP, 3, 0),
            (UNIT, 0, 0),
            (COMP, 4, 5),
            (JET, JET_VERIFY, 0),
            (COMP, 4, 7),
            (CASE, 6, 8),
            (COMP, 2, 9),
        ]);
        let p = encode(&w1, [0; 32]);
        let l = prune(&p, &[0x40]).unwrap();
        assert_eq!((l.result.witness_bits, l.witness.as_slice()), (1, &[0][..]));
        assert!(l.nodes.iter().any(|x| x.op == OP_WITNESS && x.right == 0));
        assert!(l.nodes.iter().any(|x| x.op == OP_ASSERTL));
        let r = prune(&p, &[0xc0]).unwrap();
        assert_eq!(r.result.roots.cmr, l.result.roots.cmr);
        assert_eq!(
            (r.result.witness_bits, r.witness.as_slice()),
            (1, &[0x80][..])
        );
        assert!(r.nodes.iter().any(|x| x.op == OP_ASSERTR));
        assert!(matches!(
            prune(&p, &[0x80]),
            Err(PruneError::Execution(ExecError::JetFailed))
        ));

        // Projection skips old sum padding before next product field
        let w2 = wire_of(&[
            (WITNESS, 0, 0),
            (JET, JET_VERIFY, 0),
            (DROP, 1, 0),
            (JET, JET_IS_ZERO_8, 0),
            (TAKE, 3, 0),
            (COMP, 4, 1),
            (CASE, 2, 5),
            (COMP, 0, 6),
        ]);
        let p = encode(&w2, [0; 32]);
        let (l, r) = (
            prune(&p, &[0x40]).unwrap(),
            prune(&p, &[0x80, 0x40]).unwrap(),
        );
        assert_eq!(
            (l.result.witness_bits, l.witness.as_slice()),
            (2, &[0x40][..])
        );
        assert_eq!(
            (r.result.witness_bits, r.witness.as_slice()),
            (9, &[0x80, 0][..])
        );
        assert_eq!(l.result.roots.cmr, r.result.roots.cmr);

        // Equal parent identities with differently typed children
        let w3 = wire_of(&[
            (UNIT, 0, 0),
            (INJL, 0, 0),
            (UNIT, 0, 0),
            (COMP, 1, 2),
            (INJL, 0, 0),
            (UNIT, 0, 0),
            (COMP, 4, 5),
            (PAIR, 3, 6),
            (PAIR, 1, 0),
            (UNIT, 0, 0),
            (JET, JET_VERIFY, 0),
            (TAKE, 10, 0),
            (CASE, 9, 11),
            (COMP, 8, 12),
            (PAIR, 7, 13),
            (UNIT, 0, 0),
            (COMP, 14, 15),
        ]);
        let out = prune(&encode(&w3, [0; 32]), &[]).unwrap();
        assert_eq!(out.nodes.iter().filter(|x| x.op == OP_INJL).count(), 1);
        assert_eq!(prune(&out.program, &[]).unwrap().program, out.program);

        // Merges duplicates before strict replay
        assert_eq!(prune(&[0xa8, 0x40, 0x20], &[]).unwrap().program, [0x88, 0]);
        let (w, h, cs, cmr) = (n(WITNESS, 0, 0), n(HIDDEN, 0, 0), n(CASE, 1, 2), [0x55; 32]);
        let inp = [w, EMPTY_WIRE, h, cs, h, n(CASE, 3, 4), n(COMP, 0, 5)];
        let sh = [w, EMPTY_WIRE, h, cs, n(CASE, 3, 2), n(COMP, 0, 4)];
        let out = prune(&encode(&inp, cmr), &[0]).unwrap();
        assert_eq!((out.program, out.witness), (encode(&sh, cmr), vec![0]));

        // Assertions preserve existing hidden commitments
        for tag in [INJL, INJR] {
            let mut w = wire_of(&[
                (UNIT, 0, 0),
                (tag, 0, 0),
                (PAIR, 1, 0),
                (UNIT, 0, 0),
                (HIDDEN, 0, 0),
                (CASE, 3, 4),
                (COMP, 2, 5),
            ]);
            if tag == INJR {
                w.swap(3, 4);
            }
            let p = encode(&w, [0xa5; 32]);
            let out = prune(&p, &[]).unwrap();
            assert_eq!(out.program, p);
            assert!(out.mask.iter().all(|f| *f == VISIT_EXEC));
        }

        // Case and assertion use one representative
        for first in [true, false] {
            let mut w = vec![EMPTY_WIRE, n(INJL, 0, 0), n(PAIR, 1, 0), EMPTY_WIRE];
            for asst in [first, !first] {
                if asst {
                    w.push(n(HIDDEN, 0, 0));
                }
                let i = w.len() as u32;
                w.extend([n(CASE, 3, if asst { i - 1 } else { 3 }), n(COMP, 2, i)]);
            }
            w.extend([n(PAIR, if first { 6 } else { 5 }, 8), n(COMP, 9, 3)]);
            let out = prune(&encode(&w, merkle::cmr_unit()), &[]).unwrap();
            assert_eq!(out.nodes.iter().filter(|x| x.op == OP_ASSERTL).count(), 1);
            assert!(out.nodes.iter().all(|x| x.op != OP_CASE));
        }

        // Disconnect keeps both children
        let wd = wire_of(&[
            (UNIT, 0, 0),
            (PAIR, 0, 0),
            (UNIT, 0, 0),
            (DISCONNECT, 1, 2),
            (UNIT, 0, 0),
            (COMP, 3, 4),
        ]);
        let p = encode(&wd, [0; 32]);
        let out = prune(&p, &[]).unwrap();
        assert_eq!(
            (out.program, out.nodes[3].op, out.mask),
            (p, OP_DISCONNECT, vec![VISIT_EXEC; 6])
        );
    }

    #[test]
    fn retained_case_and_projection_edges() {
        let mut a = Arena::new();
        let bit = a.sum(a.one, a.one);
        let (src, arg) = (a.prod(bit, a.one), a.prod(a.one, a.one));
        let u = a.unit(arg);
        let root = a.case(u, u, src);
        let wire = [EMPTY_WIRE, n(CASE, 0, 0)];
        let check = |flags, roots: &[NodeRoots]| {
            let (mut pend, mut map, mut k) = ([EMPTY_PENDING; 2], [0; 2], [EMPTY_KEY; 3]);
            let (mut ow, mut oh) = ([EMPTY_WIRE; 3], [[0; 32]; 3]);
            prune_wire_dag_into(
                &wire,
                root,
                &[],
                &[0, 1],
                roots,
                &[1, flags],
                &mut pend,
                &mut map,
                &mut k,
                &mut ow,
                &mut oh,
            )
        };
        assert_eq!(check(VISIT_EXEC, &a.roots), Err(PruningFailed));
        assert_eq!(check(VISIT_EXEC | VISIT_RIGHT, &a.roots), Ok(3));
        a.roots[root as usize].cmr[0] ^= 1;
        assert_eq!(check(VISIT_EXEC | VISIT_LEFT, &a.roots), Err(PruningFailed));

        let pair = a.prod(bit, bit);
        let (old, keep) = (a.sum(pair, bit), a.prod(a.one, bit));
        let new = a.sum(keep, pair);
        let proj = |inp, ty| {
            let (mut r, mut w, mut out, mut st) =
                (BitReader::new(0), BitWriter::new(0), [0], [0; 12]);
            let res = project_witness_value_into(
                &a.tys,
                old,
                &a.tys,
                ty,
                &mut r,
                &[inp],
                &mut w,
                &mut out,
                &mut st,
            );
            (res, r.pos, w.pos, out[0])
        };
        assert_eq!(proj(0x20, new), (Ok(()), 3, 2, 0x40));
        assert_eq!(proj(0xc0, a.one), (Ok(()), 2, 0, 0));
        assert_eq!(proj(0xc0, new).0, Err(PruningFailed));
        assert_eq!(proj(0x20, pair).0, Err(PruningFailed));

        let deeper = a.prod(arg, arg);
        let mut t = deeper;
        for _ in 0..64 {
            t = a.prod(t, t);
        }
        let p0 = |o, n| {
            let (mut r, mut w, mut st) = (BitReader::new(0), BitWriter::new(0), [0; 160]);
            project_witness_value_into(&a.tys, o, &a.tys, n, &mut r, &[], &mut w, &mut [], &mut st)
        };
        assert_eq!(
            (p0(t, t), p0(deeper, arg), p0(arg, deeper)),
            (Ok(()), Ok(()), Err(PruningFailed))
        );

        let (mut oa, mut na) = (Arena::new(), Arena::new());
        let p = oa.prod(oa.one, oa.one);
        let mut full = oa.prod(p, p);
        let mut x = na.prod(na.one, na.one);
        let (mut y, mut z) = (na.prod(x, na.one), na.prod(na.one, x));
        for _ in 0..32 {
            full = oa.prod(full, full);
            (x, y, z) = (na.prod(x, y), na.prod(x, z), na.prod(x, x));
        }
        let mut work = vec![0; 2 * oa.ty_len + (oa.ty_len * na.ty_len).div_ceil(32)];
        let (mut r, mut w) = (BitReader::new(0), BitWriter::new(0));
        assert_eq!(
            project_witness_value_into(
                &oa.tys,
                full,
                &na.tys,
                x,
                &mut r,
                &[],
                &mut w,
                &mut [],
                &mut work
            ),
            Ok(())
        );
    }
}
