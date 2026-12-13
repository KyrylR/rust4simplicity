// SPDX-License-Identifier: MIT OR Apache-2.0

//! Pruning of redeem programs (see [`RedeemNode::prune`]).

use super::{Inner, RedeemNode};
use crate::arena::Arena;
use crate::bit_machine::{ExecutionError, ExecutionError::PruningFailed, PruneTracker};
use crate::encode::Wire;
use crate::jet::JetEnvironment;
use crate::{BitIter, BitMachine, decode, types};
use simplicity_core::admission::{VISIT_LEFT, VISIT_RIGHT};
use simplicity_core::{codec, prune};
use std::sync::Arc;

pub(super) fn prune<JE: JetEnvironment, T: PruneTracker>(
    program: &RedeemNode,
    env: &JE,
    tracker: &mut T,
) -> Result<Arc<RedeemNode>, ExecutionError> {
    let mut machine = BitMachine::for_program(program)?;
    machine.check_ready(program)?;
    // A case and its pruned assertion can share an IHR. Build the wire table and
    // execute its maximally-shared representatives in one traversal.
    let (wire, arena) = Arena::from_wire::<JE::Jet>(program)?;
    machine.execute_arena(program, &arena, env, tracker, true)?;
    let wire = wire.ok_or(PruningFailed)?;
    let (rows, hidden) = prune_rows(&wire, &arena, tracker)?;

    // Retained witnesses refer to live indices in the original arena.
    let witness = |index: u32| match arena.source.get(index as usize)?.inner() {
        Inner::Witness(value) => Some(value.shallow_clone()),
        _ => None,
    };
    let pruned = types::Context::with_context(|ctx| {
        let root = decode::build::<JE::Jet>(&ctx, &rows, &hidden, &wire.data, witness)
            .map_err(|_| PruningFailed)?;
        root.to_redeem(
            |_| PruningFailed,
            || PruningFailed,
            |node, wit| {
                let ty = node.arrow().target.finalize().map_err(|_| PruningFailed)?;
                wit.as_ref().and_then(|w| w.prune(&ty)).ok_or(PruningFailed)
            },
        )
    })?;

    if pruned.cmr() != program.cmr() {
        return Err(PruningFailed);
    }
    if !pruned.arrow().source.is_unit() || !pruned.arrow().target.is_unit() {
        return Ok(pruned);
    }
    let (p, w) = pruned.to_vec_with_witness();
    let decoded = RedeemNode::decode::<_, _, JE::Jet>(BitIter::from(p), BitIter::from(w))
        .map_err(|_| PruningFailed)?;
    if decoded.ihr() != pruned.ihr() {
        return Err(PruningFailed);
    }
    BitMachine::check_coverage(&decoded, env).map_err(|_| PruningFailed)?;
    Ok(pruned)
}

fn prune_rows(
    wire: &Wire,
    arena: &Arena,
    tracker: &impl PruneTracker,
) -> Result<(Vec<codec::WireNode>, Vec<[u8; 32]>), ExecutionError> {
    let mut mask = vec![0; arena.source.len()];
    for (i, node) in arena.source.iter().enumerate() {
        if matches!(node.inner(), Inner::Case(..)) {
            mask[i] = (u8::from(tracker.contains_left(node.ihr())) * VISIT_LEFT)
                | (u8::from(tracker.contains_right(node.ihr())) * VISIT_RIGHT);
        }
    }

    let n = wire.rows.len();
    let mut stack = vec![prune::EMPTY_PENDING; n];
    let mut old_to_new = vec![0; n];
    let mut keys = vec![prune::EMPTY_KEY; 2 * n];
    let mut rows = vec![codec::EMPTY_WIRE; 2 * n];
    let mut cmrs = vec![[0; 32]; 2 * n];
    let count = prune::prune_wire_dag_into(
        &wire.rows,
        (n - 1) as u32,
        &wire.hidden,
        &wire.live,
        &arena.roots,
        &mask,
        &mut stack,
        &mut old_to_new,
        &mut keys,
        &mut rows,
        &mut cmrs,
    )
    .map_err(|_| PruningFailed)?;
    rows.truncate(count as usize);
    Ok((rows, cmrs))
}
