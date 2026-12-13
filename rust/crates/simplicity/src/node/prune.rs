// SPDX-License-Identifier: MIT OR Apache-2.0

//! Prune unexecuted branches of a [`RedeemNode`].

use std::sync::Arc;

use simplicity_core::admission::{VISIT_LEFT, VISIT_RIGHT};
use simplicity_core::{codec, prune};

use super::{Inner, RedeemNode};
use crate::arena::Arena;
use crate::bit_machine::ExecutionError::PruningFailed;
use crate::bit_machine::{ExecutionError, PruneTracker};
use crate::encode::Wire;
use crate::jet::JetEnvironment;
use crate::{BitIter, BitMachine, decode, types};

pub(super) fn prune<JE: JetEnvironment, T: PruneTracker>(
    program: &RedeemNode,
    env: &JE,
    tracker: &mut T,
) -> Result<Arc<RedeemNode>, ExecutionError> {
    let mut machine = BitMachine::for_program(program)?;
    machine.check_ready(program)?;

    // A case and its pruned assertion can share an IHR.
    // Build the wire table and execution arena together so both use the same representatives.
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
                wit.and_then(|w| w.prune(&ty)).ok_or(PruningFailed)
            },
        )
    })?;

    if pruned.cmr() != program.cmr() {
        return Err(PruningFailed);
    }

    let arrow = pruned.arrow();
    if arrow.source.is_unit() && arrow.target.is_unit() {
        check_pruned_program(&pruned, env)?;
    }

    Ok(pruned)
}

// Only unit-to-unit expressions can be decoded as programs.
fn check_pruned_program<JE: JetEnvironment>(
    program: &RedeemNode,
    env: &JE,
) -> Result<(), ExecutionError> {
    let (bytes, witness) = program.to_vec_with_witness();
    let decoded = RedeemNode::decode::<_, _, JE::Jet>(BitIter::from(bytes), BitIter::from(witness))
        .map_err(|_| PruningFailed)?;
    if decoded.ihr() != program.ihr() {
        return Err(PruningFailed);
    }

    BitMachine::check_coverage(&decoded, env).map_err(|_| PruningFailed)
}

fn prune_rows(
    wire: &Wire,
    arena: &Arena,
    tracker: &impl PruneTracker,
) -> Result<(Vec<codec::WireNode>, Vec<[u8; 32]>), ExecutionError> {
    let mask: Vec<_> = arena
        .source
        .iter()
        .map(|node| match node.inner() {
            Inner::Case(..) => {
                let ihr = node.ihr();
                let left = u8::from(tracker.contains_left(ihr)) * VISIT_LEFT;
                let right = u8::from(tracker.contains_right(ihr)) * VISIT_RIGHT;
                left | right
            }
            _ => 0,
        })
        .collect();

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
