// SPDX-License-Identifier: MIT OR Apache-2.0

//! Pruning of redeem programs (see [`RedeemNode::prune`]).

use super::{Inner, RedeemNode};
use crate::arena::Arena;
use crate::bit_machine::{ExecutionError, PruneTracker};
use crate::jet::JetEnvironment;
use crate::{BitIter, BitMachine, decode, types};
use simplicity_core::{admission, codec, prune};
use std::sync::Arc;

pub(super) fn prune<JE: JetEnvironment, T: PruneTracker>(
    program: &RedeemNode,
    env: &JE,
    tracker: &mut T,
) -> Result<Arc<RedeemNode>, ExecutionError> {
    use ExecutionError::PruningFailed;
    let mut machine = BitMachine::for_program(program)?;
    machine.check_ready(program)?;
    // A case and its pruned assertion can share an IHR. Build the wire table and
    // execute its maximally-shared representatives in one traversal.
    let (wire, a) = Arena::from_wire::<JE::Jet>(program)?;
    machine.execute_arena(program, &a, env, tracker, true)?;
    let wire = wire.ok_or(PruningFailed)?;
    let mask: Vec<_> = a
        .source
        .iter()
        .map(|node| match node.inner() {
            Inner::Case(..) => {
                (u8::from(tracker.contains_left(node.ihr())) * admission::VISIT_LEFT)
                    | (u8::from(tracker.contains_right(node.ihr())) * admission::VISIT_RIGHT)
            }
            _ => 0,
        })
        .collect();

    let n = wire.rows.len();
    let mut rows = vec![codec::EMPTY_WIRE; 2 * n];
    let mut cmrs = vec![[0; 32]; 2 * n];
    let count = prune::prune_wire_dag_into(
        &wire.rows,
        (n - 1) as u32,
        &wire.hidden,
        &wire.live,
        &a.roots,
        &mask,
        &mut vec![prune::EMPTY_PENDING; n],
        &mut vec![0; n],
        &mut vec![prune::EMPTY_KEY; 2 * n],
        &mut rows,
        &mut cmrs,
    )
    .map_err(|_| PruningFailed)?;

    let pruned = types::Context::with_context(|ctx| {
        let root =
            decode::build::<JE::Jet>(&ctx, &rows[..count as usize], &cmrs, &wire.data, |index| {
                match a.source.get(index as usize)?.inner() {
                    Inner::Witness(v) => Some(v.shallow_clone()),
                    _ => None,
                }
            })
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
    if pruned.arrow().source.is_unit() && pruned.arrow().target.is_unit() {
        let (p, w) = pruned.to_vec_with_witness();
        let decoded = RedeemNode::decode::<_, _, JE::Jet>(BitIter::from(p), BitIter::from(w))
            .map_err(|_| PruningFailed)?;
        if decoded.ihr() != pruned.ihr() {
            return Err(PruningFailed);
        }
        BitMachine::check_coverage(&decoded, env).map_err(|_| PruningFailed)?;
    }
    Ok(pruned)
}
