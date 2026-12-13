// SPDX-License-Identifier: MIT OR Apache-2.0

//! Translate shared, typed expressions to the flat storage used by the engine.

use std::collections::HashMap;

use simplicity_core::{
    analysis,
    codec::{self, Profile},
    jets,
    node::*,
    types,
};

#[cfg(feature = "bitcoin")]
use crate::SpendError::{self, ExecMemory, Execution, InvalidProgram};
use crate::{
    BitCollector, RedeemNode, Tmr, Value,
    bit_machine::{ExecutionError, INVALID},
    dag::{DagLike, SharingTracker},
    encode::Wire,
    jet,
    node::Inner,
    types::{CompleteBound, Final},
};

pub(crate) const BLANK_NODE: Node = Node {
    op: OP_UNIT,
    left: 0,
    right: 0,
    src_ty: 0,
    tgt_ty: 0,
    aux0: 0,
    aux1: 0,
    aux2: 0,
};

#[derive(Default)]
pub(crate) struct Arena<'a> {
    pub types: Vec<types::TyEntry>,
    pub nodes: Vec<Node>,
    pub roots: Vec<NodeRoots>,
    pub source: Vec<&'a RedeemNode>,
    pub bits: Vec<u8>,
    pub words: Vec<u8>,
}

impl<'a> Arena<'a> {
    pub fn new<J: jet::Jet>(
        program: &'a RedeemNode,
        sharing: impl SharingTracker<&'a RedeemNode>,
    ) -> Result<Self, ExecutionError> {
        let mut types = Types::default();
        let mut arena = Self::default();

        for item in program.post_order_iter_with_tracker(sharing) {
            let first = item.left_index.unwrap_or(0) as u32;
            // The iterator presents the visible child of either assertion as its first child.
            let (left, right) = match item.node.inner() {
                Inner::AssertR(..) => (0, first),
                _ => (first, item.right_index.unwrap_or(0) as u32),
            };
            arena.push_node::<J>(&mut types, item.node, left, right)?;
        }

        arena.types = types.rows;
        Ok(arena)
    }

    /// Build the wire table and the maximally shared arena in one traversal.
    pub fn from_wire<J: jet::Jet>(
        program: &'a RedeemNode,
    ) -> Result<(Option<Wire>, Self), ExecutionError> {
        let mut types = Types::default();
        let mut arena = Self::default();

        let wire = match Wire::from_program_with(
            program,
            || ExecutionError::PruningFailed,
            |p, left, right| arena.push_node::<J>(&mut types, p, left, right),
        ) {
            Ok(wire) => wire,
            // Fail entropy can overflow the wire's word buffer even when the arena fits.
            // Rebuild the arena alone so execution errors still take precedence.
            Err(ExecutionError::PruningFailed) => {
                drop((types, arena));
                return Ok((
                    None,
                    Self::new::<J>(program, crate::dag::MaxSharing::default())?,
                ));
            }
            Err(e) => return Err(e),
        };

        arena.types = types.rows;
        Ok((Some(wire), arena))
    }

    /// Re-infer the wire program at the spend boundary so core checks roots and concrete types.
    #[cfg(feature = "bitcoin")]
    pub fn spend<J: jet::Jet>(program: &'a RedeemNode) -> Result<Self, SpendError> {
        use simplicity_core::infer;

        let (wire, source) = Self::spend_wire(program)?;
        let (witness_width, compact) = spend_witnesses::<J>(&source)?;

        let catalog: &[[u8; 32]] = match jet::profile::<J>() {
            Profile::Core(_) => &jets::core::CORE_JET_CMRS,
            Profile::Bitcoin => &jets::bitcoin::BITCOIN_JET_CMRS,
            Profile::Elements => &jets::elements::ELEMENTS_JET_CMRS,
        };
        let n = wire.rows.len();
        let v = infer::PREDEFINED as usize + 6 * n;
        let zero = NodeRoots {
            cmr: [0; 32],
            imr: [0; 32],
            ihr: [0; 32],
            amr: [0; 32],
        };

        let mut arena = Self {
            types: scratch(types::ty_unit_entry(), v + 1)?,
            nodes: scratch(BLANK_NODE, n)?,
            roots: scratch(zero, n)?,
            bits: scratch(0, witness_width.div_ceil(8) as usize)?,
            source,
            words: wire.data,
        };
        let mut vars = scratch(infer::EMPTY_VAR, v)?;
        let mut work = scratch(0, 2 * v + 2)?;
        let mut tree = scratch(infer::EMPTY_BRANCH, v)?;
        let mut map = scratch(0, n)?;
        let mut tmrs = scratch([0; 32], v + 1)?;

        let sizes = infer::infer_and_build_arena(
            &wire.rows,
            n as u32,
            &wire.hidden,
            &arena.words,
            &compact,
            codec::Mode::Redeem,
            catalog,
            &mut vars,
            &mut work,
            &mut tree,
            &mut map,
            &mut arena.types,
            &mut tmrs,
            &mut arena.nodes,
            &mut arena.roots,
            &mut arena.bits,
        )
        .map_err(|_| InvalidProgram)?;

        arena.types.truncate(sizes.types);
        arena.nodes.truncate(sizes.nodes);
        arena.roots.truncate(sizes.nodes);

        let cached = arena.source.iter().copied().map(node_roots);
        if arena.source.len() != sizes.nodes || cached.ne(arena.roots.iter().copied()) {
            return Err(InvalidProgram);
        }

        Ok(arena)
    }

    pub fn bounds(&self, profile: Profile) -> Result<analysis::NodeBounds, ExecutionError> {
        let prices: &[u32] = match profile {
            Profile::Core(_) => &jets::core::CORE_JET_COSTS,
            Profile::Bitcoin => &jets::bitcoin::BITCOIN_JET_COSTS,
            Profile::Elements => &jets::elements::ELEMENTS_JET_COSTS,
        };
        let zero = analysis::NodeBounds {
            extra_cells: 0,
            extra_frames: 0,
            cost: 0,
            max_stack: 0,
        };
        let mut bounds = vec![zero; self.nodes.len()];

        analysis::compute_bounds_into(
            &self.types,
            self.types.len(),
            &self.nodes,
            self.nodes.len(),
            prices,
            &mut bounds,
        )
        .map_err(|_| INVALID)?;

        bounds.pop().ok_or(INVALID)
    }

    fn push_node<J: jet::Jet>(
        &mut self,
        types: &mut Types,
        node: &'a RedeemNode,
        left: u32,
        right: u32,
    ) -> Result<(), ExecutionError> {
        let mut row = Node {
            left,
            right,
            src_ty: types.insert(&node.arrow().source),
            tgt_ty: types.insert(&node.arrow().target),
            ..BLANK_NODE
        };

        row.op = match node.inner() {
            Inner::Iden => OP_IDEN,
            Inner::Unit => OP_UNIT,
            Inner::InjL(_) => OP_INJL,
            Inner::InjR(_) => OP_INJR,
            Inner::Take(_) => OP_TAKE,
            Inner::Drop(_) => OP_DROP,
            Inner::Comp(..) => OP_COMP,
            Inner::Case(..) => OP_CASE,
            Inner::AssertL(..) => OP_ASSERTL,
            Inner::AssertR(..) => OP_ASSERTR,
            Inner::Pair(..) => OP_PAIR,
            Inner::Disconnect(..) => OP_DISCONNECT,
            Inner::Fail(_) => OP_FAIL,
            Inner::Word(word) => {
                row.left = append(&mut self.words, word.as_value())?;
                row.aux0 = word.n() as u32;
                OP_WORD
            }
            Inner::Witness(v) => {
                row.left = append(&mut self.bits, v)?;
                row.right = v.padded_len() as u32;
                OP_WITNESS
            }
            Inner::Jet(j) if !j.as_any().is::<J>() => return Err(ExecutionError::JetTypeMismatch),
            Inner::Jet(j) => {
                row.aux0 = jet::identify(j.as_ref())?.1;
                OP_JET
            }
        };

        self.nodes.push(row);
        self.roots.push(node_roots(node));
        self.source.push(node);
        Ok(())
    }

    #[cfg(feature = "bitcoin")]
    fn spend_wire(program: &'a RedeemNode) -> Result<(Wire, Vec<&'a RedeemNode>), SpendError> {
        const MAX_NODES: usize = codec::DAG_LEN_MAX as usize;
        let mut source = Some(Vec::new());

        // Wire validity and the DAG limit take precedence over allocation errors.
        let record = |node: &'a RedeemNode, _, _| {
            let Some(nodes) = &mut source else {
                return Ok(());
            };
            if nodes.len() == MAX_NODES {
                return Err(InvalidProgram);
            }
            if nodes.try_reserve(1).is_ok() {
                nodes.push(node);
            } else {
                source = None;
            }
            Ok(())
        };

        let wire = Wire::from_program_with(program, || InvalidProgram, record)?;
        if wire.rows.len() > MAX_NODES {
            return Err(InvalidProgram);
        }

        Ok((wire, source.ok_or(ExecMemory)?))
    }
}

// Consensus limits each witness separately.
// The combined width must also fit the arena's 32-bit offsets.
pub(crate) fn add_witness_width(total: u32, width: usize) -> Option<u32> {
    let width = u32::try_from(width).ok()?;
    if width > codec::MAX_WITNESS_CELLS {
        return None;
    }
    total.checked_add(width)
}

pub(crate) fn bit_offset(bits: &[u8]) -> Option<u32> {
    bits.len().checked_mul(8)?.try_into().ok()
}

pub(crate) fn append(bits: &mut Vec<u8>, value: &Value) -> Result<u32, ExecutionError> {
    let offset = bit_offset(bits).ok_or(INVALID)?;
    bits.extend(value.iter_padded().collect_bits().0);
    Ok(offset)
}

pub(crate) fn check_sharing(ids: &[[u8; 32]]) -> Result<(), crate::decode::Error> {
    let n = ids.len();
    simplicity_core::infer::check_maximal_sharing_into(ids, &mut vec![0; n], &mut vec![0; n])
        .map_err(|_| crate::decode::Error::SharingNotMaximal)
}

#[cfg(feature = "bitcoin")]
pub(crate) fn scratch<T: Clone>(item: T, len: usize) -> Result<Vec<T>, SpendError> {
    let mut buf = Vec::new();
    buf.try_reserve_exact(len).map_err(|_| ExecMemory)?;
    buf.resize(len, item);
    Ok(buf)
}

#[derive(Default)]
struct Types {
    rows: Vec<types::TyEntry>,
    indices: HashMap<Tmr, u32>,
}

impl Types {
    fn insert(&mut self, ty: &Final) -> u32 {
        let mut todo = vec![ty];

        while let Some(t) = todo.pop() {
            let root = t.tmr();
            if self.indices.contains_key(&root) {
                continue;
            }

            let row = match t.bound() {
                CompleteBound::Unit => types::ty_unit_entry(),
                CompleteBound::Product(l, r) | CompleteBound::Sum(l, r) => {
                    let (Some(&left), Some(&right)) =
                        (self.indices.get(&l.tmr()), self.indices.get(&r.tmr()))
                    else {
                        todo.extend([t, r, l]);
                        continue;
                    };

                    let tag = if t.as_sum().is_some() {
                        types::TY_SUM
                    } else {
                        types::TY_PROD
                    };
                    types::TyEntry {
                        tag,
                        left,
                        right,
                        bit_width: u32::try_from(t.bit_width()).unwrap_or(u32::MAX),
                    }
                }
            };

            self.indices.insert(root, self.rows.len() as u32);
            self.rows.push(row);
        }

        self.indices[&ty.tmr()]
    }
}

fn node_roots(node: &RedeemNode) -> NodeRoots {
    NodeRoots {
        cmr: node.cmr().to_byte_array(),
        imr: node.imr().to_byte_array(),
        ihr: node.ihr().to_byte_array(),
        amr: node.amr().to_byte_array(),
    }
}

#[cfg(feature = "bitcoin")]
fn spend_witnesses<J: jet::Jet>(source: &[&RedeemNode]) -> Result<(u32, Vec<u8>), SpendError> {
    let mut width = 0;
    let mut compact_width = 0;

    for node in source {
        match node.inner() {
            Inner::Jet(j) if !j.as_any().is::<J>() => {
                return Err(Execution(ExecutionError::JetTypeMismatch));
            }
            Inner::Witness(v) => {
                width = add_witness_width(width, v.padded_len()).ok_or(ExecMemory)?;
                compact_width += v.compact_len();
            }
            _ => {}
        }
    }

    let witnesses = source.iter().filter_map(|node| match node.inner() {
        Inner::Witness(v) => Some(v),
        _ => None,
    });
    let mut compact = Vec::new();
    compact
        .try_reserve_exact(compact_width.div_ceil(8))
        .map_err(|_| ExecMemory)?;

    let mut writer = crate::BitWriter::new(&mut compact);
    crate::encode::encode_witness(witnesses, &mut writer)
        .and_then(|_| writer.flush_all())
        .map_err(|_| InvalidProgram)?;

    Ok((width, compact))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::node::{
        ConstructNode, CoreConstructible as _, DisconnectConstructible as _,
        WitnessConstructible as _,
    };
    use crate::{Cmr, FailEntropy, dag::MaxSharing, value::Word};

    #[test]
    fn witness_width_checks_before_allocation() {
        let max = simplicity_core::codec::MAX_WITNESS_CELLS;

        assert_eq!(add_witness_width(max, max as usize), Some(2 * max));
        assert_eq!(add_witness_width(0, max as usize + 1), None);
        assert_eq!(add_witness_width(u32::MAX - 1, 1), Some(u32::MAX));
        assert_eq!(add_witness_width(u32::MAX, 1), None);

        #[cfg(feature = "bitcoin")]
        assert!(matches!(
            scratch(0u64, usize::MAX),
            Err(crate::SpendError::ExecMemory)
        ));
    }

    #[cfg(feature = "bitcoin")]
    #[test]
    fn mixed_jet_error_precedence() {
        use crate::node::redeem_data;
        use crate::types::{Context, FinalArrow};

        // Construct each family separately because type inference rejects mixed jets.
        let jet = |j: &dyn jet::Jet| {
            Context::with_context(|ctx| {
                Arc::<ConstructNode>::jet(&ctx, j)
                    .finalize_unpruned()
                    .unwrap()
            })
        };
        let inner = Inner::Comp(jet(&jet::Core::Complement1), jet(&jet::Bitcoin::Verify));
        let arrow = FinalArrow {
            source: Final::u1(),
            target: Final::unit(),
        };
        let data = redeem_data(arrow, inner.as_ref());
        let program = RedeemNode::from_parts(inner, data);

        assert!(matches!(
            Arena::spend::<jet::Core>(&program),
            Err(crate::SpendError::InvalidProgram)
        ));
        assert!(matches!(
            Arena::from_wire::<jet::Core>(&program),
            Err(ExecutionError::JetTypeMismatch)
        ));
    }

    #[cfg(feature = "bitcoin")]
    #[test]
    fn spend_rechecks_cached_roots() {
        let arrow = crate::types::FinalArrow {
            source: Final::unit(),
            target: Final::unit(),
        };
        let data = crate::node::redeem_data(arrow, Inner::Iden);
        let program = RedeemNode::from_parts(Inner::Unit, data);

        assert!(matches!(
            Arena::spend::<jet::Bitcoin>(&program),
            Err(crate::SpendError::InvalidProgram)
        ));
    }

    #[test]
    fn wire_arena_matches_max_sharing() {
        let prog = sample_program();

        let (wire, by_wire) = Arena::from_wire::<jet::Core>(&prog).unwrap();
        let by_max = Arena::new::<jet::Core>(&prog, MaxSharing::default()).unwrap();

        assert_eq!(wire.unwrap().hidden.len(), 1);
        assert_eq!(by_wire.types, by_max.types);
        assert_eq!(by_wire.nodes, by_max.nodes);
        assert_eq!(by_wire.roots, by_max.roots);
        assert_eq!(by_wire.bits, by_max.bits);
        assert_eq!(by_wire.words, by_max.words);
        assert_eq!(by_wire.source.len(), by_max.source.len());
        assert!(
            by_wire
                .source
                .iter()
                .zip(&by_max.source)
                .all(|(a, b)| a.ihr() == b.ihr())
        );
    }

    #[test]
    fn single_pass_encoding_matches_two_pass() {
        let prog = sample_program();
        let (mut program, mut witness) = (Vec::new(), Vec::new());
        let program_bits = prog.encode_without_witness(&mut program).unwrap();
        let expected_witness = crate::write_to_vec(|w| {
            crate::encode::encode_witness(
                prog.as_ref()
                    .post_order_iter::<MaxSharing<_>>()
                    .into_witnesses(),
                w,
            )
        });

        let mut combined = Vec::new();
        let lengths = prog
            .encode_with_witness(&mut combined, &mut witness)
            .unwrap();

        assert_eq!(lengths, (program_bits, 33));
        assert_eq!(combined, program);
        assert_eq!(witness, expected_witness);
        assert_eq!(witness, [0, 0, 0, 9, 0x80]);
    }

    fn sample_program() -> Arc<RedeemNode> {
        type N<'b> = Arc<ConstructNode<'b>>;
        fn pair<'b>(a: &N<'b>, b: &N<'b>) -> N<'b> {
            N::pair(a, b).unwrap()
        }
        fn comp<'b>(a: &N<'b>, b: &N<'b>) -> N<'b> {
            N::comp(a, b).unwrap()
        }

        crate::types::Context::with_context(|ctx| {
            let u = N::unit(&ctx);
            let w = N::const_word(&ctx, Word::u32(7));
            let wit = N::witness(&ctx, Some(Value::u32(9)));
            let fail = N::fail(&ctx, FailEntropy::ZERO);
            let add = comp(&pair(&w, &wit), &N::jet(&ctx, &jet::Core::Add32));
            let hidden = Cmr::from_byte_array([1; 32]);
            let al = N::assertl(&N::take(&u), hidden).unwrap();
            let ar = N::assertr(hidden, &N::drop_(&u)).unwrap();
            let disc =
                N::disconnect(&pair(&N::unit(&ctx), &N::unit(&ctx)), &Some(u.clone())).unwrap();
            let branches = pair(
                &comp(&pair(&N::injl(&N::unit(&ctx)), &N::unit(&ctx)), &al),
                &comp(&pair(&N::injr(&N::unit(&ctx)), &N::unit(&ctx)), &ar),
            );
            let top = pair(&pair(&add, &branches), &pair(&disc, &fail));

            let bit = N::witness(&ctx, Some(Value::u1(1)));
            let check = comp(&bit, &N::jet(&ctx, &jet::Core::Verify));
            let case = N::case(&N::drop_(&N::iden(&ctx)), &N::drop_(&u)).unwrap();
            let tail = pair(&comp(&pair(&N::injl(&u), &check), &case), &wit);

            comp(&pair(&top, &tail), &N::unit(&ctx))
                .finalize_unpruned()
                .unwrap()
        })
    }
}
