// SPDX-License-Identifier: MIT OR Apache-2.0

//! Translate shared, typed expressions to the flat storage used by the engine.

use crate::{
    BitCollector, RedeemNode, Tmr, Value,
    bit_machine::ExecutionError,
    dag::{DagLike, SharingTracker},
    jet,
    node::Inner,
    types::{CompleteBound, Final},
};
use simplicity_core::{analysis, codec::Profile, jets, node::*, types};
use std::collections::HashMap;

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
struct Types {
    rows: Vec<types::TyEntry>,
    indices: HashMap<Tmr, u32>,
}

impl Types {
    fn insert(&mut self, ty: &Final) -> u32 {
        let mut todo = vec![ty];
        while let Some(t) = todo.pop() {
            if self.indices.contains_key(&t.tmr()) {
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
            self.indices.insert(t.tmr(), self.rows.len() as u32);
            self.rows.push(row);
        }
        self.indices[&ty.tmr()]
    }
}

// The per-value consensus limit and the shared arena's 32-bit bit offset
// are separate bounds. A spend may contain several wide witnesses.
pub(crate) fn add_witness_width(total: u32, width: usize) -> Option<u32> {
    let width = u32::try_from(width).ok()?;
    if width > simplicity_core::codec::MAX_WITNESS_CELLS {
        return None;
    }
    total.checked_add(width)
}

#[cfg(feature = "bitcoin")]
pub(crate) fn scratch<T: Clone>(item: T, len: usize) -> Result<Vec<T>, crate::SpendError> {
    let mut buf = Vec::new();
    buf.try_reserve_exact(len)
        .map_err(|_| crate::SpendError::ExecMemory)?;
    buf.resize(len, item);
    Ok(buf)
}

pub(crate) fn check_sharing(ids: &[[u8; 32]]) -> Result<(), crate::decode::Error> {
    let n = ids.len();
    simplicity_core::infer::check_maximal_sharing_into(ids, &mut vec![0; n], &mut vec![0; n])
        .map_err(|_| crate::decode::Error::SharingNotMaximal)
}

#[derive(Default)]
pub(crate) struct Arena<'a> {
    pub types: Vec<types::TyEntry>,
    pub nodes: Vec<Node>,
    pub roots: Vec<NodeRoots>,
    pub source: Vec<&'a RedeemNode>,
    pub bits: Vec<u8>,
    pub words: Vec<u8>,
}

pub(crate) fn append(bits: &mut Vec<u8>, value: &Value) -> Result<u32, ExecutionError> {
    let off = bits
        .len()
        .checked_mul(8)
        .and_then(|i| u32::try_from(i).ok())
        .ok_or(crate::bit_machine::INVALID)?;
    bits.extend(value.iter_padded().collect_bits().0);
    Ok(off)
}

fn node_roots(p: &RedeemNode) -> NodeRoots {
    NodeRoots {
        cmr: p.cmr().to_byte_array(),
        imr: p.imr().to_byte_array(),
        ihr: p.ihr().to_byte_array(),
        amr: p.amr().to_byte_array(),
    }
}

impl<'a> Arena<'a> {
    pub fn new<J: jet::Jet>(
        program: &'a RedeemNode,
        sharing: impl SharingTracker<&'a RedeemNode>,
    ) -> Result<Self, ExecutionError> {
        let mut types = Types::default();
        let mut a = Self::default();
        for item in program.post_order_iter_with_tracker(sharing) {
            let p = item.node;
            let mut n = Node {
                left: item.left_index.unwrap_or(0) as u32,
                right: item.right_index.unwrap_or(0) as u32,
                src_ty: types.insert(&p.arrow().source),
                tgt_ty: types.insert(&p.arrow().target),
                ..BLANK_NODE
            };
            n.op = match p.inner() {
                Inner::Iden => OP_IDEN,
                Inner::Unit => OP_UNIT,
                Inner::InjL(_) => OP_INJL,
                Inner::InjR(_) => OP_INJR,
                Inner::Take(_) => OP_TAKE,
                Inner::Drop(_) => OP_DROP,
                Inner::Comp(..) => OP_COMP,
                Inner::Case(..) => OP_CASE,
                Inner::AssertL(..) => OP_ASSERTL,
                Inner::AssertR(..) => {
                    n.right = std::mem::take(&mut n.left);
                    OP_ASSERTR
                }
                Inner::Pair(..) => OP_PAIR,
                Inner::Disconnect(..) => OP_DISCONNECT,
                Inner::Fail(_) => OP_FAIL,
                Inner::Word(word) => {
                    n.left = append(&mut a.words, word.as_value())?;
                    n.aux0 = word.n() as u32;
                    OP_WORD
                }
                Inner::Witness(v) => {
                    n.left = append(&mut a.bits, v)?;
                    n.right = v.padded_len() as u32;
                    OP_WITNESS
                }
                Inner::Jet(j) => {
                    if !j.as_any().is::<J>() {
                        return Err(ExecutionError::JetTypeMismatch);
                    }
                    n.aux0 = jet::identify(j.as_ref())?.1;
                    OP_JET
                }
            };
            a.nodes.push(n);
            a.roots.push(node_roots(p));
            a.source.push(p);
        }
        a.types = types.rows;
        Ok(a)
    }

    /// Re-infer the wire program at the spend boundary so core checks roots and principal types.
    #[cfg(feature = "bitcoin")]
    pub fn spend<J: jet::Jet>(program: &'a RedeemNode) -> Result<Self, crate::SpendError> {
        use crate::SpendError::InvalidProgram;
        use simplicity_core::{codec, infer};
        let wire = crate::encode::Wire::from_program(program).map_err(|_| InvalidProgram)?;
        let n = wire.rows.len();
        if n > codec::DAG_LEN_MAX as usize {
            return Err(InvalidProgram);
        }
        let mut source = Vec::new();
        source
            .try_reserve_exact(n)
            .map_err(|_| crate::SpendError::ExecMemory)?;
        let mut witness_width = 0;
        for item in program.post_order_iter::<crate::dag::MaxSharing<_>>() {
            let p = item.node;
            match p.inner() {
                Inner::Jet(j) if !j.as_any().is::<J>() => {
                    return Err(crate::SpendError::Execution(
                        ExecutionError::JetTypeMismatch,
                    ));
                }
                Inner::Witness(v) => {
                    witness_width = add_witness_width(witness_width, v.padded_len())
                        .ok_or(crate::SpendError::ExecMemory)?;
                }
                _ => {}
            }
            source.push(p);
        }
        let witnesses = source.iter().filter_map(|p| match p.inner() {
            Inner::Witness(v) => Some(v),
            _ => None,
        });
        let mut compact = Vec::new();
        let compact_width: usize = witnesses.clone().map(Value::compact_len).sum();
        compact
            .try_reserve_exact(compact_width.div_ceil(8))
            .map_err(|_| crate::SpendError::ExecMemory)?;
        let mut writer = crate::BitWriter::new(&mut compact);
        crate::encode::encode_witness(witnesses, &mut writer)
            .and_then(|_| writer.flush_all())
            .map_err(|_| InvalidProgram)?;
        let catalog: &[[u8; 32]] = match jet::profile::<J>() {
            Profile::Core(_) => &jets::core::CORE_JET_CMRS,
            Profile::Bitcoin => &jets::bitcoin::BITCOIN_JET_CMRS,
            Profile::Elements => &jets::elements::ELEMENTS_JET_CMRS,
        };
        let v = infer::PREDEFINED as usize + 6 * n;
        let zero = NodeRoots {
            cmr: [0; 32],
            imr: [0; 32],
            ihr: [0; 32],
            amr: [0; 32],
        };
        let (mut types, mut nodes, mut roots, mut bits) = (
            scratch(types::ty_unit_entry(), v + 1)?,
            scratch(BLANK_NODE, n)?,
            scratch(zero, n)?,
            scratch(0, witness_width.div_ceil(8) as usize)?,
        );
        let sizes = infer::infer_and_build_arena(
            &wire.rows,
            n as u32,
            &wire.hidden,
            &wire.data,
            &compact,
            codec::Mode::Redeem,
            catalog,
            &mut scratch(infer::EMPTY_VAR, v)?,
            &mut scratch(0, 2 * v + 2)?,
            &mut scratch(infer::EMPTY_BRANCH, v)?,
            &mut scratch(0, n)?,
            &mut types,
            &mut scratch([0; 32], v + 1)?,
            &mut nodes,
            &mut roots,
            &mut bits,
        )
        .map_err(|_| InvalidProgram)?;
        types.truncate(sizes.types);
        nodes.truncate(sizes.nodes);
        roots.truncate(sizes.nodes);
        if source.len() != sizes.nodes
            || source.iter().zip(&roots).any(|(p, r)| *r != node_roots(p))
        {
            return Err(InvalidProgram);
        }
        Ok(Self {
            types,
            nodes,
            roots,
            source,
            bits,
            words: wire.data,
        })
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
        .map_err(|_| crate::bit_machine::INVALID)?;
        bounds.pop().ok_or(crate::bit_machine::INVALID)
    }
}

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
