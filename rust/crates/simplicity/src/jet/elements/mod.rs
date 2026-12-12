// SPDX-License-Identifier: MIT OR Apache-2.0

#[cfg(test)]
mod tests;

use crate::merkle::cmr::Cmr;
use bitcoin::hashes::Hash as _;
use elements::{confidential, taproot::ControlBlock};
use simplicity_core::jets::{
    elements::*,
    tx::{HeaderView, OptHash},
};
use std::borrow::Borrow;

use super::{
    Elements, JetFailed, Run,
    transaction::{Tap, base_input},
};

/// An Elements environment with a shared transaction.
pub type ElementsTxEnv = ElementsEnv<std::sync::Arc<elements::Transaction>>;

/// An Elements UTXO
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct ElementsUtxo {
    /// The 'scriptpubkey' (hash of Simplicity program)
    pub script_pubkey: elements::Script,
    /// The explicit or confidential asset
    pub asset: confidential::Asset,
    /// The explict or confidential value
    pub value: confidential::Value,
}

impl From<elements::TxOut> for ElementsUtxo {
    fn from(txout: elements::TxOut) -> Self {
        ElementsUtxo {
            script_pubkey: txout.script_pubkey,
            asset: txout.asset,
            value: txout.value,
        }
    }
}

/// Environment for Elements Simplicity.
/// The order of `utxos` must match the order of inputs in `tx`.
#[derive(Debug)]
pub struct ElementsEnv<T: Borrow<elements::Transaction>> {
    c_tx_env: ElementsTxEnvView,
    tx: T,
    ix: u32,
    control_block: ControlBlock,
    annex: Option<Vec<u8>>,
    genesis_hash: elements::BlockHash,
}

impl<T: Borrow<elements::Transaction>> ElementsEnv<T> {
    /// Prepare the transaction. Invalid input counts, indices or control paths
    /// cause execution and spend verification to fail and digests to return zero.
    pub fn new(
        tx: T,
        utxos: Vec<ElementsUtxo>,
        ix: u32,
        script_cmr: Cmr,
        control_block: ControlBlock,
        annex: Option<Vec<u8>>,
        genesis_hash: elements::BlockHash,
    ) -> Self {
        let c_tx_env = ElementsTxEnvView::new(
            tx.borrow(),
            &utxos,
            ix,
            Tap::new(script_cmr, &control_block.serialize()),
            genesis_hash.to_byte_array(),
        );
        ElementsEnv {
            c_tx_env,
            tx,
            ix,
            control_block,
            annex,
            genesis_hash,
        }
    }

    /// Returns a reference to the control block of this [`ElementsEnv`].
    pub fn control_block(&self) -> &ControlBlock {
        &self.control_block
    }

    /// Returns the annex of this [`ElementsEnv`].
    pub fn annex(&self) -> Option<&Vec<u8>> {
        self.annex.as_ref()
    }

    /// Returns the genesis hash of this [`ElementsEnv`].
    pub fn genesis_hash(&self) -> elements::BlockHash {
        self.genesis_hash
    }
}

#[cfg(any(test, feature = "test-utils"))]
impl ElementsEnv<elements::Transaction> {
    /// Return a dummy Elements environment
    pub fn dummy() -> Self {
        Self::dummy_with(elements::LockTime::ZERO, elements::Sequence::MAX)
    }

    /// Return a dummy Elements environment with given locktime
    pub fn dummy_with(lock_time: elements::LockTime, sequence: elements::Sequence) -> Self {
        let ctrl_blk: [u8; 33] = [
            0xc0, 0xeb, 0x04, 0xb6, 0x8e, 0x9a, 0x26, 0xd1, 0x16, 0x04, 0x6c, 0x76, 0xe8, 0xff,
            0x47, 0x33, 0x2f, 0xb7, 0x1d, 0xda, 0x90, 0xff, 0x4b, 0xef, 0x53, 0x70, 0xf2, 0x52,
            0x26, 0xd3, 0xbc, 0x09, 0xfc,
        ];
        ElementsEnv::new(
            elements::Transaction {
                version: 2,
                lock_time,
                input: vec![elements::TxIn {
                    sequence,
                    ..Default::default()
                }],
                output: vec![],
            },
            vec![ElementsUtxo {
                script_pubkey: elements::Script::new(),
                asset: confidential::Asset::Null,
                value: confidential::Value::Null,
            }],
            0,
            Cmr::from_byte_array([0; 32]),
            ControlBlock::from_slice(&ctrl_blk).unwrap(),
            None,
            elements::BlockHash::GENESIS_PREVIOUS_BLOCK_HASH,
        )
    }
}

/// Immutable data backing the network jets. Scratch caches borrow this
/// storage for a single evaluation and never outlive it.
pub struct ElementsTxEnvView {
    tap: Tap,
    ix: Option<u32>,
    header: HeaderView,
    inputs: Vec<ElementsInputView>,
    outputs: Vec<ElementsOutputView>,
    // Offsets in outputs index only this vector. Neither is exposed separately.
    null_data: Vec<Datum>,
    genesis: [u8; 32],
}

fn conf(v: &impl elements::encode::Encodable) -> Confidential {
    match elements::encode::serialize(v).as_slice() {
        [0] => Confidential::None,
        [1, r @ ..] => Confidential::Explicit(r.try_into().expect("explicit hash")),
        [t, r @ ..] => Confidential::Blinded(t & 1 != 0, r.try_into().expect("compressed point")),
        _ => unreachable!("typed asset or nonce"),
    }
}

fn amount(v: confidential::Value) -> Amount {
    match v {
        confidential::Value::Null => Amount::None,
        confidential::Value::Explicit(n) => Amount::Explicit(n),
        confidential::Value::Confidential(c) => {
            let b = c.serialize();
            Amount::Blinded(b[0] & 1 != 0, b[1..].try_into().unwrap())
        }
    }
}

// Count pushes without hashing their payloads. A malformed suffix invalidates
// the whole script, so the output consumes no slots in that case.
fn datum_count(script: &[u8]) -> Option<usize> {
    let mut rest = script.strip_prefix(&[0x6a])?;
    let mut count = 0;
    while let Some((&op, tail)) = rest.split_first() {
        let (len, data) = match op {
            0..=0x4b => (op as usize, tail),
            0x4c..=0x4e => {
                let n = 1 << (op - 0x4c);
                let (prefix, data) = tail.split_at_checked(n)?;
                let mut len = [0; 4];
                len[..n].copy_from_slice(prefix);
                (u32::from_le_bytes(len) as usize, data)
            }
            0x4f..=0x60 => (0, tail),
            _ => return None,
        };
        rest = data.get(len..)?;
        count += 1;
    }
    Some(count)
}

#[test]
fn datum_storage_counts_instructions() {
    let mut script = vec![0x6a, 0x4e, 0, 0, 1, 0];
    script.resize(65536 + 6, 0);
    assert_eq!(datum_count(&script), Some(1));
    script.extend([0x4c, 0, 0x4d, 1, 0, 42, 0x50, 0x60, 0]);
    assert_eq!(datum_count(&script), Some(6));
    script.push(0x4c);
    assert_eq!(datum_count(&script), None);
}

impl ElementsTxEnvView {
    fn new(
        tx: &elements::Transaction,
        utxos: &[ElementsUtxo],
        ix: u32,
        tap: Tap,
        genesis: [u8; 32],
    ) -> Self {
        let ix = (tx.input.len() == utxos.len()).then_some(ix);
        let header = HeaderView {
            version: tx.version,
            lock_time: tx.lock_time.to_consensus_u32(),
            txid: tx.txid().to_byte_array(),
        };
        let inputs = tx
            .input
            .iter()
            .zip(utxos)
            .map(|(i, u)| {
                let (w, a) = (&i.witness, &i.asset_issuance);
                let stack = &w.script_witness;
                let payload = stack
                    .last()
                    .filter(|_| stack.len() >= 2)
                    .and_then(|v| v.strip_prefix(&[0x50]));
                let base = base_input(
                    i.previous_output.txid.to_byte_array(),
                    i.previous_output.vout,
                    i.sequence.to_consensus_u32(),
                    i.script_sig.as_bytes(),
                    u.script_pubkey.as_bytes(),
                    payload,
                );
                let pegin = i.pegin_data();
                prepare_input(
                    base,
                    OptHash {
                        present: pegin.is_some(),
                        digest: pegin
                            .map_or([0; 32], |p| p.genesis_hash.to_raw_hash().to_byte_array()),
                    },
                    conf(&u.asset),
                    amount(u.value),
                    &RawIssuance {
                        blinding_nonce: *a.asset_blinding_nonce.as_byte_array(),
                        asset_entropy: *a.asset_entropy.as_byte_array(),
                        amount: amount(a.amount),
                        inflation_keys: amount(a.inflation_keys),
                        amount_range_proof: &w.amount_rangeproof.to_vec(),
                        inflation_keys_range_proof: &w.inflation_keys_rangeproof.to_vec(),
                    },
                )
            })
            .collect();
        let mut null_data = vec![
            EMPTY_DATUM;
            tx.output
                .iter()
                .filter_map(|o| datum_count(o.script_pubkey.as_bytes()))
                .sum()
        ];
        let mut used = 0;
        let outputs = tx
            .output
            .iter()
            .map(|o| {
                prepare_output(
                    conf(&o.asset),
                    amount(o.value),
                    conf(&o.nonce),
                    o.script_pubkey.as_bytes(),
                    &o.witness.rangeproof.to_vec(),
                    &o.witness.surjection_proof.to_vec(),
                    &mut null_data,
                    &mut used,
                )
                .expect("precounted null-data instructions")
            })
            .collect();
        debug_assert_eq!(used, null_data.len());
        Self {
            header,
            inputs,
            outputs,
            null_data,
            genesis,
            tap,
            ix,
        }
    }

    fn with_run<R>(&self, f: impl FnOnce(Run<'_>) -> R) -> Result<R, JetFailed> {
        let ix = self.ix.ok_or(JetFailed)?;
        let tx = ElementsTxView {
            header: self.header,
            inputs: &self.inputs,
            outputs: &self.outputs,
            data: &self.null_data,
        };
        let mut fees = vec![EMPTY_FEE; self.outputs.len()];
        let cache = prepare_elements_cache(&tx, &mut fees).map_err(|_| JetFailed)?;
        let run = cache
            .run(&self.tap.view()?, self.genesis, ix)
            .map_err(|_| JetFailed)?;
        Ok(f(Run::Elements(&run)))
    }

    /// Returns the issuance digest, or all zeroes for an invalid environment.
    pub fn issuances_hash(&self) -> hashes::sha256::Hash {
        self.digest(Elements::IssuancesHash)
    }
}

transaction_view!(ElementsTxEnvView, Elements, ElementsEnv, elements);
