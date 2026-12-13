// SPDX-License-Identifier: MIT OR Apache-2.0

#[cfg(test)]
mod tests;

use std::borrow::Borrow;

use bitcoin::hashes::Hash as _;
use elements::confidential;
use elements::taproot::ControlBlock;
use simplicity_core::jets::elements::*;
use simplicity_core::jets::tx::HeaderView;

use super::transaction::{Tap, base_input, optional_hash};
use super::{Elements, JetFailed, Run};
use crate::Cmr;

/// An Elements environment with a shared transaction.
pub type ElementsTxEnv = ElementsEnv<std::sync::Arc<elements::Transaction>>;

/// The fields of a spent Elements output needed by the jets.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct ElementsUtxo {
    /// The locking script of the spent output.
    pub script_pubkey: elements::Script,
    /// The explicit or confidential asset.
    pub asset: confidential::Asset,
    /// The explicit or confidential value.
    pub value: confidential::Value,
}

impl From<elements::TxOut> for ElementsUtxo {
    fn from(txout: elements::TxOut) -> Self {
        Self {
            script_pubkey: txout.script_pubkey,
            asset: txout.asset,
            value: txout.value,
        }
    }
}

/// An Elements transaction and the input being evaluated.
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
    /// Prepare the transaction with one UTXO per input in transaction order.
    ///
    /// Invalid counts, indices or control paths cause execution and spend verification to fail.
    /// In that case the infallible digest methods return all zeroes.
    pub fn new(
        tx: T,
        utxos: Vec<ElementsUtxo>,
        ix: u32,
        script_cmr: Cmr,
        control_block: ControlBlock,
        annex: Option<Vec<u8>>,
        genesis_hash: elements::BlockHash,
    ) -> Self {
        let tap = Tap::new(script_cmr, &control_block.serialize());
        let c_tx_env =
            ElementsTxEnvView::new(tx.borrow(), &utxos, ix, tap, genesis_hash.to_byte_array());

        Self {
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
    /// Return a single-input Elements environment for tests.
    pub fn dummy() -> Self {
        Self::dummy_with(elements::LockTime::ZERO, elements::Sequence::MAX)
    }

    /// Set the locktime and input sequence of the test transaction.
    pub fn dummy_with(lock_time: elements::LockTime, sequence: elements::Sequence) -> Self {
        let ctrl_blk: [u8; 33] = [
            0xc0, 0xeb, 0x04, 0xb6, 0x8e, 0x9a, 0x26, 0xd1, 0x16, 0x04, 0x6c, 0x76, 0xe8, 0xff,
            0x47, 0x33, 0x2f, 0xb7, 0x1d, 0xda, 0x90, 0xff, 0x4b, 0xef, 0x53, 0x70, 0xf2, 0x52,
            0x26, 0xd3, 0xbc, 0x09, 0xfc,
        ];

        Self::new(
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

/// Immutable transaction data borrowed by the jet cache for one evaluation.
pub struct ElementsTxEnvView {
    tap: Tap,
    ix: Option<u32>,
    header: HeaderView,
    inputs: Vec<ElementsInputView>,
    outputs: Vec<ElementsOutputView>,
    // Each output stores offsets into this vector.
    null_data: Vec<Datum>,
    genesis: [u8; 32],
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
            .map(|(input, utxo)| input_view(input, utxo))
            .collect();

        let slots = tx
            .output
            .iter()
            .filter_map(|output| datum_count(output.script_pubkey.as_bytes()))
            .sum();
        let mut null_data = vec![EMPTY_DATUM; slots];
        let mut used = 0;

        let outputs = tx
            .output
            .iter()
            .map(|output| {
                prepare_output(
                    confidential_field(&output.asset),
                    amount(output.value),
                    confidential_field(&output.nonce),
                    output.script_pubkey.as_bytes(),
                    &output.witness.rangeproof.to_vec(),
                    &output.witness.surjection_proof.to_vec(),
                    &mut null_data,
                    &mut used,
                )
                .expect("precounted null-data instructions")
            })
            .collect();

        debug_assert_eq!(used, null_data.len());
        Self {
            tap,
            ix,
            header,
            inputs,
            outputs,
            null_data,
            genesis,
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

    /// Return the issuance digest or all zeroes for an invalid environment.
    pub fn issuances_hash(&self) -> hashes::sha256::Hash {
        self.digest(Elements::IssuancesHash)
    }
}

transaction_view!(ElementsTxEnvView, Elements, ElementsEnv, elements);

fn confidential_field(value: &impl elements::encode::Encodable) -> Confidential {
    match elements::encode::serialize(value).as_slice() {
        [0] => Confidential::None,
        [1, r @ ..] => Confidential::Explicit(r.try_into().expect("explicit hash")),
        [t, r @ ..] => Confidential::Blinded(t & 1 != 0, r.try_into().expect("compressed point")),
        _ => unreachable!("typed asset or nonce"),
    }
}

fn amount(value: confidential::Value) -> Amount {
    match value {
        confidential::Value::Null => Amount::None,
        confidential::Value::Explicit(n) => Amount::Explicit(n),
        confidential::Value::Confidential(c) => {
            let b = c.serialize();
            Amount::Blinded(b[0] & 1 != 0, b[1..].try_into().unwrap())
        }
    }
}

// Count pushes without hashing their payloads.
// A malformed suffix invalidates the whole script, so the output consumes no slots.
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

fn input_view(input: &elements::TxIn, utxo: &ElementsUtxo) -> ElementsInputView {
    let witness = &input.witness;
    let issuance = &input.asset_issuance;
    let stack = &witness.script_witness;
    let payload = stack
        .last()
        .filter(|_| stack.len() >= 2)
        .and_then(|annex| annex.strip_prefix(&[0x50]));

    let prevout = input.previous_output;
    let base = base_input(
        prevout.txid.to_byte_array(),
        prevout.vout,
        input.sequence.to_consensus_u32(),
        input.script_sig.as_bytes(),
        utxo.script_pubkey.as_bytes(),
        payload,
    );

    let pegin = input
        .pegin_data()
        .map(|p| p.genesis_hash.to_raw_hash().to_byte_array());

    prepare_input(
        base,
        optional_hash(pegin),
        confidential_field(&utxo.asset),
        amount(utxo.value),
        &RawIssuance {
            blinding_nonce: *issuance.asset_blinding_nonce.as_byte_array(),
            asset_entropy: *issuance.asset_entropy.as_byte_array(),
            amount: amount(issuance.amount),
            inflation_keys: amount(issuance.inflation_keys),
            amount_range_proof: &witness.amount_rangeproof.to_vec(),
            inflation_keys_range_proof: &witness.inflation_keys_rangeproof.to_vec(),
        },
    )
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
