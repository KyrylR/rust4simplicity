// SPDX-License-Identifier: MIT OR Apache-2.0

#[cfg(test)]
mod tests;

use bitcoin::hashes::Hash as _;
use bitcoin::taproot::ControlBlock;
use simplicity_core::jets::bitcoin::*;
use simplicity_core::jets::tx::HeaderView;
use simplicity_core::sha256::hash_bytes;

use super::transaction::{Tap, base_input};
use super::{Bitcoin, JetFailed, Run};
use crate::Cmr;

/// A Bitcoin transaction and the input being evaluated.
pub struct BitcoinEnv<T> {
    c_tx_env: BitcoinTxEnvView,
    tx: T,
    ix: u32,
}

impl<T: core::borrow::Borrow<bitcoin::Transaction>> BitcoinEnv<T> {
    /// Prepare the transaction with one UTXO per input in transaction order.
    ///
    /// Invalid counts, indices or control paths cause execution and spend verification to fail.
    /// In that case the infallible digest methods return all zeroes.
    pub fn new(
        tx: T,
        utxos: &[bitcoin::TxOut],
        ix: u32,
        script_cmr: Cmr,
        control_block: ControlBlock,
    ) -> Self {
        let tap = Tap::new(script_cmr, &control_block.serialize());
        let c_tx_env = BitcoinTxEnvView::new(tx.borrow(), utxos, ix, tap);
        Self { c_tx_env, tx, ix }
    }
}

/// Immutable transaction data borrowed by the jet cache for one evaluation.
pub struct BitcoinTxEnvView {
    tap: Tap,
    ix: Option<u32>,
    header: HeaderView,
    inputs: Vec<BitcoinInputView>,
    outputs: Vec<BitcoinOutputView>,
}

impl BitcoinTxEnvView {
    fn new(tx: &bitcoin::Transaction, utxos: &[bitcoin::TxOut], ix: u32, tap: Tap) -> Self {
        let ix = (tx.input.len() == utxos.len()).then_some(ix);
        let header = HeaderView {
            version: tx.version.0.cast_unsigned(),
            lock_time: tx.lock_time.to_consensus_u32(),
            txid: tx.compute_txid().to_byte_array(),
        };

        let inputs = tx
            .input
            .iter()
            .zip(utxos)
            .map(|(input, utxo)| input_view(input, utxo))
            .collect();
        let outputs = tx
            .output
            .iter()
            .map(|output| BitcoinOutputView {
                value: output.value.to_sat(),
                script_hash: hash_bytes(output.script_pubkey.as_bytes()),
            })
            .collect();

        Self {
            tap,
            ix,
            header,
            inputs,
            outputs,
        }
    }

    fn with_run<R>(&self, f: impl FnOnce(Run<'_>) -> R) -> Result<R, JetFailed> {
        let ix = self.ix.ok_or(JetFailed)?;

        let tx = BitcoinTxView {
            header: self.header,
            inputs: &self.inputs,
            outputs: &self.outputs,
        };
        let cache = prepare_bitcoin_cache(&tx);
        let run = cache.run(&self.tap.view()?, ix).map_err(|_| JetFailed)?;

        Ok(f(Run::Bitcoin(&run)))
    }
}

transaction_view!(BitcoinTxEnvView, Bitcoin, BitcoinEnv, bitcoin);

fn input_view(input: &bitcoin::TxIn, utxo: &bitcoin::TxOut) -> BitcoinInputView {
    let prevout = input.previous_output;
    let payload = input.witness.taproot_annex().map(|annex| &annex[1..]);

    BitcoinInputView {
        base: base_input(
            prevout.txid.to_byte_array(),
            prevout.vout,
            input.sequence.to_consensus_u32(),
            input.script_sig.as_bytes(),
            utxo.script_pubkey.as_bytes(),
            payload,
        ),
        value: utxo.value.to_sat(),
    }
}
