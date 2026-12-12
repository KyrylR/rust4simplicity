// SPDX-License-Identifier: MIT OR Apache-2.0

#[cfg(test)]
mod tests;

use crate::Cmr;
use bitcoin::{hashes::Hash as _, taproot::ControlBlock};
use simplicity_core::{
    jets::{bitcoin::*, tx::HeaderView},
    sha256::hash_bytes,
};

use super::{
    Bitcoin, JetFailed, Run,
    transaction::{Tap, base_input},
};

/// Environment for Bitcoin Simplicity
pub struct BitcoinEnv<T> {
    c_tx_env: BitcoinTxEnvView,
    tx: T,
    ix: u32,
}

impl<T: core::borrow::Borrow<bitcoin::Transaction>> BitcoinEnv<T> {
    /// Prepare the transaction. Invalid input counts, indices or control paths
    /// cause execution and spend verification to fail and digests to return zero.
    pub fn new(
        tx: T,
        utxos: &[bitcoin::TxOut],
        ix: u32,
        script_cmr: Cmr,
        control_block: ControlBlock,
    ) -> Self {
        let c_tx_env = BitcoinTxEnvView::new(
            tx.borrow(),
            utxos,
            ix,
            Tap::new(script_cmr, &control_block.serialize()),
        );
        BitcoinEnv { c_tx_env, tx, ix }
    }
}

/// Immutable data backing the network jets. Scratch caches borrow this
/// storage for a single evaluation and never outlive it.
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
            .map(|(i, u)| BitcoinInputView {
                base: base_input(
                    i.previous_output.txid.to_byte_array(),
                    i.previous_output.vout,
                    i.sequence.to_consensus_u32(),
                    i.script_sig.as_bytes(),
                    u.script_pubkey.as_bytes(),
                    i.witness.taproot_annex().map(|v| &v[1..]),
                ),
                value: u.value.to_sat(),
            })
            .collect();
        let outputs = tx
            .output
            .iter()
            .map(|o| BitcoinOutputView {
                value: o.value.to_sat(),
                script_hash: hash_bytes(o.script_pubkey.as_bytes()),
            })
            .collect();
        Self {
            header,
            inputs,
            outputs,
            tap,
            ix,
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
