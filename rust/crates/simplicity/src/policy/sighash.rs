// SPDX-License-Identifier: MIT OR Apache-2.0

use std::borrow::Borrow;
use std::ops::Deref;

use elements::sighash::{self, Error, Prevouts, SchnorrSighashType};
use elements::taproot::{ControlBlock, TapLeafHash, TapSighashHash};
use elements::{BlockHash, Transaction, TxOut};
use hashes::sha256;

use crate::Cmr;
use crate::jet::elements::{ElementsEnv, ElementsUtxo};

/// Compute signature hashes for Taproot and Simplicity spends of one transaction.
pub struct SighashCache<T: Deref<Target = Transaction>> {
    tx: T,
    fallback: sighash::SighashCache<T>,
}

impl<T: Deref<Target = Transaction> + Clone> SighashCache<T> {
    pub fn new(tx: T) -> Self {
        Self {
            tx: tx.clone(),
            fallback: sighash::SighashCache::new(tx),
        }
    }

    pub fn taproot_key_spend_signature_hash<O: Borrow<TxOut>>(
        &mut self,
        input_index: usize,
        prevouts: &Prevouts<O>,
        sighash_type: SchnorrSighashType,
        genesis_hash: BlockHash,
    ) -> Result<TapSighashHash, Error> {
        self.fallback.taproot_key_spend_signature_hash(
            input_index,
            prevouts,
            sighash_type,
            genesis_hash,
        )
    }

    pub fn taproot_script_spend_signature_hash<S: Into<TapLeafHash>, O: Borrow<TxOut>>(
        &mut self,
        input_index: usize,
        prevouts: &Prevouts<O>,
        leaf_hash: S,
        sighash_type: SchnorrSighashType,
        genesis_hash: BlockHash,
    ) -> Result<TapSighashHash, Error> {
        self.fallback.taproot_script_spend_signature_hash(
            input_index,
            prevouts,
            leaf_hash,
            sighash_type,
            genesis_hash,
        )
    }

    /// Compute `sighash_all` using all previous outputs in transaction input order.
    pub fn simplicity_spend_signature_hash<O: Borrow<TxOut>>(
        &mut self,
        input_index: usize,
        prevouts: &Prevouts<O>,
        script_cmr: Cmr,
        control_block: ControlBlock,
        genesis_hash: BlockHash,
    ) -> Result<sha256::Hash, Error> {
        let outputs = match prevouts {
            Prevouts::All(outputs) if outputs.len() == self.tx.input.len() => *outputs,
            Prevouts::All(_) => return Err(Error::PrevoutsSize),
            Prevouts::One(..) => return Err(Error::PrevoutKind),
        };

        let ix = u32::try_from(input_index)
            .ok()
            .filter(|_| input_index < outputs.len())
            .ok_or(Error::IndexOutOfInputsBounds {
                index: input_index,
                inputs_size: outputs.len(),
            })?;

        let utxos = outputs
            .iter()
            .map(|output| {
                let output = output.borrow();
                ElementsUtxo {
                    script_pubkey: output.script_pubkey.clone(),
                    asset: output.asset,
                    value: output.value,
                }
            })
            .collect();

        ElementsEnv::new(
            &*self.tx,
            utxos,
            ix,
            script_cmr,
            control_block,
            None,
            genesis_hash,
        )
        .c_tx_env()
        .try_sighash_all()
        .map_err(|_| {
            Error::Encode(elements::encode::Error::ParseFailed(
                "invalid Simplicity spending environment",
            ))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simplicity_checks_prevout_kind_count_and_index() {
        let env = ElementsEnv::dummy();
        let mut cache = SighashCache::new(env.tx());
        let mut sighash = |index, prevouts: Prevouts<TxOut>| {
            cache.simplicity_spend_signature_hash(
                index,
                &prevouts,
                env.c_tx_env().script_cmr(),
                env.control_block().clone(),
                env.genesis_hash(),
            )
        };
        let outputs = [TxOut::default()];

        assert!(matches!(
            sighash(0, Prevouts::One(0, TxOut::default())),
            Err(Error::PrevoutKind)
        ));
        assert!(matches!(
            sighash(0, Prevouts::All(&[])),
            Err(Error::PrevoutsSize)
        ));
        assert!(matches!(
            sighash(1, Prevouts::All(&outputs)),
            Err(Error::IndexOutOfInputsBounds {
                index: 1,
                inputs_size: 1
            })
        ));
        assert!(sighash(0, Prevouts::All(&outputs)).is_ok());
    }
}
