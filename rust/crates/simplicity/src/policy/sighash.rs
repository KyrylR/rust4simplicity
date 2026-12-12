// SPDX-License-Identifier: MIT OR Apache-2.0

use std::borrow::Borrow;
use std::ops::Deref;

use elements::sighash::{Error, Prevouts, SchnorrSighashType};
use elements::taproot::{ControlBlock, TapLeafHash, TapSighashHash};
use elements::{BlockHash, Transaction, TxOut};
use hashes::sha256;

use crate::Cmr;
use crate::jet::elements::{ElementsEnv, ElementsUtxo};

pub struct SighashCache<T: Deref<Target = Transaction>> {
    tx: T,
    fallback: elements::sighash::SighashCache<T>,
}

impl<T: Deref<Target = Transaction> + Clone> SighashCache<T> {
    pub fn new(tx: T) -> Self {
        Self {
            tx: tx.clone(),
            fallback: elements::sighash::SighashCache::new(tx),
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

    pub fn simplicity_spend_signature_hash<O: Borrow<TxOut>>(
        &mut self,
        input_index: usize,
        prevouts: &Prevouts<O>,
        script_cmr: Cmr,
        control_block: ControlBlock,
        genesis_hash: BlockHash,
    ) -> Result<sha256::Hash, Error> {
        let Prevouts::All(all) = prevouts else {
            return Err(Error::PrevoutKind);
        };
        if all.len() != self.tx.input.len() {
            return Err(Error::PrevoutsSize);
        }
        let Some(ix) = u32::try_from(input_index)
            .ok()
            .filter(|_| input_index < all.len())
        else {
            return Err(Error::IndexOutOfInputsBounds {
                index: input_index,
                inputs_size: all.len(),
            });
        };
        let utxos = all
            .iter()
            .map(|o| ElementsUtxo::from(o.borrow().clone()))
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
