// SPDX-License-Identifier: MIT OR Apache-2.0

//! Transaction inputs, Taproot data and digest accessors shared by both chains.

use simplicity_core::jets::tx::{self, BaseInputView, Hash, OptHash, TapView};
use simplicity_core::sha256::hash_bytes;

use super::JetFailed;
use crate::Cmr;

pub(super) struct Tap {
    pub cmr: Cmr,
    pub leaf_version: u8,
    internal_key: Option<Hash>,
    path: Vec<Hash>,
}

impl Tap {
    pub fn new(cmr: Cmr, control: &[u8]) -> Self {
        // The control block has a 33-byte header followed by at most 128 sibling hashes.
        let depth = (control.len().saturating_sub(33) / 32).min(128);
        let mut path = vec![[0; 32]; depth];
        let (leaf_version, internal_key) = match tx::parse_control_block(control, &mut path) {
            Ok((version, key, _)) => (version, Some(key)),
            Err(_) => (0, None),
        };

        Self {
            cmr,
            leaf_version,
            internal_key,
            path,
        }
    }

    pub fn view(&self) -> Result<TapView<'_>, JetFailed> {
        Ok(TapView {
            script_cmr: self.cmr.to_byte_array(),
            leaf_version: self.leaf_version,
            internal_key: self.internal_key.ok_or(JetFailed)?,
            path: &self.path,
        })
    }
}

pub(super) fn optional_hash(hash: Option<Hash>) -> OptHash {
    OptHash {
        present: hash.is_some(),
        digest: hash.unwrap_or([0; 32]),
    }
}

pub(super) fn base_input(
    prev_txid: Hash,
    vout: u32,
    sequence: u32,
    script_sig: &[u8],
    spent_script: &[u8],
    annex_bytes: Option<&[u8]>,
) -> BaseInputView {
    BaseInputView {
        prev_txid,
        vout,
        sequence,
        script_sig_hash: hash_bytes(script_sig),
        spent_script_hash: hash_bytes(spent_script),
        annex_hash: optional_hash(annex_bytes.map(hash_bytes)),
    }
}

macro_rules! digest_methods {
    ($family:ident; $($method:ident => $jet:ident),* $(,)?) => {
        $(
            /// Return the digest or all zeroes for an invalid spending environment.
            pub fn $method(&self) -> hashes::sha256::Hash {
                self.digest($family::$jet)
            }
        )*
    };
}

macro_rules! transaction_view {
    ($view:ident, $family:ident, $env:ident, $chain:ident) => {
        impl $view {
            pub fn script_cmr(&self) -> crate::Cmr {
                self.tap.cmr
            }

            pub fn leaf_version(&self) -> u8 {
                self.tap.leaf_version
            }

            fn try_digest(
                &self,
                jet: $family,
            ) -> Result<hashes::sha256::Hash, crate::jet::JetFailed> {
                self.with_run(|run| {
                    let mut hash = [0; 32];
                    run.exec(jet.index(), &mut hash, 0, 0)?;
                    Ok(hashes::sha256::Hash::from_byte_array(hash))
                })?
            }

            fn digest(&self, jet: $family) -> hashes::sha256::Hash {
                self.try_digest(jet)
                    .unwrap_or_else(|_| hashes::sha256::Hash::from_byte_array([0; 32]))
            }

            /// Compute the signature digest or reject an invalid spending environment.
            pub fn try_sighash_all(&self) -> Result<hashes::sha256::Hash, crate::jet::JetFailed> {
                self.try_digest($family::SigAllHash)
            }

            digest_methods! {
                $family;
                sighash_all => SigAllHash,
                tx_hash => TxHash,
                inputs_hash => InputsHash,
                input_utxos_hash => InputUtxosHash,
                outputs_hash => OutputsHash,
                tap_env_hash => TapEnvHash,
                tapleaf_hash => TapleafHash,
                tappath_hash => TappathHash,
            }
        }

        impl std::fmt::Debug for $view {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.debug_struct(stringify!($view))
                    .field("script_cmr", &self.tap.cmr)
                    .field("ix", &self.ix)
                    .finish_non_exhaustive()
            }
        }

        impl<T: std::borrow::Borrow<$chain::Transaction>> crate::jet::JetEnvironment for $env<T> {
            type Jet = $family;
        }

        impl<T: std::borrow::Borrow<$chain::Transaction>> crate::jet::Environment for $env<T> {
            fn with_run<R>(
                &self,
                f: impl FnOnce(crate::jet::Run<'_>) -> R,
            ) -> Result<R, crate::jet::JetFailed> {
                self.c_tx_env().with_run(f)
            }
        }

        impl<T: std::borrow::Borrow<$chain::Transaction>> $env<T> {
            /// Returns the transaction of this environment.
            pub fn tx(&self) -> &$chain::Transaction {
                self.tx.borrow()
            }

            /// Returns the input index of this environment.
            pub fn ix(&self) -> u32 {
                self.ix
            }

            /// Access the prepared transaction data.
            pub fn c_tx_env(&self) -> &$view {
                &self.c_tx_env
            }

            /// Check the script commitment, admission, execution and branch coverage.
            /// Both cost limits use weight units.
            /// Set `min_cost` to zero to omit the lower bound.
            /// The caller must independently authenticate the Taproot control block.
            pub fn verify_spend(
                &self,
                program: &crate::RedeemNode,
                min_cost: u64,
                budget: u64,
            ) -> Result<(), crate::SpendError> {
                crate::BitMachine::verify(
                    program,
                    self,
                    self.c_tx_env().script_cmr(),
                    min_cost,
                    budget,
                )
            }
        }
    };
}
