// SPDX-License-Identifier: MIT OR Apache-2.0

use std::sync::Arc;

use crate::jet::Elements;
use crate::jet::elements::{ElementsEnv, ElementsUtxo};
use crate::node::{ConstructNode, CoreConstructible as _};
use crate::types;
use crate::{BitMachine, Cmr, Value};
use elements::taproot::ControlBlock;
use elements::{
    AssetBlindingNonce, AssetEntropy, AssetId, AssetIssuance, BlockHash, OutPoint, PeginWitness,
    RangeProof, Sequence, SurjectionProof, Transaction, TxIn, TxInWitness, TxOut, TxOutWitness,
    Witness, confidential,
};

fn test_tx1(script_cmr: Cmr, lock_time: u32) -> ElementsEnv<Arc<Transaction>> {
    let asset: [u8; 32] = [
        0x23, 0x0f, 0x4f, 0x5d, 0x4b, 0x7c, 0x6f, 0xa8, 0x45, 0x80, 0x6e, 0xe4, 0xf6, 0x77, 0x13,
        0x45, 0x9e, 0x1b, 0x69, 0xe8, 0xe6, 0x0f, 0xce, 0xe2, 0xe4, 0x94, 0x0c, 0x7a, 0x0d, 0x5d,
        0xe1, 0xb2,
    ];
    let tx_id: [u8; 32] = [
        0xeb, 0x04, 0xb6, 0x8e, 0x9a, 0x26, 0xd1, 0x16, 0x04, 0x6c, 0x76, 0xe8, 0xff, 0x47, 0x33,
        0x2f, 0xb7, 0x1d, 0xda, 0x90, 0xff, 0x4b, 0xef, 0x53, 0x70, 0xf2, 0x52, 0x26, 0xd3, 0xbc,
        0x09, 0xfc,
    ];
    let ctrl_blk =
        hex::decode_to_vec("bf00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63")
            .unwrap();
    let asset = confidential::Asset::Explicit(AssetId::from_byte_array(asset));
    let tx = Transaction {
        version: 2,
        lock_time: elements::LockTime::from_consensus(lock_time),
        input: vec![TxIn {
            previous_output: OutPoint {
                txid: elements::Txid::from_byte_array(tx_id),
                vout: 0,
            },
            sequence: Sequence::ENABLE_LOCKTIME_NO_RBF,
            is_pegin: false,
            // perhaps make this an option in elements upstream?
            asset_issuance: AssetIssuance {
                asset_blinding_nonce: AssetBlindingNonce::NEW_ISSUANCE,
                asset_entropy: AssetEntropy::NEW_ISSUANCE,
                amount: confidential::Value::Null,
                inflation_keys: confidential::Value::Null,
            },
            script_sig: elements::Script::new(),
            witness: TxInWitness {
                amount_rangeproof: RangeProof::EMPTY,
                inflation_keys_rangeproof: RangeProof::EMPTY,
                script_witness: Witness::from(vec![ctrl_blk.to_vec()]),
                pegin_witness: PeginWitness::EMPTY,
            },
        }],
        output: vec![
            TxOut {
                asset,
                value: confidential::Value::Explicit(0x00000002540bd71c),
                nonce: confidential::Nonce::Null,
                script_pubkey: hex_script("1976a91448633e2c0ee9495dd3f9c43732c47f4702a362c888ac"),
                witness: TxOutWitness {
                    surjection_proof: SurjectionProof::EMPTY,
                    rangeproof: RangeProof::EMPTY,
                },
            },
            TxOut {
                asset,
                value: confidential::Value::Explicit(0x0000000000000ce4),
                nonce: confidential::Nonce::Null,
                script_pubkey: elements::Script::new(),
                witness: TxOutWitness {
                    surjection_proof: SurjectionProof::EMPTY,
                    rangeproof: RangeProof::EMPTY,
                },
            },
        ],
    };
    let utxo = ElementsUtxo {
        script_pubkey: elements::Script::new(),
        asset,
        value: confidential::Value::Explicit(0x00000002540be400),
    };
    let ctrl_block = ControlBlock::from_slice(&ctrl_blk).expect("ctrl block from slice");
    ElementsEnv::new(
        Arc::new(tx),
        vec![utxo],
        0,
        script_cmr,
        ctrl_block,
        None,
        BlockHash::from_byte_array(
            hex::decode_to_array(
                "0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206",
            )
            .unwrap(),
        ),
    )
}

#[test]
fn test_tx1_locktime() {
    let env = test_tx1(Cmr::from_byte_array([0; 32]), 100);
    types::Context::with_context(|ctx| {
        let prog = Arc::<ConstructNode>::jet(&ctx, &Elements::LockTime);
        assert_eq!(
            BitMachine::test_exec(prog, &env).expect("executing"),
            Value::u32(100),
        );
    });
}

fn hex_script(s: &str) -> elements::Script {
    let v = hex::decode_to_vec(s).unwrap();
    elements::Script::from(v)
}

/// Build a two-input environment for input 0, where input 1 has the given witness stack.
fn annex_test_env(witness_1: Vec<Vec<u8>>) -> ElementsEnv<Arc<Transaction>> {
    let asset = confidential::Asset::Explicit(AssetId::from_byte_array([0x23; 32]));
    let ctrl_blk = [0xc0; 33];
    let input = |vout: u32, witness: Vec<Vec<u8>>| TxIn {
        previous_output: OutPoint {
            txid: elements::Txid::from_byte_array([0xeb; 32]),
            vout,
        },
        sequence: Sequence::ENABLE_LOCKTIME_NO_RBF,
        is_pegin: false,
        asset_issuance: AssetIssuance {
            asset_blinding_nonce: AssetBlindingNonce::NEW_ISSUANCE,
            asset_entropy: AssetEntropy::NEW_ISSUANCE,
            amount: confidential::Value::Null,
            inflation_keys: confidential::Value::Null,
        },
        script_sig: elements::Script::new(),
        witness: TxInWitness {
            amount_rangeproof: RangeProof::EMPTY,
            inflation_keys_rangeproof: RangeProof::EMPTY,
            script_witness: Witness::from(witness),
            pegin_witness: PeginWitness::EMPTY,
        },
    };
    let tx = Transaction {
        version: 2,
        lock_time: elements::LockTime::ZERO,
        input: vec![
            input(0, vec![vec![0xaa], vec![0xbb], ctrl_blk.to_vec()]),
            input(1, witness_1),
        ],
        output: vec![TxOut {
            asset,
            value: confidential::Value::Explicit(1000),
            nonce: confidential::Nonce::Null,
            script_pubkey: elements::Script::new(),
            witness: TxOutWitness {
                surjection_proof: SurjectionProof::EMPTY,
                rangeproof: RangeProof::EMPTY,
            },
        }],
    };
    let utxo = ElementsUtxo {
        script_pubkey: elements::Script::new(),
        asset,
        value: confidential::Value::Explicit(1000),
    };
    ElementsEnv::new(
        Arc::new(tx),
        vec![utxo.clone(), utxo],
        0,
        Cmr::from_byte_array([0; 32]),
        ControlBlock::from_slice(&ctrl_blk).expect("ctrl block from slice"),
        None,
        BlockHash::GENESIS_PREVIOUS_BLOCK_HASH,
    )
}

#[test]
fn annex_requires_two_witness_items() {
    let exec = |jet: Elements, env: &ElementsEnv<Arc<Transaction>>| {
        types::Context::with_context(|ctx| {
            let prog = Arc::<ConstructNode>::jet(&ctx, &jet);
            BitMachine::test_exec(prog, env).expect("executing")
        })
    };

    // A taproot key-path signature which happens to start with 0x50.
    let mut sig = vec![0x50];
    sig.extend([0x11; 63]);

    let no_annex = annex_test_env(vec![]);
    let one_item = annex_test_env(vec![sig.clone()]);
    let two_items = annex_test_env(vec![vec![0x22], sig]);

    for jet in [Elements::InputAnnexesHash, Elements::SigAllHash] {
        let expected = exec(jet, &no_annex);
        // A single witness item is never an annex (BIP-341).
        assert_eq!(exec(jet, &one_item), expected, "{jet}");
        // With two or more items, a last item starting with 0x50 is an annex.
        assert_ne!(exec(jet, &two_items), expected, "{jet}");
    }
}

fn signed_vector() -> (Vec<u8>, Vec<u8>) {
    let program = hex::decode_to_vec(
        "d36900000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63470702c0e28d8810",
    )
    .unwrap();
    let witness=hex::decode_to_vec("00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63cb176adea9659b35a79d44c78b940b363d0d6b6356b9ac8bb1dd1fbe9ba36986").unwrap();
    (program, witness)
}

#[test]
fn truncated_naturals_keep_their_context() {
    use crate::{BitIter, CommitNode, DecodeError, RedeemNode, decode};
    let (program, witness) = signed_vector();
    let decode = |p: &[u8], w: &[u8]| {
        RedeemNode::decode::<_, _, Elements>(BitIter::from(p), BitIter::from(w))
    };
    let commitment = decode(&program, &witness)
        .unwrap()
        .unfinalize()
        .unwrap()
        .to_vec_without_witness();
    let check = |err: DecodeError| {
        assert!(matches!(
            err,
            DecodeError::Decode(decode::Error::Natural(_))
        ));
        assert_eq!(
            format!("{err:?}"),
            "Decode(Natural(EndOfStream(EarlyEndOfStreamError)))"
        );
    };
    for n in [0, 36, 37, 39] {
        check(decode(&program[..n], &witness).unwrap_err());
    }
    for n in [0, 36, 38, 40] {
        check(CommitNode::decode::<_, Elements>(BitIter::from(&commitment[..n])).unwrap_err());
    }
    for (code, wit) in [("af8040", &[0x80][..]), ("c90920749040", &[])] {
        let bytes = hex::decode_to_vec(code).unwrap();
        check(decode(&bytes[..0], wit).unwrap_err());
    }
    assert!(matches!(
        decode(&program[..1], &witness),
        Err(DecodeError::Decode(decode::Error::EndOfStream))
    ));
}

/// The signed checkSigHashAllTx1 vector from the pinned Elements tests.
#[test]
fn check_sig_hash_all_tx1() {
    use crate::{BitIter, RedeemNode, bit_machine::ExecutionError};

    let (program, witness) = signed_vector();
    let p = RedeemNode::decode::<_, _, Elements>(
        BitIter::from(program),
        BitIter::from(witness.clone()),
    )
    .unwrap();
    assert_eq!(
        p.cmr().to_string(),
        "f3cd4537d7ebb201732203195b30b549b8dc0c2c6257b3a0d53bedb08ea02874"
    );
    assert_eq!(
        p.amr().to_string(),
        "b1a514f785458fae8e900fef45e97fa6aa8276de181f0a9d448a10ad6c38034d"
    );
    assert_eq!(
        p.ihr().to_string(),
        "d3a5130df6abce0651eb717a6dd04222b75176519117ec5c07bb9edbac335e1b"
    );
    assert_eq!(p.bounds().cost, crate::Cost::from_milliweight(54361));
    let env = test_tx1(p.cmr(), 0);
    let tx = env.c_tx_env();
    assert_eq!(tx.leaf_version(), 0xbe);
    assert_eq!(
        tx.tx_hash().to_string(),
        "2663d8ac0313561c1784e7d657b5b342c5bc182534ed2829808b33b9b8751797"
    );
    assert_eq!(
        tx.tap_env_hash().to_string(),
        "4c439911c4a7a2e3fe91be4848a2c3511f84658af9ab41568805a8e7c6d177b3"
    );
    assert_eq!(
        tx.sighash_all().to_string(),
        "d6d5da7eeb97e9d8524b62393528eb97fb4ab83d3967a92d3b43d135c353e735"
    );
    env.verify_spend(&p, 0, 55).unwrap();
    assert!(matches!(
        env.verify_spend(&p, 0, 54),
        Err(crate::SpendError::ExecBudget)
    ));
    assert!(matches!(
        env.verify_spend(&p, 55, 55),
        Err(crate::SpendError::Overweight)
    ));
    assert!(matches!(
        ElementsEnv::dummy().verify_spend(&p, 0, 55),
        Err(crate::SpendError::ScriptCmrMismatch)
    ));
    assert!(matches!(
        test_tx1(p.cmr(), 1).verify_spend(&p, 0, 55),
        Err(crate::SpendError::Execution(ExecutionError::JetFailed(_)))
    ));
}

#[test]
fn verify_af8040_matches_only_its_network() {
    use crate::{BitIter, RedeemNode, bit_machine::ExecutionError, jet::Bitcoin};
    let decode = || BitIter::from(vec![0xaf, 0x80, 0x40]);
    let witness = || BitIter::from(vec![0x80]);
    let p = RedeemNode::decode::<_, _, Elements>(decode(), witness()).unwrap();
    assert_eq!(
        p.cmr().to_string(),
        "8f48edd03b38574898622bfde2ac6484f6bc5b5bbfc5d7c03ccc9858e66130ba"
    );
    assert_eq!(
        p.ihr().to_string(),
        "11ad6cc3ebe8b6710c3d6f4475ca31c9e265338195bc74371cf3fd91cb40f12c"
    );
    assert_eq!(p.bounds().cost, crate::Cost::from_milliweight(359));
    test_tx1(p.cmr(), 0).verify_spend(&p, 0, 1).unwrap();
    // The same code in another catalog must not be admitted using its prices.
    use simplicity_core::{admission, codec::Profile};
    let arena = crate::arena::Arena::spend::<Elements>(&p).unwrap();
    assert_eq!(
        admission::consensus_bounds_profile_into(
            Profile::Bitcoin,
            &arena.types,
            &arena.nodes,
            &arena.roots,
            usize::BITS,
            &mut vec![admission::HIDDEN_BOUNDS; arena.nodes.len()],
        ),
        Err(admission::AdmissionError::InvalidDag)
    );
    let other = RedeemNode::decode::<_, _, Bitcoin>(decode(), witness()).unwrap();
    assert_ne!(other.cmr(), p.cmr());
    assert!(matches!(
        test_tx1(other.cmr(), 0).verify_spend(&other, 0, 1),
        Err(crate::SpendError::Execution(
            ExecutionError::JetTypeMismatch
        ))
    ));
    BitMachine::for_program(&p)
        .unwrap()
        .exec(&p, &ElementsEnv::dummy())
        .unwrap();
}

#[test]
fn spend_with_shared_padded_products() {
    let p = types::Context::with_context(|ctx| {
        type N<'a> = Arc<ConstructNode<'a>>;
        let unit = N::unit(&ctx);
        let mut d = N::injl(&N::injl(&unit));
        for _ in 0..100 {
            d = N::pair(&unit, &d).unwrap();
        }
        for _ in 0..16 {
            let id = N::iden(&ctx);
            d = N::comp(&d, &N::pair(&id, &id).unwrap()).unwrap();
        }
        N::comp(&d, &N::unit(&ctx))
            .unwrap()
            .finalize_unpruned()
            .unwrap()
    });
    assert!(p.to_vec_with_witness().1.is_empty());
    test_tx1(p.cmr(), 0).verify_spend(&p, 0, 4_000_050).unwrap();
}

#[test]
fn tail_call_spend_uses_consensus_space() {
    use simplicity_core::{admission, codec::Profile};
    let p = types::Context::with_context(|ctx| {
        type N<'a> = Arc<ConstructNode<'a>>;
        let mut d = N::injl(&N::unit(&ctx));
        for _ in 0..20 {
            let id = N::iden(&ctx);
            d = N::comp(&d, &N::pair(&id, &id).unwrap()).unwrap();
        }
        let mut chain = N::unit(&ctx);
        let left = N::injl(&chain);
        for _ in 0..2100 {
            chain = N::comp(&left, &chain).unwrap();
        }
        N::comp(&N::injr(&d), &chain)
            .unwrap()
            .finalize_unpruned()
            .unwrap()
    });
    assert!(BitMachine::for_program(&p).is_err());
    let a = crate::arena::Arena::spend::<Elements>(&p).unwrap();
    let totals = admission::consensus_bounds_profile_into(
        Profile::Elements,
        &a.types,
        &a.nodes,
        &a.roots,
        usize::BITS,
        &mut vec![admission::HIDDEN_BOUNDS; a.nodes.len()],
    )
    .unwrap();
    assert_eq!((totals.cells, totals.frames), (2_097_154, 23));
    assert!((totals.cells as usize).div_ceil(8) <= 640 * 1024);
    let env: crate::jet::ElementsTxEnv = test_tx1(p.cmr(), 0);
    env.verify_spend(&p, 0, 4_000_050).unwrap();
}

#[test]
fn invalid_inputs_fail_closed() {
    use crate::bit_machine::ExecutionError;
    let p = types::Context::with_context(|ctx| {
        Arc::<ConstructNode>::unit(&ctx)
            .finalize_unpruned()
            .unwrap()
    });
    let base = ElementsEnv::dummy();
    let invalid = |count, ix, cb| {
        let env = ElementsEnv::new(
            base.tx(),
            vec![ElementsUtxo::from(TxOut::default()); count],
            ix,
            p.cmr(),
            cb,
            None,
            base.genesis_hash(),
        );
        assert!(env.c_tx_env().try_sighash_all().is_err());
        assert_eq!(env.c_tx_env().sighash_all().to_byte_array(), [0; 32]);
        assert_eq!(env.c_tx_env().issuances_hash().to_byte_array(), [0; 32]);
        assert!(matches!(
            env.verify_spend(&p, 0, 1),
            Err(crate::SpendError::InvalidEnvironment)
        ));
        assert!(matches!(
            BitMachine::for_program(&p).unwrap().exec(&p, &env),
            Err(ExecutionError::JetFailed(_))
        ));
    };
    for (count, ix) in [(0, 0), (2, 0), (1, 5)] {
        invalid(count, ix, base.control_block().clone());
    }
    #[cfg(feature = "serde")]
    {
        let hash = elements::taproot::TapNodeHash::from_byte_array([7; 32]);
        let mut cb = base.control_block().clone();
        cb.merkle_branch = serde_json::from_value(serde_json::json!(vec![hash; 129])).unwrap();
        assert_eq!(cb.merkle_branch.as_inner().len(), 129);
        let mut cache = crate::policy::sighash::SighashCache::new(base.tx());
        let prev = [TxOut::default()];
        let sighash = |cache: &mut crate::policy::sighash::SighashCache<&elements::Transaction>,
                       control| {
            cache.simplicity_spend_signature_hash(
                0,
                &elements::sighash::Prevouts::All(&prev),
                p.cmr(),
                control,
                base.genesis_hash(),
            )
        };
        assert!(sighash(&mut cache, base.control_block().clone()).is_ok());
        assert!(sighash(&mut cache, cb.clone()).is_err());
        invalid(1, 0, cb);
    }
}
