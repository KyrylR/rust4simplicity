// SPDX-License-Identifier: MIT OR Apache-2.0

use std::sync::Arc;

use crate::bit_machine::ExecutionError;
use crate::jet::Elements;
use crate::jet::elements::{ElementsEnv, ElementsUtxo};
use crate::node::{ConstructNode, CoreConstructible as _};
use crate::{BitIter, BitMachine, Cmr, CommitNode, DecodeError, RedeemNode, Value, decode, types};
use elements::taproot::ControlBlock;
use elements::{
    AssetId, BlockHash, OutPoint, Sequence, Transaction, TxIn, TxInWitness, TxOut, Witness,
    confidential,
};

fn h32(s: &str) -> [u8; 32] {
    hex::decode_to_array(s).unwrap()
}
fn hv(s: &str) -> Vec<u8> {
    hex::decode_to_vec(s).unwrap()
}

fn tx_in(txid: [u8; 32], vout: u32, witness: Vec<Vec<u8>>) -> TxIn {
    TxIn {
        previous_output: OutPoint {
            txid: elements::Txid::from_byte_array(txid),
            vout,
        },
        sequence: Sequence::ENABLE_LOCKTIME_NO_RBF,
        witness: TxInWitness {
            script_witness: Witness::from(witness),
            ..Default::default()
        },
        ..Default::default()
    }
}

fn tx_out(asset: confidential::Asset, value: u64, spk: elements::Script) -> TxOut {
    TxOut {
        asset,
        value: confidential::Value::Explicit(value),
        script_pubkey: spk,
        ..Default::default()
    }
}

fn test_tx1(script_cmr: Cmr, lock_time: u32) -> ElementsEnv<Arc<Transaction>> {
    let asset = confidential::Asset::Explicit(AssetId::from_byte_array(h32(
        "230f4f5d4b7c6fa845806ee4f67713459e1b69e8e60fcee2e4940c7a0d5de1b2",
    )));
    let tx_id = h32("eb04b68e9a26d116046c76e8ff47332fb71dda90ff4bef5370f25226d3bc09fc");
    let cb = hv("bf00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63");
    let spk = elements::Script::from(hv("1976a91448633e2c0ee9495dd3f9c43732c47f4702a362c888ac"));
    let tx = Transaction {
        version: 2,
        lock_time: elements::LockTime::from_consensus(lock_time),
        input: vec![tx_in(tx_id, 0, vec![cb.clone()])],
        output: vec![
            tx_out(asset, 0x0000_0002_540b_d71c, spk),
            tx_out(asset, 0x0ce4, elements::Script::new()),
        ],
    };
    let utxo = ElementsUtxo {
        script_pubkey: elements::Script::new(),
        asset,
        value: confidential::Value::Explicit(0x0000_0002_540b_e400),
    };
    let genesis = BlockHash::from_byte_array(h32(
        "0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206",
    ));
    ElementsEnv::new(
        Arc::new(tx),
        vec![utxo],
        0,
        script_cmr,
        ControlBlock::from_slice(&cb).unwrap(),
        None,
        genesis,
    )
}

#[test]
fn test_tx1_and_annex() {
    let env = test_tx1(Cmr::from_byte_array([0; 32]), 100);
    let exec = |jet: Elements, env: &ElementsEnv<Arc<Transaction>>| {
        types::Context::with_context(|ctx| {
            BitMachine::test_exec(Arc::<ConstructNode>::jet(&ctx, &jet), env).unwrap()
        })
    };
    assert_eq!(exec(Elements::LockTime, &env), Value::u32(100));

    let annex_env = |w1: Vec<Vec<u8>>| {
        let asset = confidential::Asset::Explicit(AssetId::from_byte_array([0x23; 32]));
        let cb = [0xc0; 33];
        let tx = Transaction {
            version: 2,
            lock_time: elements::LockTime::ZERO,
            input: vec![
                tx_in([0xeb; 32], 0, vec![vec![0xaa], vec![0xbb], cb.to_vec()]),
                tx_in([0xeb; 32], 1, w1),
            ],
            output: vec![tx_out(asset, 1000, elements::Script::new())],
        };
        let u = ElementsUtxo {
            script_pubkey: elements::Script::new(),
            asset,
            value: confidential::Value::Explicit(1000),
        };
        ElementsEnv::new(
            Arc::new(tx),
            vec![u.clone(), u],
            0,
            Cmr::from_byte_array([0; 32]),
            ControlBlock::from_slice(&cb).unwrap(),
            None,
            BlockHash::GENESIS_PREVIOUS_BLOCK_HASH,
        )
    };
    let mut sig = vec![0x50];
    sig.extend([0x11; 63]);
    let (no_annex, one, two) = (
        annex_env(vec![]),
        annex_env(vec![sig.clone()]),
        annex_env(vec![vec![0x22], sig]),
    );
    for jet in [Elements::InputAnnexesHash, Elements::SigAllHash] {
        let exp = exec(jet, &no_annex);
        assert_eq!(exec(jet, &one), exp, "{jet}");
        assert_ne!(exec(jet, &two), exp, "{jet}");
    }
}

#[test]
fn check_sig_hash_all_tx1_and_truncation() {
    let prog =
        hv("d36900000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63470702c0e28d8810");
    let wit = hv(
        "00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63cb176adea9659b35a79d44c78b940b363d0d6b6356b9ac8bb1dd1fbe9ba36986",
    );
    let dec = |p: &[u8], w: &[u8]| {
        RedeemNode::decode::<_, _, Elements>(BitIter::from(p), BitIter::from(w))
    };
    let p = dec(&prog, &wit).unwrap();
    let commit = p.unfinalize().unwrap().to_vec_without_witness();
    let check_nat = |err: DecodeError| {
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
        check_nat(dec(&prog[..n], &wit).unwrap_err());
    }
    for n in [0, 36, 38, 40] {
        check_nat(CommitNode::decode::<_, Elements>(BitIter::from(&commit[..n])).unwrap_err());
    }
    for w in [[0x80].as_slice(), &[]] {
        check_nat(dec(&[], w).unwrap_err());
    }
    assert!(matches!(
        dec(&prog[..1], &wit),
        Err(DecodeError::Decode(decode::Error::EndOfStream))
    ));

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

fn consensus_bounds(
    prog: &RedeemNode,
    profile: simplicity_core::codec::Profile,
) -> Result<simplicity_core::admission::Totals, simplicity_core::admission::AdmissionError> {
    use simplicity_core::admission;
    let a = crate::arena::Arena::spend::<Elements>(prog).unwrap();
    let mut scratch = vec![admission::HIDDEN_BOUNDS; a.nodes.len()];
    admission::consensus_bounds_profile_into(
        profile,
        &a.types,
        &a.nodes,
        &a.roots,
        usize::BITS,
        &mut scratch,
    )
}

#[test]
fn verify_af8040_cross_family_rejection() {
    use simplicity_core::{admission, codec::Profile};
    let (dec_b, wit_b) = (
        || BitIter::from(vec![0xaf, 0x80, 0x40]),
        || BitIter::from(vec![0x80]),
    );
    let p = RedeemNode::decode::<_, _, Elements>(dec_b(), wit_b()).unwrap();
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
    assert_eq!(
        consensus_bounds(&p, Profile::Bitcoin),
        Err(admission::AdmissionError::InvalidDag)
    );
    let other = RedeemNode::decode::<_, _, crate::jet::Bitcoin>(dec_b(), wit_b()).unwrap();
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
fn consensus_shared_products_and_tco_spends() {
    use simplicity_core::codec::Profile;
    type N<'a> = Arc<ConstructNode<'a>>;

    let shared = types::Context::with_context(|ctx| {
        let u = N::unit(&ctx);
        let mut d = N::injl(&N::injl(&u));
        for _ in 0..100 {
            d = N::pair(&u, &d).unwrap();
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
    assert!(shared.to_vec_with_witness().1.is_empty());
    test_tx1(shared.cmr(), 0)
        .verify_spend(&shared, 0, 4_000_050)
        .unwrap();

    let tco = types::Context::with_context(|ctx| {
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
    assert!(BitMachine::for_program(&tco).is_err());
    let totals = consensus_bounds(&tco, Profile::Elements).unwrap();
    assert_eq!((totals.cells, totals.frames), (2_097_154, 23));
    assert!((totals.cells as usize).div_ceil(8) <= 640 * 1024);
    let env: crate::jet::ElementsTxEnv = test_tx1(tco.cmr(), 0);
    env.verify_spend(&tco, 0, 4_000_050).unwrap();
}

#[test]
fn invalid_inputs_fail_closed() {
    let p = types::Context::with_context(|ctx| {
        Arc::<ConstructNode>::unit(&ctx)
            .finalize_unpruned()
            .unwrap()
    });
    let base = ElementsEnv::dummy();
    let invalid = |count, ix, cb| {
        let utxos = vec![ElementsUtxo::from(TxOut::default()); count];
        let env = ElementsEnv::new(base.tx(), utxos, ix, p.cmr(), cb, None, base.genesis_hash());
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
        let sh = |c: &mut crate::policy::sighash::SighashCache<&elements::Transaction>, ctrl| {
            c.simplicity_spend_signature_hash(
                0,
                &elements::sighash::Prevouts::All(&prev),
                p.cmr(),
                ctrl,
                base.genesis_hash(),
            )
        };
        assert!(sh(&mut cache, base.control_block().clone()).is_ok());
        assert!(sh(&mut cache, cb.clone()).is_err());
        invalid(1, 0, cb);
    }
}
