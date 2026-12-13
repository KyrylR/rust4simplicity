// SPDX-License-Identifier: MIT OR Apache-2.0

use std::sync::Arc;

use bitcoin::absolute::LockTime;
use bitcoin::hashes::{Hash as _, sha256};
use bitcoin::key::Parity;
use bitcoin::taproot::{ControlBlock, LeafVersion, TapNodeHash};
use bitcoin::transaction::Version;
use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Txid, Witness};

use crate::bit_machine::ExecutionError;
use crate::jet::{Bitcoin, BitcoinEnv};
use crate::node::{ConstructNode, CoreConstructible as _};
use crate::types::{self, Final};
use crate::{BitIter, BitMachine, Cmr, Cost, RedeemNode, SpendError, Value};

type Env<'a> = BitcoinEnv<&'a Transaction>;

fn bytes32(start: u8) -> [u8; 32] {
    core::array::from_fn(|i| start + i as u8)
}

struct Fixture {
    tx: Transaction,
    utxos: Vec<TxOut>,
    ix: u32,
    cmr: Cmr,
    control_block: ControlBlock,
}

impl Fixture {
    fn new() -> Self {
        let txin = |txid, vout, sequence| TxIn {
            previous_output: OutPoint::new(Txid::from_byte_array(bytes32(txid)), vout),
            sequence,
            ..TxIn::default()
        };
        let txout = |sat, spk: &[u8]| TxOut {
            value: Amount::from_sat(sat),
            script_pubkey: ScriptBuf::from(spk.to_vec()),
        };
        Self {
            tx: Transaction {
                version: Version(4),
                lock_time: LockTime::from_consensus(700_000),
                input: vec![
                    txin(0x10, 2, Sequence::ENABLE_LOCKTIME_NO_RBF),
                    txin(0x20, 0, Sequence::MAX),
                    txin(0x30, 1, Sequence::ENABLE_RBF_NO_LOCKTIME),
                ],
                output: vec![txout(25_000, &[0x6a]), txout(34_000, &[0x6a; 2])],
            },
            utxos: vec![
                txout(30_000, &[0x51]),
                txout(10_000, &[0x52; 2]),
                txout(20_000, &[0x53; 3]),
            ],
            ix: 1,
            cmr: Cmr::from_byte_array(bytes32(0xc0)),
            control_block: ControlBlock {
                leaf_version: LeafVersion::from_consensus(0xbe).unwrap(),
                output_key_parity: Parity::Odd,
                internal_key: "50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0"
                    .parse()
                    .unwrap(),
                merkle_branch: [bytes32(0x70), bytes32(0x90)]
                    .map(TapNodeHash::from_byte_array)
                    .into(),
            },
        }
    }

    fn env(&self) -> Env<'_> {
        BitcoinEnv::new(
            &self.tx,
            &self.utxos,
            self.ix,
            self.cmr,
            self.control_block.clone(),
        )
    }
}

fn run_jet(jet: Bitcoin, input: &Value, env: &Env) -> Result<Value, ExecutionError> {
    types::Context::with_context(|ctx| {
        let input = Arc::<ConstructNode>::scribe(&ctx, input);
        let jet = Arc::<ConstructNode>::jet(&ctx, &jet);
        BitMachine::test_exec(Arc::comp(&input, &jet).unwrap(), env)
    })
}

#[test]
fn bitcoin_environment_and_hashes() {
    let fixture = Fixture::new();
    let env = fixture.env();
    let txid = fixture.tx.compute_txid().to_byte_array();
    let h = |s| Value::u256(hex::decode_to_array(s).unwrap());
    for (jet, exp) in [
        (Bitcoin::Version, Value::u32(4)),
        (Bitcoin::LockTime, Value::u32(700_000)),
        (Bitcoin::NumInputs, Value::u32(3)),
        (Bitcoin::NumOutputs, Value::u32(2)),
        (Bitcoin::CurrentIndex, Value::u32(1)),
        (Bitcoin::CurrentValue, Value::u64(10_000)),
        (Bitcoin::ScriptCMR, Value::u256(bytes32(0xc0))),
        (Bitcoin::TransactionId, Value::u256(txid)),
        (
            Bitcoin::TxHash,
            h("1032104862fdcc0a976cad6da0fbb47ddd67930a1f83cc7d69a4d5cf6addea69"),
        ),
        (
            Bitcoin::TapEnvHash,
            h("c744c712ef26db826c3904d7471bf4d5d1a53fdf7c663a9a5e4d681026f6c06f"),
        ),
        (
            Bitcoin::SigAllHash,
            h("c65d5cff65c29c1417783930350af2045e0ec92d6dfa7f0ff02a4826453c7c8b"),
        ),
    ] {
        assert_eq!(run_jet(jet, &Value::unit(), &env).unwrap(), exp, "{jet:?}");
    }
    for (jet, sats) in [
        (Bitcoin::InputValue, [30_000, 10_000, 20_000].as_slice()),
        (Bitcoin::OutputValue, [25_000, 34_000].as_slice()),
    ] {
        let expected = sats
            .iter()
            .map(|&sats| Value::some(Value::u64(sats)))
            .chain([Value::none(Final::u64())]);
        for (i, exp) in expected.enumerate() {
            assert_eq!(
                run_jet(jet, &Value::u32(i as u32), &env).unwrap(),
                exp,
                "{jet:?} {i}"
            );
        }
    }
}

#[test]
fn check_locks() {
    for (lt, all_final, h, t) in [
        (5, false, 5, 0),
        (5, true, 0, 0),
        (499_999_999, false, 499_999_999, 0),
        (500_000_000, false, 0, 500_000_000),
        (500_000_000, true, 0, 0),
    ] {
        let mut f = Fixture::new();
        f.tx.lock_time = LockTime::from_consensus(lt);
        if all_final {
            for input in &mut f.tx.input {
                input.sequence = Sequence::MAX;
            }
        }
        let env = f.env();
        assert_eq!(
            run_jet(Bitcoin::LockTime, &Value::unit(), &env).unwrap(),
            Value::u32(lt)
        );
        for (jet, lim) in [(Bitcoin::CheckLockHeight, h), (Bitcoin::CheckLockTime, t)] {
            let ok = |x| run_jet(jet, &Value::u32(x), &env).is_ok();
            assert!(ok(0) && ok(lim) && !ok(lim + 1), "{jet:?} {lt} {all_final}");
        }
    }
}

#[test]
fn annex_hashes() {
    let annex_hash = |payload: Option<&[u8]>| match payload {
        Some(b) => Value::some(Value::u256(sha256::Hash::hash(b).to_byte_array())),
        None => Value::none(Final::u256()),
    };
    for (wit, annex) in [
        (&[][..], None),
        (&[&[0x50, 0xaa][..]], None),
        (&[&[0x01], &[0x51, 0xaa]], None),
        (&[&[0x01], &[]], None),
        (&[&[0x50, 0xaa], &[0x01]], None),
        (&[&[0x01], &[0x50, 0xaa]], Some(&[0xaa][..])),
        (&[&[0x01], &[0x02], &[0x50, 0xaa]], Some(&[0xaa])),
        (&[&[0x01], &[0x50]], Some(&[])),
    ] {
        let mut f = Fixture::new();
        f.tx.input[0].witness = Witness::from_slice(&[vec![0x01], vec![0x50, 0xcc]]);
        f.tx.input[1].witness = Witness::from_slice(wit);
        let env = f.env();
        assert_eq!(
            run_jet(Bitcoin::CurrentAnnexHash, &Value::unit(), &env).unwrap(),
            annex_hash(annex)
        );
        for (i, a) in [Some([0xcc].as_slice()), annex, None]
            .into_iter()
            .enumerate()
        {
            assert_eq!(
                run_jet(Bitcoin::InputAnnexHash, &Value::u32(i as u32), &env).unwrap(),
                Value::some(annex_hash(a))
            );
        }
    }
}

#[test]
fn bitcoin_spend_callbacks() {
    let mut fixture = Fixture::new();
    let dec = |w: u8| {
        RedeemNode::decode::<_, _, Bitcoin>(
            BitIter::from(vec![0xaf, 0x80, 0x40]),
            BitIter::from(vec![w]),
        )
        .unwrap()
    };
    let (p, bad) = (dec(0x80), dec(0));
    assert_eq!(p.bounds().cost, Cost::from_milliweight(346));
    assert!(matches!(
        fixture.env().verify_spend(&p, 0, 1),
        Err(SpendError::ScriptCmrMismatch)
    ));
    fixture.cmr = p.cmr();
    let env = fixture.env();
    assert_eq!(env.c_tx_env().leaf_version(), 0xbe);
    env.verify_spend(&p, 0, 1).unwrap();
    assert!(matches!(
        env.verify_spend(&p, 0, 0),
        Err(SpendError::ExecBudget)
    ));
    assert!(matches!(
        env.verify_spend(&bad, 0, 1),
        Err(SpendError::Execution(ExecutionError::JetFailed(_)))
    ));
}

#[test]
fn invalid_inputs_fail_closed() {
    let unit = types::Context::with_context(|ctx| {
        Arc::<ConstructNode>::unit(&ctx)
            .finalize_unpruned()
            .unwrap()
    });
    for (count, ix) in [(2, 0), (4, 0), (3, 3)] {
        let mut f = Fixture::new();
        (f.cmr, f.ix) = (unit.cmr(), ix);
        f.utxos.resize(count, f.utxos[0].clone());
        let env = f.env();
        assert!(env.c_tx_env().try_sighash_all().is_err());
        assert_eq!(env.c_tx_env().sighash_all().to_byte_array(), [0; 32]);
        assert_eq!(env.c_tx_env().tx_hash().to_byte_array(), [0; 32]);
        assert!(matches!(
            env.verify_spend(&unit, 0, 1),
            Err(SpendError::InvalidEnvironment)
        ));
        assert!(matches!(
            BitMachine::for_program(&unit).unwrap().exec(&unit, &env),
            Err(ExecutionError::JetFailed(_))
        ));
    }
}

#[test]
fn bitcoin_jet_parity() {
    let fixture = Fixture::new();
    let env = fixture.env();
    crate::bit_machine::parity::compare_catalog(&env, &Bitcoin::ALL);
    crate::bit_machine::parity::recycled_padding(&env, Bitcoin::ParseSequence);
}

/// Hash the sorted name, raw CMR and decimal milliweight records from the pinned `bitcoin/primitiveJetNode.inc`.
#[test]
fn generated_tables_match_primitive_jet_node_inc() {
    use crate::jet::Jet;
    let mut jets = Bitcoin::ALL;
    jets.sort_by_cached_key(ToString::to_string);
    let mut records = Vec::new();
    for jet in jets {
        records.extend(jet.to_string().bytes());
        records.extend(jet.cmr().to_byte_array());
        records.extend(jet.cost().to_string().bytes());
    }
    assert_eq!(
        simplicity_core::sha256::hash_bytes(&records),
        [
            56, 133, 74, 55, 6, 43, 61, 115, 191, 0, 132, 191, 100, 216, 82, 54, 198, 79, 170, 37,
            220, 182, 11, 105, 165, 66, 36, 182, 72, 101, 19, 182
        ]
    );
}
