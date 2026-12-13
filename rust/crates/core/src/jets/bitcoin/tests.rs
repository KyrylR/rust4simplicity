use super::*;
use crate::codec::*;
use crate::jets::ctx8::{read_ctx8, write_ctx8};
use crate::jets::tests::{GX, ORDER};
use crate::jets::{secp256k1_curve::tweak_add, tx::OptHash};
use crate::sha256::{bip340_tag, hash_bytes};
use crate::test_arena::{
    ABSENT, NetEnv, cells_of, check_jet_codes, check_jet_vm, hex32 as hash, redeem_tracked,
};

fn bytes(n: u8) -> Hash {
    std::array::from_fn(|i| n + i as u8)
}

fn input(i: u8, vout: u32, sequence: u32, value: u64) -> BitcoinInputView {
    let base = BaseInputView {
        prev_txid: bytes(i * 16),
        vout,
        sequence,
        script_sig_hash: hash_bytes(&[]),
        annex_hash: ABSENT,
        spent_script_hash: hash_bytes(&vec![0x50 + i; i as usize]),
    };
    BitcoinInputView { base, value }
}

fn tap(path: &[Hash]) -> TapView<'_> {
    TapView {
        leaf_version: 0xbe,
        internal_key: hash("50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0"),
        script_cmr: bytes(0xc0),
        path,
    }
}

fn view<'a>(inputs: &'a [BitcoinInputView], outputs: &'a [BitcoinOutputView]) -> BitcoinTxView<'a> {
    BitcoinTxView {
        header: HeaderView {
            version: 4,
            lock_time: 700_000,
            txid: bytes(17),
        },
        inputs,
        outputs,
    }
}

#[test]
fn transaction_taproot_and_signature_commitments() {
    let ins = [
        input(1, 2, 0xffff_fffe, 30_000),
        input(2, 0, u32::MAX, 10_000),
        input(3, 1, 0xffff_fffd, 20_000),
    ];
    let out = |value, s: &[u8]| BitcoinOutputView {
        value,
        script_hash: hash_bytes(s),
    };
    let outs = [out(25_000, &[0x6a]), out(34_000, &[0x6a; 2])];
    let tx = view(&ins, &outs);
    let path = [bytes(0x70), bytes(0x90)];

    let cache = prepare_bitcoin_cache(&tx);
    let run = prepare_bitcoin_run(&tx, &cache, &tap(&path), 1).unwrap();

    for (id, digest) in [
        (
            JET_TX_HASH,
            "1032104862fdcc0a976cad6da0fbb47ddd67930a1f83cc7d69a4d5cf6addea69",
        ),
        (
            JET_TAP_ENV_HASH,
            "c744c712ef26db826c3904d7471bf4d5d1a53fdf7c663a9a5e4d681026f6c06f",
        ),
        (
            JET_SIG_ALL_HASH,
            "c65d5cff65c29c1417783930350af2045e0ec92d6dfa7f0ff02a4826453c7c8b",
        ),
    ] {
        let mut cells = [0; 32];
        assert_eq!(exec_bitcoin_jet(id, &mut cells, 0, 0, &run), Ok(256));
        assert_eq!(cells, hash(digest), "jet {id}");
    }
    assert_eq!((cache.fee, cache.tx_is_final), (1_000, false));
}

#[test]
fn run_rejects_invalid_paths_indices_and_mismatched_transactions() {
    let inputs = [input(1, 0, 1, 2), input(2, 1, 3, 4), input(3, 2, 5, 6)];
    let outputs = [BitcoinOutputView {
        value: 10,
        script_hash: bytes(7),
    }];
    let tx = view(&inputs, &outputs);
    let cache = prepare_bitcoin_cache(&tx);
    let failed = Some(JetError::Failed);

    assert_eq!(cache.run(&tap(&[]), 3).err(), failed);
    assert_eq!(cache.run(&tap(&[[0; 32]; 129]), 0).err(), failed);

    let mut changed_inputs = inputs;
    changed_inputs[2].base.annex_hash.present = true;
    let mut changed_outputs = outputs;
    changed_outputs[0].script_hash[31] ^= 1;
    let mut changed_header = tx;
    changed_header.header.txid[31] ^= 1;

    for changed in [
        changed_header,
        view(&inputs[..2], &outputs),
        view(&changed_inputs, &outputs),
        view(&inputs, &[]),
        view(&inputs, &changed_outputs),
    ] {
        assert_eq!(
            prepare_bitcoin_run(&changed, &cache, &tap(&[]), 1).err(),
            failed
        );
    }
}

#[test]
fn empty_transaction_is_final_with_no_spendable_inputs() {
    let mut empty = view(&[], &[]);
    (empty.header.version, empty.header.lock_time) = (0, 0);

    let zero = prepare_bitcoin_cache(&empty);

    assert!(zero.tx_is_final);
    assert_eq!(zero.run(&tap(&[]), 0).err(), Some(JetError::Failed));
    assert_eq!(
        zero.tx_hash,
        hash("24b21c6a77ae38b58d0307724462445de44c72ca4381c8325fe2f9149c989d5e")
    );
}

#[test]
fn totals_wrap_and_relative_locks_use_the_current_input() {
    let ins = [
        input(1, 2, 1, u64::MAX),
        input(2, 0, 9, 2),
        input(3, 1, 0x0040_0007, 0),
    ];
    let outs = [BitcoinOutputView {
        value: 2,
        script_hash: [0; 32],
    }];

    let cache = prepare_bitcoin_cache(&view(&ins, &outs));

    assert_eq!((cache.total_input_value, cache.fee), (1, u64::MAX));
    for (ix, dist, dur) in [(0, 1, 0), (1, 9, 0), (2, 0, 7)] {
        let run = cache.run(&tap(&[]), ix).unwrap();
        for (id, v) in [(JET_TX_LOCK_DISTANCE, dist), (JET_TX_LOCK_DURATION, dur)] {
            let mut a = [0; 2];
            assert_eq!(exec_bitcoin_jet(id, &mut a, 0, 0, &run), Ok(16));
            assert_eq!(u16::from_be_bytes(a), v);
        }
    }
}

#[test]
fn annex_lookup_writes_only_present_payloads() {
    let mut inputs = [input(1, 2, 1, 3), input(2, 0, 9, 2), input(3, 1, 0, 0)];
    let digest = hash_bytes(&[]);
    inputs[1].base.annex_hash = OptHash {
        present: true,
        digest,
    };
    let cache = prepare_bitcoin_cache(&view(&inputs, &[]));
    let run = cache.run(&tap(&[]), 0).unwrap();

    for (index, tags) in [(0, &[1, 0][..]), (1, &[1, 1]), (3, &[0])] {
        let mut cells = [0xa5; 35];
        write_u32(&mut cells, 5, index).unwrap();
        let before = cells;

        assert_eq!(
            exec_bitcoin_jet(JET_INPUT_ANNEX_HASH, &mut cells, 5, 7, &run),
            Ok(258)
        );

        let payload = 7 + tags.len() as u32;
        assert_eq!(cells_of(&cells, 7, payload), tags);
        let end = match index {
            1 => {
                assert_eq!(read_hash(&cells, payload), Ok(digest));
                payload + 256
            }
            _ => payload,
        };
        assert_eq!(cells_of(&cells, end, 280), cells_of(&before, end, 280));
    }
}

#[test]
fn relative_locks_require_version_two_and_an_enabled_sequence() {
    for (version, sequence) in [(1, 7), (2, 0x8000_0007), (2, 0x8040_0007)] {
        for duration in [false, true] {
            assert_eq!(relative(version, sequence, duration), 0);
        }
    }
}

#[test]
fn bitcoin_taproot_midstates() {
    assert_eq!(TAPLEAF_MIDSTATE, bip340_tag(b"TapLeaf"));
    assert_eq!(TAPBRANCH_MIDSTATE, bip340_tag(b"TapBranch"));
    assert_eq!(TAPTWEAK_MIDSTATE, bip340_tag(b"TapTweak"));
}

#[test]
fn tweak_rejects_noncanonical_scalars_and_infinity() {
    let generator = hash(GX);
    let mut order = hash(ORDER);
    let failed = Err(JetError::Failed);

    assert_eq!(tweak_add(&generator, &[0; 32]), Ok(generator));
    assert_eq!(tweak_add(&generator, &order), failed);

    // Adding (n - 1)G to G cancels the generator.
    order[31] -= 1;
    assert_eq!(tweak_add(&generator, &order), failed);
    assert_eq!(
        tx::build_taptweak(&TAPTWEAK_MIDSTATE, &[0; 32], &generator),
        failed
    );
}

#[test]
fn overlapping_ctx8_extensions_reject_overflow_atomically() {
    const LIMIT: u64 = 1 << 61;
    let ins = [input(0, 1, 2, 3)];
    let cache = prepare_bitcoin_cache(&view(&ins, &[]));
    let run = cache.run(&tap(&[]), 0).unwrap();

    for (id, len) in [
        (JET_ANNEX_HASH, 1),
        (JET_ANNEX_HASH, 33),
        (JET_OUTPOINT_HASH, 36),
    ] {
        for blocks in [(1 << 55) - 1, 1 << 55] {
            for buffered in [63 - len, 64 - len] {
                let mut cells = [0xa5; 150];
                let mut ctx = stream();
                ctx.bytes = blocks * 64 + buffered;
                write_ctx8(&mut cells, 5, &ctx).unwrap();
                write_bit(&mut cells, 5 + 830, u8::from(len == 33)).unwrap();
                let before = cells;

                let result = exec_bitcoin_jet(id, &mut cells, 5, 7, &run);

                if ctx.bytes + len < LIMIT {
                    assert_eq!(result, Ok(830));
                    assert_eq!(read_ctx8(&cells, 7).unwrap().bytes, LIMIT - 1);
                } else {
                    assert_eq!((result, cells), (Err(JetError::Failed), before));
                }
            }
        }
    }
}

#[test]
fn bitcoin_codes_catalog_and_vm() {
    check_jet_codes(
        BITCOIN_JET_COUNT as u32,
        408,
        encode_bitcoin_jet_code,
        decode_bitcoin_jet_code,
    );

    let ins = [input(1, 0, 0, 1)];
    let cache = prepare_bitcoin_cache(&view(&ins, &[]));
    let run = cache.run(&tap(&[]), 0).unwrap();
    let env = NetEnv::Bitcoin(&run);

    for id in 0..BITCOIN_JET_COUNT as u32 {
        check_jet_vm(env, id);
    }

    let root = redeem_tracked(env, &[0xaf, 0x80, 0x40], &[0x80], 3, 346);
    assert_eq!(
        root.cmr,
        hash("a405416bcc7ae2c62534b27485020b29929a73a7e16ee63b512ed7b4655075fb")
    );
}
