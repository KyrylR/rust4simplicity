use super::*;
use crate::admission::{HIDDEN_BOUNDS, consensus_bounds_into};
use crate::bit_machine::{exec_into_bitcoin, exec_into_bitcoin_tracked};
use crate::codec::*;
use crate::jets::{secp256k1_curve, tx::OptHash};
use crate::sha256::{bip340_tag, hash_bytes};
use crate::test_arena::{
    ZERO_FRAME, ZERO_STEP, assemble, cells_of, check_jet_codes, check_jet_vm, hex32 as hash,
};

fn bytes(n: u8) -> Hash {
    std::array::from_fn(|i| n + i as u8)
}

fn input(i: u8, vout: u32, sequence: u32, value: u64) -> BitcoinInputView {
    let annex_hash = OptHash {
        present: false,
        digest: [0; 32],
    };
    let base = BaseInputView {
        prev_txid: bytes(i * 16),
        vout,
        sequence,
        script_sig_hash: hash_bytes(&[]),
        annex_hash,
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
    let header = HeaderView {
        version: 4,
        lock_time: 700_000,
        txid: bytes(17),
    };
    BitcoinTxView {
        header,
        inputs,
        outputs,
    }
}

#[test]
fn environment_locks_control_and_ctx8() {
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
    let (tx, path) = (view(&ins, &outs), [bytes(0x70), bytes(0x90)]);
    let cache = prepare_bitcoin_cache(&tx);
    let run = prepare_bitcoin_run(&tx, &cache, &tap(&path), 1).unwrap();
    for (id, d) in [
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
        let mut c = [0; 32];
        assert_eq!(exec_bitcoin_jet(id, &mut c, 0, 0, &run), Ok(256));
        assert_eq!(c, hash(d));
    }
    assert_eq!((cache.fee, cache.tx_is_final), (1_000, false));
    assert!(cache.run(&tap(&path), 3).is_err() && cache.run(&tap(&[[0; 32]; 129]), 0).is_err());
    let mut changed = ins;
    changed[2].base.annex_hash.present = true;
    assert!(prepare_bitcoin_run(&view(&changed, &outs), &cache, &tap(&path), 1).is_err());
    let mut empty = view(&[], &[]);
    (empty.header.version, empty.header.lock_time) = (0, 0);
    let zero = prepare_bitcoin_cache(&empty);
    assert!(zero.tx_is_final && zero.run(&tap(&[]), 0).is_err());
    assert_eq!(
        zero.tx_hash,
        hash("24b21c6a77ae38b58d0307724462445de44c72ca4381c8325fe2f9149c989d5e")
    );

    // Locks, totals, nested options
    let mut ins2 = [
        input(1, 2, 1, u64::MAX),
        input(2, 0, 9, 2),
        input(3, 1, 0x0040_0007, 0),
    ];
    ins2[1].base.annex_hash = OptHash {
        present: true,
        digest: hash_bytes(&[]),
    };
    let out2 = [BitcoinOutputView {
        value: 2,
        script_hash: [0; 32],
    }];
    let cache2 = prepare_bitcoin_cache(&view(&ins2, &out2));
    assert_eq!((cache2.total_input_value, cache2.fee), (1, u64::MAX));
    for (ix, dist, dur) in [(0, 1, 0), (1, 9, 0), (2, 0, 7)] {
        let run = cache2.run(&tap(&[]), ix).unwrap();
        for (id, v) in [(JET_TX_LOCK_DISTANCE, dist), (JET_TX_LOCK_DURATION, dur)] {
            let mut a = [0; 2];
            assert_eq!(exec_bitcoin_jet(id, &mut a, 0, 0, &run), Ok(16));
            assert_eq!(u16::from_be_bytes(a), v);
        }
    }
    for (v, s) in [(1, 7), (2, 0x8000_0007), (2, 0x8040_0007)] {
        assert_eq!((relative(v, s, true), relative(v, s, false)), (0, 0));
    }
    for lock in [499_999_999, 500_000_000, 500_000_001] {
        for ft in [true, false] {
            let h = if !ft && lock < 500_000_000 { lock } else { 0 };
            let t = if !ft && lock >= 500_000_000 { lock } else { 0 };
            assert!(tx::check_lock_height(h, lock, ft).is_ok());
            assert!(tx::check_lock_height(h + 1, lock, ft).is_err());
            assert!(tx::check_lock_time(t, lock, ft).is_ok());
            assert!(tx::check_lock_time(t + 1, lock, ft).is_err());
        }
    }
    let run2 = cache2.run(&tap(&[]), 0).unwrap();
    for (i, tags) in [(0, vec![1, 0]), (1, vec![1, 1]), (3, vec![0])] {
        let mut c = [0xa5; 35];
        write_u32(&mut c, 5, i).unwrap();
        let before = c;
        assert_eq!(
            exec_bitcoin_jet(JET_INPUT_ANNEX_HASH, &mut c, 5, 7, &run2),
            Ok(258)
        );
        assert_eq!(cells_of(&c, 7, 7 + tags.len() as u32), tags);
        if i == 1 {
            assert_eq!(tx::read_hash(&c, 9), Ok(hash_bytes(&[])));
        } else {
            let p = 7 + tags.len() as u32;
            assert_eq!(cells_of(&c, p, 280), cells_of(&before, p, 280));
        }
    }

    // Control blocks & tweaks
    assert_eq!(TAPLEAF_MIDSTATE, bip340_tag(b"TapLeaf"));
    assert_eq!(TAPBRANCH_MIDSTATE, bip340_tag(b"TapBranch"));
    assert_eq!(TAPTWEAK_MIDSTATE, bip340_tag(b"TapTweak"));
    let mut storage = [[0; 32]; 128];
    let ctrl: Vec<_> = (0..33 + 32 * 129)
        .map(|i| 0xbfu8.wrapping_add(i as u8))
        .collect();
    for n in [0, 32, 34, 64, 33 + 32 * 129] {
        assert!(tx::parse_control_block(&ctrl[..n], &mut storage).is_err());
    }
    for d in [0, 1, 128] {
        let (v, k, depth) = tx::parse_control_block(&ctrl[..33 + 32 * d], &mut storage).unwrap();
        assert_eq!((v, depth, k.as_slice()), (0xbe, d, &ctrl[1..33]));
        assert_eq!(storage[..d].concat(), ctrl[33..33 + 32 * d]);
    }
    let g = hash("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
    let mut n = hash("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
    assert_eq!(secp256k1_curve::tweak_add(&g, &[0; 32]), Ok(g));
    assert!(secp256k1_curve::tweak_add(&g, &n).is_err());
    n[31] -= 1;
    assert!(secp256k1_curve::tweak_add(&g, &n).is_err());
    assert!(tx::build_taptweak(&bip340_tag(b"TapTweak"), &[0; 32], &g).is_err());

    // Overlapping ctx8 extensions reject overflow atomically
    let ins3 = [input(0, 1, 2, 3)];
    let cache3 = prepare_bitcoin_cache(&view(&ins3, &[]));
    let run3 = cache3.run(&tap(&[]), 0).unwrap();
    for (id, len) in [
        (JET_ANNEX_HASH, 1),
        (JET_ANNEX_HASH, 33),
        (JET_OUTPOINT_HASH, 36),
    ] {
        for blocks in [(1u64 << 55) - 1, 1 << 55] {
            for buffered in [63 - len, 64 - len] {
                let mut c = [0xa5; 150];
                for (i, off) in [0, 257, 386, 451, 484, 501].into_iter().enumerate() {
                    write_bit(&mut c, 5 + off, u8::from(buffered & (32 >> i) != 0)).unwrap();
                }
                write_uint(&mut c, 515, 64, blocks).unwrap();
                write_bit(&mut c, 835, u8::from(len == 33)).unwrap();
                let before = c;
                let res = exec_bitcoin_jet(id, &mut c, 5, 7, &run3);
                if blocks < 1 << 55 && buffered + len < 64 {
                    assert_eq!(res, Ok(830));
                    assert_eq!(
                        crate::jets::ctx8::read_ctx8(&c, 7).unwrap().bytes,
                        (1 << 61) - 1
                    );
                } else {
                    assert_eq!((res, c), (Err(JetError::Failed), before));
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
    let env = cache.run(&tap(&[]), 0).unwrap();
    for id in 0..BITCOIN_JET_COUNT as u32 {
        check_jet_vm(
            Profile::Bitcoin,
            id,
            BITCOIN_JET_CMRS[id as usize],
            bitcoin_jet_in_bits(id),
            bitcoin_jet_out_bits(id),
            |d, src| exec_bitcoin_jet(id, d, 0, src, &env),
            |a, p, c| {
                let (mut r, mut w, mut st) = ([ZERO_FRAME; 2], [ZERO_FRAME; 2], [ZERO_STEP]);
                exec_into_bitcoin(
                    &a.tys,
                    a.ty_len,
                    &a.nodes,
                    &a.roots,
                    1,
                    0,
                    &[],
                    p,
                    c,
                    &mut r,
                    &mut w,
                    &mut st,
                    1,
                    &env,
                )
            },
        );
    }
    let p = [0xaf, 0x80, 0x40];
    let (a, bits, _) = assemble(Profile::Bitcoin, &p, &[0x80], Mode::Redeem).unwrap();
    assert_eq!(
        a.cmr(2),
        hash("a405416bcc7ae2c62534b27485020b29929a73a7e16ee63b512ed7b4655075fb")
    );
    let mut rows = [HIDDEN_BOUNDS; 3];
    let total = consensus_bounds_into(
        &a.tys[..a.ty_len],
        &a.nodes[..3],
        &BITCOIN_JET_COSTS,
        64,
        &mut rows,
    )
    .unwrap();
    assert_eq!(total.cost, 346);
    let (mut visits, mut r, mut w, mut st) =
        ([0; 3], [ZERO_FRAME; 4], [ZERO_FRAME; 4], [ZERO_STEP; 8]);
    exec_into_bitcoin_tracked(
        &a.tys,
        a.ty_len,
        &a.nodes,
        &a.roots,
        3,
        2,
        &bits,
        &p,
        &mut [0; 4],
        &mut r,
        &mut w,
        &mut st,
        10,
        &mut visits,
        &env,
    )
    .unwrap();
    assert_eq!(visits, [1; 3]);
}
