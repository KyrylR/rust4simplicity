use super::*;
use crate::admission::{HIDDEN_BOUNDS, consensus_bounds_into};
use crate::bit_machine::{
    CallStep, ExecError, Frame, exec_into_bitcoin, exec_into_bitcoin_tracked,
};
use crate::codec::*;
use crate::infer::*;
use crate::jets::{secp256k1_curve, tx::OptHash};
use crate::sha256::{bip340_tag, hash_bytes};
use crate::test_arena::{Arena, cells_of};
use std::collections::BTreeSet;

fn hash(s: &str) -> Hash {
    std::array::from_fn(|i| u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).unwrap())
}

fn bytes(n: u8) -> Hash {
    std::array::from_fn(|i| n + i as u8)
}

fn input(i: u8, vout: u32, sequence: u32, value: u64) -> BitcoinInputView {
    BitcoinInputView {
        base: BaseInputView {
            prev_txid: bytes(i * 16),
            vout,
            sequence,
            script_sig_hash: hash_bytes(&[]),
            annex_hash: OptHash {
                present: false,
                digest: [0; 32],
            },
            spent_script_hash: hash_bytes(&vec![0x50 + i; i as usize]),
        },
        value,
    }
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
fn environment_digests() {
    // rust-simplicity src/jet/bitcoin/tests.rs, Fixture::new.
    let ins = [
        input(1, 2, 0xffff_fffe, 30_000),
        input(2, 0, u32::MAX, 10_000),
        input(3, 1, 0xffff_fffd, 20_000),
    ];
    let outs = [
        BitcoinOutputView {
            value: 25_000,
            script_hash: hash_bytes(&[0x6a]),
        },
        BitcoinOutputView {
            value: 34_000,
            script_hash: hash_bytes(&[0x6a; 2]),
        },
    ];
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
        assert_eq!(cells, hash(digest));
    }
    assert_eq!(cache.fee, 1_000);
    assert!(!cache.tx_is_final);
    assert!(cache.run(&tap(&path), 3).is_err());
    let mut changed = ins;
    changed[2].base.annex_hash.present = true;
    assert!(prepare_bitcoin_run(&view(&changed, &outs), &cache, &tap(&path), 1).is_err());
    assert!(cache.run(&tap(&[[0; 32]; 129]), 0).is_err());
    let mut empty = view(&[], &[]);
    empty.header.version = 0;
    empty.header.lock_time = 0;
    let zero = prepare_bitcoin_cache(&empty);
    assert!(zero.tx_is_final);
    assert_eq!(
        zero.tx_hash,
        hash("24b21c6a77ae38b58d0307724462445de44c72ca4381c8325fe2f9149c989d5e")
    );
    assert!(zero.run(&tap(&[]), 0).is_err());
}

#[test]
fn locks_totals_and_nested_options() {
    let mut ins = [
        input(1, 2, 1, u64::MAX),
        input(2, 0, 9, 2),
        input(3, 1, 0x0040_0007, 0),
    ];
    ins[1].base.annex_hash = OptHash {
        present: true,
        digest: hash_bytes(&[]),
    };
    let outs = [BitcoinOutputView {
        value: 2,
        script_hash: [0; 32],
    }];
    let cache = prepare_bitcoin_cache(&view(&ins, &outs));
    assert_eq!((cache.total_input_value, cache.fee), (1, u64::MAX));
    for (ix, distance, duration) in [(0, 1, 0), (1, 9, 0), (2, 0, 7)] {
        let run = cache.run(&tap(&[]), ix).unwrap();
        for (id, v) in [
            (JET_TX_LOCK_DISTANCE, distance),
            (JET_TX_LOCK_DURATION, duration),
        ] {
            let mut a = [0; 2];
            assert_eq!(exec_bitcoin_jet(id, &mut a, 0, 0, &run), Ok(16));
            assert_eq!(u16::from_be_bytes(a), v);
        }
    }
    for (v, s) in [(1, 7), (2, 0x8000_0007), (2, 0x8040_0007)] {
        assert_eq!((relative(v, s, true), relative(v, s, false)), (0, 0));
    }
    for lock in [499_999_999, 500_000_000, 500_000_001] {
        for final_tx in [true, false] {
            let height = if !final_tx && lock < 500_000_000 {
                lock
            } else {
                0
            };
            let time = if !final_tx && lock >= 500_000_000 {
                lock
            } else {
                0
            };
            assert!(tx::check_lock_height(height, lock, final_tx).is_ok());
            assert!(tx::check_lock_height(height + 1, lock, final_tx).is_err());
            assert!(tx::check_lock_time(time, lock, final_tx).is_ok());
            assert!(tx::check_lock_time(time + 1, lock, final_tx).is_err());
        }
    }
    let run = cache.run(&tap(&[]), 0).unwrap();
    for (i, tags) in [(0, vec![1, 0]), (1, vec![1, 1]), (3, vec![0])] {
        let mut c = [0xa5; 35];
        write_u32(&mut c, 5, i).unwrap();
        let before = c;
        assert_eq!(
            exec_bitcoin_jet(JET_INPUT_ANNEX_HASH, &mut c, 5, 7, &run),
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
}

#[test]
fn control_blocks_and_exceptional_tweaks() {
    assert_eq!(TAPLEAF_MIDSTATE, bip340_tag(b"TapLeaf"));
    assert_eq!(TAPBRANCH_MIDSTATE, bip340_tag(b"TapBranch"));
    assert_eq!(TAPTWEAK_MIDSTATE, bip340_tag(b"TapTweak"));
    let mut storage = [[0; 32]; 128];
    let control: Vec<_> = (0..33 + 32 * 129)
        .map(|i| 0xbfu8.wrapping_add(i as u8))
        .collect();
    for n in [0, 32, 34, 64, 33 + 32 * 129] {
        assert!(tx::parse_control_block(&control[..n], &mut storage).is_err());
    }
    for depth in [0, 1, 128] {
        let (v, k, d) = tx::parse_control_block(&control[..33 + 32 * depth], &mut storage).unwrap();
        assert_eq!((v, d), (0xbe, depth));
        assert_eq!(k, control[1..33]);
        assert_eq!(storage[..d].concat(), control[33..33 + 32 * d]);
    }
    let g = hash("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
    let mut n = hash("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
    assert_eq!(secp256k1_curve::tweak_add(&g, &[0; 32]), Ok(g));
    assert!(secp256k1_curve::tweak_add(&g, &n).is_err());
    n[31] -= 1;
    assert!(secp256k1_curve::tweak_add(&g, &n).is_err());
    assert!(tx::build_taptweak(&bip340_tag(b"TapTweak"), &[0; 32], &g).is_err());
}

#[test]
fn overlapping_ctx8_extensions_reject_overflow_atomically() {
    let inputs = [input(0, 1, 2, 3)];
    let cache = prepare_bitcoin_cache(&view(&inputs, &[]));
    let run = cache.run(&tap(&[]), 0).unwrap();
    let (r, w) = (5, 7);
    for (id, len) in [
        (JET_ANNEX_HASH, 1),
        (JET_ANNEX_HASH, 33),
        (JET_OUTPOINT_HASH, 36),
    ] {
        for blocks in [(1u64 << 55) - 1, 1 << 55] {
            for buffered in [63 - len, 64 - len] {
                let mut cells = [0xa5; 150];
                for (i, offset) in [0, 257, 386, 451, 484, 501].into_iter().enumerate() {
                    write_bit(&mut cells, r + offset, u8::from(buffered & (32 >> i) != 0)).unwrap();
                }
                write_uint(&mut cells, r + 510, 64, blocks).unwrap();
                write_bit(&mut cells, r + 830, u8::from(len == 33)).unwrap();
                let before = cells;
                let result = exec_bitcoin_jet(id, &mut cells, r, w, &run);
                if blocks < 1 << 55 && buffered + len < 64 {
                    assert_eq!(result, Ok(830));
                    let ctx = crate::jets::ctx8::read_ctx8(&cells, w).unwrap();
                    assert_eq!(ctx.bytes, (1 << 61) - 1);
                } else {
                    assert_eq!(result, Err(JetError::Failed));
                    assert_eq!(cells, before);
                }
            }
        }
    }
}

#[test]
fn every_wire_code_and_impossible_prefix() {
    let mut codes = BTreeSet::new();
    let mut prefixes = BTreeSet::new();
    for id in 0..BITCOIN_JET_COUNT as u32 {
        for offset in 0..8 {
            let mut buf = [0; 4];
            let mut w = BitWriter::new(offset);
            encode_bitcoin_jet_code(&mut w, &mut buf, id).unwrap();
            let mut r = BitReader::new(offset);
            assert_eq!(decode_bitcoin_jet_code(&mut r, &buf), Ok(id));
            assert_eq!(w.pos, r.pos);
            if offset == 0 {
                let code = cells_of(&buf, 0, w.pos as u32);
                for n in 0..code.len() {
                    prefixes.insert(code[..n].to_vec());
                }
                assert!(codes.insert(code));
            }
        }
    }
    assert!(codes.is_disjoint(&prefixes));
    let mut missing = 0;
    for p in &prefixes {
        for bit in [None, Some(0), Some(1)] {
            let mut v = p.clone();
            if let Some(b) = bit {
                v.push(b);
                if prefixes.contains(&v) || codes.contains(&v) {
                    continue;
                }
                missing += 1;
            }
            let mut buf = [0; 4];
            let start = 32 - v.len() as u64;
            let mut w = BitWriter::new(start);
            for b in v {
                w.write(&mut buf, b as u32, 1).unwrap();
            }
            let mut r = BitReader::new(start);
            let e = if bit.is_some() {
                CodecError::Jet
            } else {
                CodecError::Eof
            };
            assert_eq!(
                decode_bitcoin_jet_code(&mut r, &buf),
                Err(e),
                "{p:?} {bit:?}"
            );
            assert_eq!(r.pos, 32);
        }
    }
    assert_eq!(missing, 408);
}

fn assemble(p: &[u8], wit: &[u8], mode: Mode) -> (Arena, [u8; 8]) {
    let mut a = Arena::new();
    let mut bits = [0; 8];
    let sizes = assemble_bitcoin_program_into(
        p,
        wit,
        mode,
        &mut [EMPTY_WIRE; 3],
        &mut [],
        &mut [EMPTY_VAR; 160],
        &mut [0; 400],
        &mut [EMPTY_BRANCH; 160],
        &mut [0; 3],
        &mut a.tys,
        &mut a.tmrs,
        &mut a.nodes,
        &mut a.roots,
        &mut bits,
    )
    .unwrap();
    a.ty_len = sizes.types;
    a.node_len = sizes.nodes;
    (a, bits)
}

#[test]
fn bitcoin_catalog_and_vm() {
    let inputs = [input(1, 0, 0, 1)];
    let cache = prepare_bitcoin_cache(&view(&inputs, &[]));
    let env = cache.run(&tap(&[]), 0).unwrap();
    let f = Frame {
        start: 0,
        cursor: 0,
        end: 0,
        _pad: 0,
    };
    let step = CallStep { tag: 0, arg: 0 };
    for id in 0..BITCOIN_JET_COUNT as u32 {
        let mut p = [0; 4];
        let size = encode_profile(
            &[WireNode {
                tag: JET,
                left: id,
                right: 0,
            }],
            &[],
            &[],
            Mode::Expression,
            Profile::Bitcoin,
            &mut [0],
            &mut p,
        )
        .unwrap();
        let (a, _) = assemble(&p[..size.div_ceil(8) as usize], &[], Mode::Expression);
        let n = a.nodes[0];
        assert_eq!(n.aux0, id);
        assert_eq!(a.roots[0].cmr, BITCOIN_JET_CMRS[id as usize]);
        let src = a.tys[n.src_ty as usize].bit_width;
        let tgt = a.tys[n.tgt_ty as usize].bit_width;
        assert_eq!(bitcoin_jet_in_bits(id), Ok(src));
        assert_eq!(bitcoin_jet_out_bits(id), Ok(tgt));
        let mut c = vec![0; (src + tgt).div_ceil(8) as usize];
        let mut direct = c.clone();
        let result = exec_bitcoin_jet(id, &mut direct, 0, src, &env);
        let vm = exec_into_bitcoin(
            &a.tys,
            a.ty_len,
            &a.nodes,
            &a.roots,
            1,
            0,
            &[],
            &p,
            &mut c,
            &mut [f; 2],
            &mut [f; 2],
            &mut [step],
            1,
            &env,
        );
        assert_eq!(result.is_ok(), vm.is_ok(), "{id}");
        assert_eq!(c, direct);
        if result.is_ok() {
            assert_eq!(vm.unwrap().cursor, src + tgt);
        } else {
            assert_eq!(vm, Err(ExecError::JetFailed));
        }
    }
    let p = [0xaf, 0x80, 0x40];
    let (a, bits) = assemble(&p, &[0x80], Mode::Redeem);
    assert_eq!(
        a.cmr(2),
        hash("a405416bcc7ae2c62534b27485020b29929a73a7e16ee63b512ed7b4655075fb")
    );
    let total = consensus_bounds_into(
        &a.tys[..a.ty_len],
        &a.nodes[..3],
        &BITCOIN_JET_COSTS,
        64,
        &mut [HIDDEN_BOUNDS; 3],
    )
    .unwrap();
    assert_eq!(total.cost, 346);
    let mut visits = [0; 3];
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
        &mut [f; 4],
        &mut [f; 4],
        &mut [step; 8],
        10,
        &mut visits,
        &env,
    )
    .unwrap();
    assert_eq!(visits, [1; 3]);
}
