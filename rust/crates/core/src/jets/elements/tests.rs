use super::*;
use crate::admission::{HIDDEN_BOUNDS, consensus_bounds_into};
use crate::bit_machine::{
    CallStep, ExecError, Frame, exec_into_elements, exec_into_elements_tracked,
};
use crate::codec::*;
use crate::infer::*;
use crate::jets::read_be;
use crate::sha256::{bip340_tag, hash_bytes};
use crate::test_arena::{Arena, cells_of};
use crate::types::{TY_PROD, TY_SUM, TY_UNIT};
use std::collections::BTreeSet;

fn hash(s: &str) -> Hash {
    std::array::from_fn(|i| u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).unwrap())
}

const ABSENT: OptHash = OptHash {
    present: false,
    digest: [0; 32],
};
const NO_ISSUANCE: RawIssuance = RawIssuance {
    blinding_nonce: [0; 32],
    asset_entropy: [0; 32],
    amount: Amount::None,
    inflation_keys: Amount::None,
    amount_range_proof: &[],
    inflation_keys_range_proof: &[],
};
const FRAME: Frame = Frame {
    start: 0,
    cursor: 0,
    end: 0,
    _pad: 0,
};
const STEP: CallStep = CallStep { tag: 0, arg: 0 };

fn base(sequence: u32) -> BaseInputView {
    BaseInputView {
        prev_txid: hash("eb04b68e9a26d116046c76e8ff47332fb71dda90ff4bef5370f25226d3bc09fc"),
        vout: 0,
        sequence,
        script_sig_hash: hash_bytes(&[]),
        annex_hash: ABSENT,
        spent_script_hash: hash_bytes(&[]),
    }
}

fn input(seq: u32) -> ElementsInputView {
    prepare_input(
        base(seq),
        ABSENT,
        Confidential::Explicit([1; 32]),
        Amount::Explicit(1),
        &NO_ISSUANCE,
    )
}

fn tap() -> TapView<'static> {
    TapView {
        leaf_version: 0xbe,
        internal_key: hash("00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63"),
        script_cmr: hash("f3cd4537d7ebb201732203195b30b549b8dc0c2c6257b3a0d53bedb08ea02874"),
        path: &[],
    }
}

fn view<'a>(
    inputs: &'a [ElementsInputView],
    outputs: &'a [ElementsOutputView],
    data: &'a [Datum],
) -> ElementsTxView<'a> {
    ElementsTxView {
        header: HeaderView {
            version: 2,
            lock_time: 0,
            txid: hash("db9a3de0b6b8cc741e4d6c8f19ce75ec0dfd0102db9cb5cd27a41a6691663a07"),
        },
        inputs,
        outputs,
        data,
    }
}

fn assemble(p: &[u8], wit: &[u8], mode: Mode) -> (Arena, Vec<u8>) {
    let mut a = Arena::new();
    let n = decode_natural(&mut BitReader::new(0), p).unwrap() as usize;
    let v = PREDEFINED as usize + 6 * n;
    let mut bits = vec![0; 128];
    let sizes = assemble_elements_program_into(
        p,
        wit,
        mode,
        &mut vec![EMPTY_WIRE; n],
        &mut [],
        &mut vec![EMPTY_VAR; v],
        &mut vec![0; 2 * v + 2],
        &mut vec![EMPTY_BRANCH; v],
        &mut vec![0; n],
        &mut a.tys,
        &mut a.tmrs,
        &mut a.nodes,
        &mut a.roots,
        &mut bits,
    )
    .unwrap();
    assert_eq!(sizes.wire as usize, n);
    a.ty_len = sizes.types;
    a.node_len = sizes.nodes;
    (a, bits)
}

#[test]
fn every_wire_code_and_impossible_prefix() {
    let mut codes = BTreeSet::new();
    let mut prefixes = BTreeSet::new();
    for id in 0..ELEMENTS_JET_COUNT as u32 {
        for offset in 0..8 {
            let mut buf = [0; 4];
            let mut w = BitWriter::new(offset);
            encode_elements_jet_code(&mut w, &mut buf, id).unwrap();
            let mut r = BitReader::new(offset);
            assert_eq!(decode_elements_jet_code(&mut r, &buf), Ok(id));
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
                decode_elements_jet_code(&mut r, &buf),
                Err(e),
                "{p:?} {bit:?}"
            );
            assert_eq!(r.pos, 32);
        }
    }
    assert_eq!(missing, 414);
}

// Prefix-encode the expanded arrow with the same 1, +, * notation as
// the upstream type table. Widths alone cannot distinguish different type trees.
fn record_type(bytes: &mut Vec<u8>, a: &Arena, ty: u32) {
    let t = a.tys[ty as usize];
    match t.tag {
        TY_UNIT => bytes.push(b'1'),
        TY_SUM | TY_PROD => {
            bytes.push(if t.tag == TY_SUM { b'+' } else { b'*' });
            record_type(bytes, a, t.left);
            record_type(bytes, a, t.right);
        }
        _ => panic!("bad type tag"),
    }
}

#[test]
fn elements_catalog_and_vm() {
    let inputs = [input(0)];
    let cache = prepare_elements_cache(&view(&inputs, &[], &[]), &mut []).unwrap();
    let env = cache.run(&tap(), [0; 32], 0).unwrap();
    let mut same = Vec::new();
    let mut catalog = Vec::new();
    for id in 0..ELEMENTS_JET_COUNT as u32 {
        let i = id as usize;
        if i < core::CORE_JET_COUNT {
            let shared = core::CORE_JET_COSTS[i] == ELEMENTS_JET_COSTS[i];
            assert_eq!(core::CORE_JET_CMRS[i] == ELEMENTS_JET_CMRS[i], shared);
            if shared {
                same.push(id);
            }
        }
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
            Profile::Elements,
            &mut [0],
            &mut p,
        )
        .unwrap();
        let (a, _) = assemble(&p[..size.div_ceil(8) as usize], &[], Mode::Expression);
        let n = a.nodes[0];
        assert_eq!(n.aux0, id);
        assert_eq!(a.roots[0].cmr, ELEMENTS_JET_CMRS[id as usize]);
        let src = a.tys[n.src_ty as usize].bit_width;
        let tgt = a.tys[n.tgt_ty as usize].bit_width;
        assert_eq!(elements_jet_in_bits(id), Ok(src));
        assert_eq!(elements_jet_out_bits(id), Ok(tgt));
        let mut wire = [0; 4];
        let mut w = BitWriter::new(0);
        encode_elements_jet_code(&mut w, &mut wire, id).unwrap();
        let len = w.pos as u32;
        let code = u32::from_be_bytes(wire) >> (32 - len);
        for field in [id, code, len, src, tgt, ELEMENTS_JET_COSTS[i]] {
            catalog.extend_from_slice(&field.to_be_bytes());
        }
        catalog.extend_from_slice(&a.roots[0].cmr);
        record_type(&mut catalog, &a, n.src_ty);
        record_type(&mut catalog, &a, n.tgt_ty);
        let mut c = vec![0; (src + tgt).div_ceil(8) as usize];
        let mut direct = c.clone();
        let result = exec_elements_jet(id, &mut direct, 0, src, &env);
        let vm = exec_into_elements(
            &a.tys,
            a.ty_len,
            &a.nodes,
            &a.roots,
            1,
            0,
            &[],
            &p,
            &mut c,
            &mut [FRAME; 2],
            &mut [FRAME; 2],
            &mut [STEP],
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

    // Computed independently from the pinned C and Rust Elements tables.
    assert_eq!(
        hash_bytes(&catalog),
        hash("808aa8f7cb4eb3a6966f3e21881da686c119b55261cca9fd3ca5bc4d33d9ed58")
    );
    assert_eq!(
        same,
        [
            core::JET_HIGH_8,
            core::JET_FULL_RIGHT_SHIFT_64_32,
            core::JET_RIGHTMOST_16_1,
            core::JET_RIGHTMOST_16_8,
            core::JET_RIGHTMOST_32_2,
            core::JET_SCALAR_IS_ZERO,
            core::JET_CHECK_SIG_VERIFY
        ]
    );
}

fn redeem(
    run: &ElementsRun,
    p: &[u8],
    wit: &[u8],
    count: usize,
    cost: u32,
) -> crate::node::NodeRoots {
    let (a, bits) = assemble(p, wit, Mode::Redeem);
    assert_eq!(a.node_len, count);
    let total = consensus_bounds_into(
        &a.tys[..a.ty_len],
        &a.nodes[..count],
        &ELEMENTS_JET_COSTS,
        64,
        &mut vec![HIDDEN_BOUNDS; count],
    )
    .unwrap();
    assert_eq!(total.cost, cost);
    let mut visits = vec![0; count];
    exec_into_elements_tracked(
        &a.tys,
        a.ty_len,
        &a.nodes,
        &a.roots,
        count,
        count as u32 - 1,
        &bits,
        p,
        &mut vec![0; total.cells.div_ceil(8) as usize],
        &mut [FRAME; 16],
        &mut [FRAME; 16],
        &mut [STEP; 32],
        100,
        &mut visits,
        run,
    )
    .unwrap();
    assert_eq!(visits, vec![1; count]);
    a.roots[count - 1]
}

#[test]
fn test_tx1_and_check_sig_hash_all() {
    assert_eq!(TAPLEAF_MIDSTATE, bip340_tag(b"TapLeaf/elements"));
    assert_eq!(TAPBRANCH_MIDSTATE, bip340_tag(b"TapBranch/elements"));
    assert_eq!(TAPTWEAK_MIDSTATE, bip340_tag(b"TapTweak/elements"));
    let asset = Confidential::Explicit(hash(
        "230f4f5d4b7c6fa845806ee4f67713459e1b69e8e60fcee2e4940c7a0d5de1b2",
    ));
    let inputs = [prepare_input(
        base(0xffff_fffe),
        ABSENT,
        asset,
        Amount::Explicit(0x02540be400),
        &NO_ISSUANCE,
    )];
    let script = [
        0x19, 0x76, 0xa9, 0x14, 0x48, 0x63, 0x3e, 0x2c, 0x0e, 0xe9, 0x49, 0x5d, 0xd3, 0xf9, 0xc4,
        0x37, 0x32, 0xc4, 0x7f, 0x47, 0x02, 0xa3, 0x62, 0xc8, 0x88, 0xac,
    ];
    let outputs = [
        prepare_output(
            asset,
            Amount::Explicit(0x02540bd71c),
            Confidential::None,
            &script,
            &[],
            &[],
            &mut [],
            &mut 0,
        )
        .unwrap(),
        prepare_output(
            asset,
            Amount::Explicit(0xce4),
            Confidential::None,
            &[],
            &[],
            &[],
            &mut [],
            &mut 0,
        )
        .unwrap(),
    ];
    let mut fees = [EMPTY_FEE];
    let cache = prepare_elements_cache(&view(&inputs, &outputs, &[]), &mut fees).unwrap();
    let genesis = hash("0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206");
    let run = cache.run(&tap(), genesis, 0).unwrap();
    assert_eq!(
        cache.tx_hash,
        hash("2663d8ac0313561c1784e7d657b5b342c5bc182534ed2829808b33b9b8751797")
    );
    assert_eq!(
        run.tap_cache.tap_env_hash,
        hash("4c439911c4a7a2e3fe91be4848a2c3511f84658af9ab41568805a8e7c6d177b3")
    );
    assert_eq!(
        run.sig_all_hash,
        hash("d6d5da7eeb97e9d8524b62393528eb97fb4ab83d3967a92d3b43d135c353e735")
    );
    let program = [
        0xd3, 0x69, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x3b, 0x78,
        0xce, 0x56, 0x3f, 0x89, 0xa0, 0xed, 0x94, 0x14, 0xf5, 0xaa, 0x28, 0xad, 0x0d, 0x96, 0xd6,
        0x79, 0x5f, 0x9c, 0x63, 0x47, 0x07, 0x02, 0xc0, 0xe2, 0x8d, 0x88, 0x10,
    ];
    let witness = [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x3b, 0x78, 0xce, 0x56,
        0x3f, 0x89, 0xa0, 0xed, 0x94, 0x14, 0xf5, 0xaa, 0x28, 0xad, 0x0d, 0x96, 0xd6, 0x79, 0x5f,
        0x9c, 0x63, 0xcb, 0x17, 0x6a, 0xde, 0xa9, 0x65, 0x9b, 0x35, 0xa7, 0x9d, 0x44, 0xc7, 0x8b,
        0x94, 0x0b, 0x36, 0x3d, 0x0d, 0x6b, 0x63, 0x56, 0xb9, 0xac, 0x8b, 0xb1, 0xdd, 0x1f, 0xbe,
        0x9b, 0xa3, 0x69, 0x86,
    ];
    let root = redeem(&run, &program, &witness, 9, 54361);
    assert_eq!(root.cmr, tap().script_cmr);
    assert_eq!(
        root.ihr,
        hash("d3a5130df6abce0651eb717a6dd04222b75176519117ec5c07bb9edbac335e1b")
    );
    assert_eq!(
        root.amr,
        hash("b1a514f785458fae8e900fef45e97fa6aa8276de181f0a9d448a10ad6c38034d")
    );
    let verify = redeem(&run, &[0xaf, 0x80, 0x40], &[0x80], 3, 359);
    assert_eq!(
        verify.cmr,
        hash("8f48edd03b38574898622bfde2ac6484f6bc5b5bbfc5d7c03ccc9858e66130ba")
    );
    assert_eq!(
        verify.ihr,
        hash("11ad6cc3ebe8b6710c3d6f4475ca31c9e265338195bc74371cf3fd91cb40f12c")
    );
}

#[test]
fn null_data_pushes_and_nested_options() {
    let mut script = vec![0x6a];
    let mut pushed = Vec::new();
    for op in 0..=0x60 {
        script.push(op);
        let (width, n) = match op {
            0..=0x4b => (0, op as usize),
            0x4c => (1, 2),
            0x4d => (2, 257),
            0x4e => (4, 513),
            _ => continue,
        };
        script.extend_from_slice(&(n as u32).to_le_bytes()[..width]);
        let payload = vec![op; n];
        pushed.push(hash_bytes(&payload));
        script.extend(payload);
    }
    let mut data = [EMPTY_DATUM; 97];
    let mut used = 0;
    let parse = |s: &[u8], d: &mut [Datum], n: &mut usize| {
        prepare_output(
            Confidential::None,
            Amount::None,
            Confidential::None,
            s,
            &[],
            &[],
            d,
            n,
        )
    };
    assert!(matches!(
        parse(&script, &mut data[..96], &mut used),
        Err(JetError::OutOfBounds)
    ));
    assert_eq!(used, 0);
    let all = parse(&script, &mut data, &mut used).unwrap();
    let empty = parse(&[0x6a], &mut data, &mut used).unwrap();
    let mut invalid = all;
    for suffix in [&[0x61][..], &[0x4c], &[0x4d, 1], &[0x4e, 1, 0, 0], &[2, 1]] {
        let mut bad = vec![0x6a, 0];
        bad.extend_from_slice(suffix);
        invalid = parse(&bad, &mut data, &mut used).unwrap();
        assert!(!invalid.null_data);
    }
    assert_eq!(used, 97);
    for outputs in [[all], [empty]] {
        assert!(matches!(
            prepare_elements_cache(&view(&[], &outputs, &data[..used - 1]), &mut []),
            Err(JetError::OutOfBounds)
        ));
    }
    let outputs = [all, empty, invalid];
    let inputs = [input(0)];
    let cache = prepare_elements_cache(&view(&inputs, &outputs, &data), &mut []).unwrap();
    let run = cache.run(&tap(), [0; 32], 0).unwrap();
    let lookup = |i, j| {
        let mut cells = [0xa5; 34];
        write_u32(&mut cells, 3, i).unwrap();
        write_u32(&mut cells, 35, j).unwrap();
        assert_eq!(
            exec_elements_jet(JET_OUTPUT_NULL_DATUM, &mut cells, 3, 5, &run),
            Ok(261)
        );
        cells
    };
    for op in 0..=0x60 {
        let cells = lookup(0, op);
        match op {
            0..=0x4e => {
                assert_eq!(read_be(&cells, 5, 5), Ok(24 + op.saturating_sub(0x4b)));
                assert_eq!(read_hash(&cells, 10), Ok(pushed[op as usize]));
            }
            0x4f | 0x50 => {
                assert_eq!(read_be(&cells, 5, 3), Ok(7));
                assert_eq!(read_bit(&cells, 261), Ok(0));
                assert_eq!(read_bit(&cells, 265), Ok((op - 0x4f) as u8));
            }
            _ => {
                assert_eq!(read_be(&cells, 5, 3), Ok(7));
                assert_eq!(read_be(&cells, 261, 5), Ok(16 + op - 0x51));
            }
        }
    }
    for (i, j) in [(0, 97), (0, u32::MAX), (1, 0)] {
        assert_eq!(read_be(&lookup(i, j), 5, 2), Ok(2));
    }
    for i in [2, 3, u32::MAX] {
        assert_eq!(read_bit(&lookup(i, 0), 5), Ok(0));
    }
}

#[test]
fn fees_use_raw_presence_and_all_32_asset_bytes() {
    let mut a = [0x55; 32];
    let b = a;
    a[31] -= 1;
    let row = |asset, amount| {
        prepare_output(
            asset,
            amount,
            Confidential::None,
            &[],
            &[1],
            &[2],
            &mut [],
            &mut 0,
        )
        .unwrap()
    };
    let fee = |key, n| row(Confidential::Explicit(key), Amount::Explicit(n));
    let outputs = [
        fee(b, u64::MAX),
        fee(a, 7),
        fee(b, 3),
        fee(a, 4),
        row(Confidential::Explicit(a), Amount::None),
        row(Confidential::None, Amount::Explicit(11)),
        row(Confidential::Blinded(false, b), Amount::Explicit(1)),
        row(Confidential::Explicit(a), Amount::Blinded(true, b)),
    ];
    assert!(matches!(outputs[4].amount, Amount::Explicit(0)));
    assert_eq!(outputs[6].range, hash_bytes(&[]));
    assert_eq!(outputs[6].surjection, hash_bytes(&[2]));
    assert_eq!(outputs[7].range, hash_bytes(&[1]));
    assert_eq!(outputs[7].surjection, hash_bytes(&[]));
    let inputs = [input(0)];
    let tx = view(&inputs, &outputs, &[]);
    let mut fees = [EMPTY_FEE; 4];
    assert!(matches!(
        prepare_elements_cache(&tx, &mut fees[..3]),
        Err(JetError::OutOfBounds)
    ));
    let cache = prepare_elements_cache(&tx, &mut fees).unwrap();
    assert_eq!(cache.num_fees, 2);
    assert_eq!((cache.fees[0].asset, cache.fees[1].asset), (a, b));
    let run = cache.run(&tap(), [0; 32], 0).unwrap();
    let mut cells = [0xa5; 33];
    for (key, n) in [(a, 11), (b, 2), ([0; 32], 0), ([255; 32], 0)] {
        write_hash(&mut cells, 5, &key).unwrap();
        assert_eq!(
            exec_elements_jet(JET_TOTAL_FEE, &mut cells, 5, 3, &run),
            Ok(64)
        );
        assert_eq!(read_uint(&cells, 3, 64), Ok(n));
    }
    for i in 0..8 {
        write_u32(&mut cells, 5, i).unwrap();
        assert_eq!(
            exec_elements_jet(JET_OUTPUT_IS_FEE, &mut cells, 5, 3, &run),
            Ok(2)
        );
        assert_eq!(read_be(&cells, 3, 2), Ok(if i <= 4 { 3 } else { 2 }));
    }
}

#[test]
fn issuance_midstates_and_proof_selection() {
    // Independent compression vectors from elements/ops.c.
    let mut prev = base(0);
    prev.prev_txid = hash("9f0b33d960801a245a8ecdc0323a218d819334c4ba5c9170d5f6467c774ce216");
    prev.vout = 0xca34_7ee4;
    let raw = RawIssuance {
        asset_entropy: hash("7cc58caf0abbe8f8303024e0cec06242d8ecf87aea820e67e112e82c870ff411"),
        inflation_keys: Amount::Blinded(false, [3; 32]),
        amount_range_proof: &[4],
        inflation_keys_range_proof: &[5],
        ..NO_ISSUANCE
    };
    let new = issuance(&prev, &raw);
    assert!(new.present && !new.reissue);
    assert_eq!(
        new.entropy,
        hash("3ef86c056d99e1040240b18713f1d03170a3d638aba4c37b8940f7ad0c8850e0")
    );
    assert!(matches!(new.asset, Amount::Explicit(0)));
    assert_eq!(new.token_id, identifier(&new.entropy, 1));
    assert_eq!(new.asset_proof, hash_bytes(&[]));
    assert_eq!(new.token_proof, hash_bytes(&[5]));
    let reissue = issuance(
        &prev,
        &RawIssuance {
            blinding_nonce: [1; 32],
            asset_entropy: [0; 32],
            amount: Amount::Blinded(true, [8; 32]),
            ..raw
        },
    );
    assert!(reissue.present && reissue.reissue);
    assert_eq!(reissue.entropy, [0; 32]);
    assert_eq!(
        reissue.asset_id,
        hash("da5698be17b9b46962335799779fbeca8ce5d491c0d26243bafef9ea1837a9d8")
    );
    assert_eq!(
        reissue.token_id,
        hash("6cd0966e8b2dee7d3eb533729e4bcaf3827db4498d67897513f5c490ae8eddfb")
    );
    assert_eq!(
        identifier(&[0; 32], 1),
        hash("18bcbf31bbb533b0f5dd237b8b751eaafe3d18255f89f2a5854e474dfb7766e1")
    );
    assert!(matches!(reissue.token, Amount::Explicit(0)));
    assert_eq!(reissue.asset_proof, hash_bytes(&[4]));
    assert_eq!(reissue.token_proof, hash_bytes(&[]));
    let none = issuance(
        &prev,
        &RawIssuance {
            blinding_nonce: [1; 32],
            ..NO_ISSUANCE
        },
    );
    assert!(!none.present && !none.reissue);
    assert_eq!(none.asset_proof, hash_bytes(&[]));
    assert_eq!(none.token_proof, hash_bytes(&[]));
}

#[test]
fn legacy_lock_maxima_scan_every_enabled_sequence() {
    let inputs = [
        input(3),
        input(0x0040_000c),
        input(0x8000_ffff),
        input(0x8040_ffff),
        input(0x0001_0009),
        input(0x0040_0001),
    ];
    for version in [0, 1, 2, u32::MAX] {
        let mut tx = view(&inputs, &[], &[]);
        tx.header.version = version;
        let cache = prepare_elements_cache(&tx, &mut []).unwrap();
        let run = cache.run(&tap(), [0; 32], 0).unwrap();
        for (get, check, max) in [
            (
                JET_BROKEN_DO_NOT_USE_TX_LOCK_DISTANCE,
                JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DISTANCE,
                9,
            ),
            (
                JET_BROKEN_DO_NOT_USE_TX_LOCK_DURATION,
                JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DURATION,
                12,
            ),
        ] {
            let limit = if version >= 2 { max } else { 0 };
            let mut cells = [0xa5; 4];
            assert_eq!(exec_elements_jet(get, &mut cells, 0, 5, &run), Ok(16));
            assert_eq!(read_uint(&cells, 5, 16), Ok(limit));
            assert_eq!(exec_elements_jet(check, &mut cells, 5, 0, &run), Ok(0));
            write_uint(&mut cells, 5, 16, limit + 1).unwrap();
            let before = cells;
            assert_eq!(
                exec_elements_jet(check, &mut cells, 5, 0, &run),
                Err(JetError::Failed)
            );
            assert_eq!(cells, before);
        }
    }
}

#[test]
fn overlapping_context_updates_and_atomic_failures() {
    use crate::jets::ctx8::write_ctx8;
    let inputs = [input(0)];
    let cache = prepare_elements_cache(&view(&inputs, &[], &[]), &mut []).unwrap();
    assert!(cache.run(&tap(), [0; 32], 1).is_err());
    assert!(
        cache
            .run(
                &TapView {
                    path: &[[0; 32]; 129],
                    ..tap()
                },
                [0; 32],
                0
            )
            .is_err()
    );
    let run = cache.run(&tap(), [0; 32], 0).unwrap();
    let mut cells = [0xa5; 174];
    for present in [false, true] {
        write_ctx8(&mut cells, 3, &stream()).unwrap();
        write_bit(&mut cells, 833, present as u8).unwrap();
        write_hash(&mut cells, 834, &[7; 32]).unwrap();
        write_hash(&mut cells, 1090, &[8; 32]).unwrap();
        write_u32(&mut cells, 1346, 0x11223344).unwrap();
        assert_eq!(
            exec_elements_jet(JET_OUTPOINT_HASH, &mut cells, 3, 9, &run),
            Ok(830)
        );
        let mut preimage = vec![present as u8];
        if present {
            preimage.extend([7; 32]);
        }
        preimage.extend([8; 32]);
        preimage.extend([0x11, 0x22, 0x33, 0x44]);
        assert_eq!(finish(read_ctx8(&cells, 9).unwrap()), hash_bytes(&preimage));
    }
    for id in JET_OUTPOINT_HASH..=JET_ANNEX_HASH {
        for len in [(1 << 61) - 1, 1 << 61] {
            let mut ctx = stream();
            ctx.bytes = len;
            write_ctx8(&mut cells, 3, &ctx).unwrap();
            let before = cells;
            assert_eq!(
                exec_elements_jet(id, &mut cells, 3, 7, &run),
                Err(JetError::Failed)
            );
            assert_eq!(cells, before);
        }
    }
    for id in JET_SIG_ALL_HASH..=JET_TRANSACTION_ID {
        for (r, w) in [(u32::MAX, 0), (0, u32::MAX)] {
            let before = cells;
            assert_eq!(
                exec_elements_jet(id, &mut cells, r, w, &run),
                Err(JetError::OutOfBounds)
            );
            assert_eq!(cells, before);
        }
    }
}

#[test]
fn confidential_cells_hash_with_the_wire_prefix_and_skip_padding() {
    use crate::jets::ctx8::write_ctx8;
    let value = 0x0102_0304_0506_0708u64;
    for (asset, amount, ap, vp, np) in [
        (
            Confidential::Explicit([4; 32]),
            Amount::Explicit(value),
            1,
            1,
            1,
        ),
        (
            Confidential::Blinded(false, [4; 32]),
            Amount::Blinded(true, [5; 32]),
            10,
            9,
            2,
        ),
        (
            Confidential::Blinded(true, [4; 32]),
            Amount::Blinded(false, [5; 32]),
            11,
            8,
            3,
        ),
    ] {
        let inputs = [prepare_input(base(0), ABSENT, asset, amount, &NO_ISSUANCE)];
        let cache = prepare_elements_cache(&view(&inputs, &[], &[]), &mut []).unwrap();
        let run = cache.run(&tap(), [0; 32], 0).unwrap();
        let mut cells = [0xff; 170];
        write_ctx8(&mut cells, 3, &stream()).unwrap();
        assert_eq!(
            exec_elements_jet(JET_CURRENT_AMOUNT, &mut cells, 0, 833, &run),
            Ok(516)
        );
        let mut preimage = vec![ap];
        preimage.extend([4; 32]);
        preimage.push(vp);
        if ap == 1 {
            assert_eq!(read_be(&cells, 833, 2), Ok(3));
            assert_eq!(cells_of(&cells, 1091, 1285), vec![1; 194]);
            preimage.extend(value.to_be_bytes());
        } else {
            assert_eq!(read_be(&cells, 833, 2), Ok(u32::from(ap & 1)));
            assert_eq!(read_be(&cells, 1091, 2), Ok(u32::from(vp & 1)));
            preimage.extend([5; 32]);
        }
        exec_elements_jet(JET_ASSET_AMOUNT_HASH, &mut cells, 3, 7, &run).unwrap();
        assert_eq!(finish(read_ctx8(&cells, 7).unwrap()), hash_bytes(&preimage));

        for present in [false, true] {
            write_ctx8(&mut cells, 3, &stream()).unwrap();
            write_bit(&mut cells, 833, present as u8).unwrap();
            exec_elements_jet(JET_CURRENT_ASSET, &mut cells, 0, 834, &run).unwrap();
            exec_elements_jet(JET_NONCE_HASH, &mut cells, 3, 7, &run).unwrap();
            let mut nonce = vec![0];
            if present {
                nonce[0] = np;
                nonce.extend([4; 32]);
            }
            assert_eq!(finish(read_ctx8(&cells, 7).unwrap()), hash_bytes(&nonce));
        }
    }
}
