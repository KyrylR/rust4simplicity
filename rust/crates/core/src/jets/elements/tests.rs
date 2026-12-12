use super::*;
use crate::admission::{HIDDEN_BOUNDS, consensus_bounds_into};
use crate::bit_machine::{exec_into_elements, exec_into_elements_tracked};
use crate::codec::*;
use crate::jets::read_be;
use crate::sha256::{bip340_tag, hash_bytes};
use crate::test_arena::{
    Arena, ZERO_FRAME, ZERO_STEP, assemble, cells_of, check_jet_codes, check_jet_vm, hex_vec,
    hex32 as hash,
};
use crate::types::{TY_PROD, TY_SUM, TY_UNIT};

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
    let header = HeaderView {
        version: 2,
        lock_time: 0,
        txid: hash("db9a3de0b6b8cc741e4d6c8f19ce75ec0dfd0102db9cb5cd27a41a6691663a07"),
    };
    ElementsTxView {
        header,
        inputs,
        outputs,
        data,
    }
}

#[test]
fn wire_codes_catalog_and_vm() {
    check_jet_codes(
        ELEMENTS_JET_COUNT as u32,
        414,
        encode_elements_jet_code,
        decode_elements_jet_code,
    );
    fn rec_ty(bytes: &mut Vec<u8>, a: &Arena, ty: u32) {
        let t = a.tys[ty as usize];
        match t.tag {
            TY_UNIT => bytes.push(b'1'),
            TY_SUM | TY_PROD => {
                bytes.push(if t.tag == TY_SUM { b'+' } else { b'*' });
                rec_ty(bytes, a, t.left);
                rec_ty(bytes, a, t.right);
            }
            _ => panic!("bad type tag"),
        }
    }
    let inputs = [input(0)];
    let cache = prepare_elements_cache(&view(&inputs, &[], &[]), &mut []).unwrap();
    let env = cache.run(&tap(), [0; 32], 0).unwrap();
    let (mut same, mut catalog) = (Vec::new(), Vec::new());
    for id in 0..ELEMENTS_JET_COUNT as u32 {
        let i = id as usize;
        if i < core::CORE_JET_COUNT {
            let shared = core::CORE_JET_COSTS[i] == ELEMENTS_JET_COSTS[i];
            assert_eq!(core::CORE_JET_CMRS[i] == ELEMENTS_JET_CMRS[i], shared);
            if shared {
                same.push(id);
            }
        }
        let (a, src, tgt) = check_jet_vm(
            Profile::Elements,
            id,
            ELEMENTS_JET_CMRS[i],
            elements_jet_in_bits(id),
            elements_jet_out_bits(id),
            |d, src| exec_elements_jet(id, d, 0, src, &env),
            |a, p, c| {
                let (mut r, mut w, mut st) = ([ZERO_FRAME; 2], [ZERO_FRAME; 2], [ZERO_STEP]);
                exec_into_elements(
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
        let (mut wire, mut w) = ([0; 4], BitWriter::new(0));
        encode_elements_jet_code(&mut w, &mut wire, id).unwrap();
        let len = w.pos as u32;
        let code = u32::from_be_bytes(wire) >> (32 - len);
        for f in [id, code, len, src, tgt, ELEMENTS_JET_COSTS[i]] {
            catalog.extend_from_slice(&f.to_be_bytes());
        }
        catalog.extend_from_slice(&a.roots[0].cmr);
        rec_ty(&mut catalog, &a, a.nodes[0].src_ty);
        rec_ty(&mut catalog, &a, a.nodes[0].tgt_ty);
    }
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
            core::JET_CHECK_SIG_VERIFY,
        ]
    );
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
    let spk = hex_vec("1976a91448633e2c0ee9495dd3f9c43732c47f4702a362c888ac");
    let out = |val, s: &[u8]| {
        prepare_output(
            asset,
            Amount::Explicit(val),
            Confidential::None,
            s,
            &[],
            &[],
            &mut [],
            &mut 0,
        )
        .unwrap()
    };
    let outputs = [out(0x02540bd71c, &spk), out(0xce4, &[])];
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

    let redeem = |p: &[u8], wit: &[u8], count: usize, cost: u32| {
        let (a, bits, _) = assemble(Profile::Elements, p, wit, Mode::Redeem).unwrap();
        assert_eq!(a.node_len, count);
        let mut rows = vec![HIDDEN_BOUNDS; count];
        let total = consensus_bounds_into(
            &a.tys[..a.ty_len],
            &a.nodes[..count],
            &ELEMENTS_JET_COSTS,
            64,
            &mut rows,
        )
        .unwrap();
        assert_eq!(total.cost, cost);
        let mut visits = vec![0; count];
        let mut cells = vec![0; total.cells.div_ceil(8) as usize];
        let (mut r, mut w, mut st) = ([ZERO_FRAME; 16], [ZERO_FRAME; 16], [ZERO_STEP; 32]);
        exec_into_elements_tracked(
            &a.tys,
            a.ty_len,
            &a.nodes,
            &a.roots,
            count,
            count as u32 - 1,
            &bits,
            p,
            &mut cells,
            &mut r,
            &mut w,
            &mut st,
            100,
            &mut visits,
            &run,
        )
        .unwrap();
        assert_eq!(visits, vec![1; count]);
        a.roots[count - 1]
    };
    let prog = hex_vec(
        "d36900000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63470702c0e28d8810",
    );
    let wit = hex_vec(
        "00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63cb176adea9659b35a79d44c78b940b363d0d6b6356b9ac8bb1dd1fbe9ba36986",
    );
    let root = redeem(&prog, &wit, 9, 54361);
    assert_eq!(root.cmr, tap().script_cmr);
    assert_eq!(
        root.ihr,
        hash("d3a5130df6abce0651eb717a6dd04222b75176519117ec5c07bb9edbac335e1b")
    );
    assert_eq!(
        root.amr,
        hash("b1a514f785458fae8e900fef45e97fa6aa8276de181f0a9d448a10ad6c38034d")
    );
    let ver = redeem(&[0xaf, 0x80, 0x40], &[0x80], 3, 359);
    assert_eq!(
        ver.cmr,
        hash("8f48edd03b38574898622bfde2ac6484f6bc5b5bbfc5d7c03ccc9858e66130ba")
    );
    assert_eq!(
        ver.ihr,
        hash("11ad6cc3ebe8b6710c3d6f4475ca31c9e265338195bc74371cf3fd91cb40f12c")
    );
}

#[test]
fn null_data_fees_issuance_and_locks() {
    let (mut script, mut pushed) = (vec![0x6a], Vec::new());
    for op in 0..=0x60 {
        script.push(op);
        let (w, n) = match op {
            0..=0x4b => (0, op as usize),
            0x4c => (1, 2),
            0x4d => (2, 257),
            0x4e => (4, 513),
            _ => continue,
        };
        script.extend_from_slice(&(n as u32).to_le_bytes()[..w]);
        let payload = vec![op; n];
        pushed.push(hash_bytes(&payload));
        script.extend(payload);
    }
    let (mut data, mut used) = ([EMPTY_DATUM; 97], 0);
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
    for suf in [&[0x61][..], &[0x4c], &[0x4d, 1], &[0x4e, 1, 0, 0], &[2, 1]] {
        invalid = parse(&[&[0x6a, 0][..], suf].concat(), &mut data, &mut used).unwrap();
        assert!(!invalid.null_data);
    }
    assert_eq!(used, 97);
    for outs in [[all], [empty]] {
        assert!(matches!(
            prepare_elements_cache(&view(&[], &outs, &data[..96]), &mut []),
            Err(JetError::OutOfBounds)
        ));
    }
    let (outputs, inputs) = ([all, empty, invalid], [input(0)]);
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
        let c = lookup(0, op);
        match op {
            0..=0x4e => {
                assert_eq!(read_be(&c, 5, 5), Ok(24 + op.saturating_sub(0x4b)));
                assert_eq!(read_hash(&c, 10), Ok(pushed[op as usize]));
            }
            0x4f | 0x50 => assert_eq!(
                (read_be(&c, 5, 3), read_bit(&c, 261), read_bit(&c, 265)),
                (Ok(7), Ok(0), Ok((op - 0x4f) as u8))
            ),
            _ => assert_eq!(
                (read_be(&c, 5, 3), read_be(&c, 261, 5)),
                (Ok(7), Ok(16 + op - 0x51))
            ),
        }
    }
    for (i, j) in [(0, 97), (0, u32::MAX), (1, 0)] {
        assert_eq!(read_be(&lookup(i, j), 5, 2), Ok(2));
    }
    for i in [2, 3, u32::MAX] {
        assert_eq!(read_bit(&lookup(i, 0), 5), Ok(0));
    }

    // Fees use raw presence and all 32 asset bytes
    let b = [0x55; 32];
    let mut a = b;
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
    let fee = |k, n| row(Confidential::Explicit(k), Amount::Explicit(n));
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
    assert_eq!(
        (outputs[6].range, outputs[6].surjection),
        (hash_bytes(&[]), hash_bytes(&[2]))
    );
    assert_eq!(
        (outputs[7].range, outputs[7].surjection),
        (hash_bytes(&[1]), hash_bytes(&[]))
    );
    let tx = view(&inputs, &outputs, &[]);
    let mut fees = [EMPTY_FEE; 4];
    assert!(matches!(
        prepare_elements_cache(&tx, &mut fees[..3]),
        Err(JetError::OutOfBounds)
    ));
    let cache = prepare_elements_cache(&tx, &mut fees).unwrap();
    assert_eq!(
        (cache.num_fees, cache.fees[0].asset, cache.fees[1].asset),
        (2, a, b)
    );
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

    // Issuance midstates and proof selection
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
    assert!(new.present && !new.reissue && matches!(new.asset, Amount::Explicit(0)));
    assert_eq!(
        new.entropy,
        hash("3ef86c056d99e1040240b18713f1d03170a3d638aba4c37b8940f7ad0c8850e0")
    );
    assert_eq!(new.token_id, identifier(&new.entropy, 1));
    assert_eq!(
        (new.asset_proof, new.token_proof),
        (hash_bytes(&[]), hash_bytes(&[5]))
    );
    let re_raw = RawIssuance {
        blinding_nonce: [1; 32],
        asset_entropy: [0; 32],
        amount: Amount::Blinded(true, [8; 32]),
        ..raw
    };
    let re = issuance(&prev, &re_raw);
    assert!(re.present && re.reissue && matches!(re.token, Amount::Explicit(0)));
    assert_eq!(re.entropy, [0; 32]);
    assert_eq!(
        re.asset_id,
        hash("da5698be17b9b46962335799779fbeca8ce5d491c0d26243bafef9ea1837a9d8")
    );
    assert_eq!(
        re.token_id,
        hash("6cd0966e8b2dee7d3eb533729e4bcaf3827db4498d67897513f5c490ae8eddfb")
    );
    assert_eq!(
        identifier(&[0; 32], 1),
        hash("18bcbf31bbb533b0f5dd237b8b751eaafe3d18255f89f2a5854e474dfb7766e1")
    );
    assert_eq!(
        (re.asset_proof, re.token_proof),
        (hash_bytes(&[4]), hash_bytes(&[]))
    );
    let none = issuance(
        &prev,
        &RawIssuance {
            blinding_nonce: [1; 32],
            ..NO_ISSUANCE
        },
    );
    assert!(
        !none.present
            && !none.reissue
            && none.asset_proof == hash_bytes(&[])
            && none.token_proof == hash_bytes(&[])
    );

    // Legacy lock maxima scan every enabled sequence
    let lock_in = [
        3,
        0x0040_000c,
        0x8000_ffff,
        0x8040_ffff,
        0x0001_0009,
        0x0040_0001,
    ]
    .map(input);
    for ver in [0, 1, 2, u32::MAX] {
        let mut tx = view(&lock_in, &[], &[]);
        tx.header.version = ver;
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
            let lim = if ver >= 2 { max } else { 0 };
            let mut c = [0xa5; 4];
            assert_eq!(exec_elements_jet(get, &mut c, 0, 5, &run), Ok(16));
            assert_eq!(read_uint(&c, 5, 16), Ok(lim));
            assert_eq!(exec_elements_jet(check, &mut c, 5, 0, &run), Ok(0));
            write_uint(&mut c, 5, 16, lim + 1).unwrap();
            let before = c;
            assert_eq!(
                exec_elements_jet(check, &mut c, 5, 0, &run),
                Err(JetError::Failed)
            );
            assert_eq!(c, before);
        }
    }
}

#[test]
fn contexts_atomic_failures_and_confidential_cells() {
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
        let mut pre = vec![present as u8];
        if present {
            pre.extend([7; 32]);
        }
        pre.extend([8; 32]);
        pre.extend([0x11, 0x22, 0x33, 0x44]);
        assert_eq!(finish(read_ctx8(&cells, 9).unwrap()), hash_bytes(&pre));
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

    let val = 0x0102_0304_0506_0708u64;
    for (asset, amount, ap, vp, np) in [
        (
            Confidential::Explicit([4; 32]),
            Amount::Explicit(val),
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
        let mut pre = vec![ap];
        pre.extend([4; 32]);
        pre.push(vp);
        if ap == 1 {
            assert_eq!(read_be(&cells, 833, 2), Ok(3));
            assert_eq!(cells_of(&cells, 1091, 1285), vec![1; 194]);
            pre.extend(val.to_be_bytes());
        } else {
            assert_eq!(read_be(&cells, 833, 2), Ok(u32::from(ap & 1)));
            assert_eq!(read_be(&cells, 1091, 2), Ok(u32::from(vp & 1)));
            pre.extend([5; 32]);
        }
        exec_elements_jet(JET_ASSET_AMOUNT_HASH, &mut cells, 3, 7, &run).unwrap();
        assert_eq!(finish(read_ctx8(&cells, 7).unwrap()), hash_bytes(&pre));
        for present in [false, true] {
            write_ctx8(&mut cells, 3, &stream()).unwrap();
            write_bit(&mut cells, 833, present as u8).unwrap();
            exec_elements_jet(JET_CURRENT_ASSET, &mut cells, 0, 834, &run).unwrap();
            exec_elements_jet(JET_NONCE_HASH, &mut cells, 3, 7, &run).unwrap();
            let mut nonce = vec![if present { np } else { 0 }];
            if present {
                nonce.extend([4; 32]);
            }
            assert_eq!(finish(read_ctx8(&cells, 7).unwrap()), hash_bytes(&nonce));
        }
    }
}
