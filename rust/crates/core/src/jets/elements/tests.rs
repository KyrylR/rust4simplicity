use super::*;
use crate::codec::*;
use crate::jets::{ctx8::write_ctx8, read_be};
use crate::sha256::{bip340_tag, hash_bytes};
use crate::test_arena::{
    ABSENT, Arena, NO_ISSUANCE, NetEnv, cells_of, check_jet_codes, check_jet_vm, hex_vec,
    hex32 as hash, redeem_tracked,
};
use crate::types::{TY_PROD, TY_SUM, TY_UNIT};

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

fn output(
    asset: Confidential,
    amount: Amount,
    script: &[u8],
    range: &[u8],
    surjection: &[u8],
) -> ElementsOutputView {
    prepare_output(
        asset,
        amount,
        Confidential::None,
        script,
        range,
        surjection,
        &mut [],
        &mut 0,
    )
    .unwrap()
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

fn input_cache(inputs: &[ElementsInputView]) -> ElementsCache<'_> {
    prepare_elements_cache(&view(inputs, &[], &[]), &mut []).unwrap()
}

fn default_run<'a>(cache: &'a ElementsCache<'a>) -> ElementsRun<'a> {
    cache.run(&tap(), [0; 32], 0).unwrap()
}

impl ElementsRun<'_> {
    #[track_caller]
    fn check(&self, id: u32, cells: &mut [u8], r: u32, w: u32, bits: u32) {
        assert_eq!(
            exec_elements_jet(id, cells, r, w, self),
            Ok(bits),
            "jet {id}"
        );
    }

    #[track_caller]
    fn reject(&self, id: u32, cells: &mut [u8], r: u32, w: u32, error: JetError) {
        let before = cells.to_vec();
        assert_eq!(
            exec_elements_jet(id, cells, r, w, self),
            Err(error),
            "jet {id}"
        );
        assert_eq!(cells, before, "jet {id}");
    }
}

fn encode_type(bytes: &mut Vec<u8>, arena: &Arena, ty: u32) {
    let node = arena.tys[ty as usize];
    match node.tag {
        TY_UNIT => bytes.push(b'1'),
        TY_SUM | TY_PROD => {
            bytes.push(if node.tag == TY_SUM { b'+' } else { b'*' });
            encode_type(bytes, arena, node.left);
            encode_type(bytes, arena, node.right);
        }
        tag => panic!("unknown type tag {tag}"),
    }
}

// The instruction index equals the opcode, including all direct and extended push lengths.
fn null_data_script() -> (Vec<u8>, Vec<Hash>) {
    let (mut script, mut pushed) = (vec![0x6a], Vec::new());

    for op in 0..=0x60 {
        script.push(op);
        let (length_bytes, n) = match op {
            0..=0x4b => (0, op as usize),
            0x4c => (1, 2),
            0x4d => (2, 257),
            0x4e => (4, 513),
            _ => continue,
        };
        script.extend_from_slice(&(n as u32).to_le_bytes()[..length_bytes]);
        let payload = vec![op; n];
        pushed.push(hash_bytes(&payload));
        script.extend(payload);
    }

    (script, pushed)
}

fn parse(
    script: &[u8],
    data: &mut [Datum],
    used: &mut usize,
) -> Result<ElementsOutputView, JetError> {
    prepare_output(
        Confidential::None,
        Amount::None,
        Confidential::None,
        script,
        &[],
        &[],
        data,
        used,
    )
}

#[test]
fn wire_codes_catalog_and_vm() {
    check_jet_codes(
        ELEMENTS_JET_COUNT as u32,
        414,
        encode_elements_jet_code,
        decode_elements_jet_code,
    );

    let inputs = [input(0)];
    let cache = input_cache(&inputs);
    let run = default_run(&cache);
    let mut catalog = Vec::new();

    for (id, cost) in (0..).zip(ELEMENTS_JET_COSTS) {
        let (arena, src, tgt) = check_jet_vm(NetEnv::Elements(&run), id);
        let mut wire = [0; 4];
        let mut writer = BitWriter::new(0);
        encode_elements_jet_code(&mut writer, &mut wire, id).unwrap();
        let len = writer.pos as u32;
        let code = u32::from_be_bytes(wire) >> (32 - len);
        for field in [id, code, len, src, tgt, cost] {
            catalog.extend(field.to_be_bytes());
        }
        catalog.extend(arena.cmr(0));
        let node = arena.node(0);
        encode_type(&mut catalog, &arena, node.src_ty);
        encode_type(&mut catalog, &arena, node.tgt_ty);
    }

    assert_eq!(
        hash_bytes(&catalog),
        hash("808aa8f7cb4eb3a6966f3e21881da686c119b55261cca9fd3ca5bc4d33d9ed58")
    );
}

#[test]
fn elements_shares_core_roots_exactly_when_costs_match() {
    let mut shared_ids = Vec::new();

    for id in core::IDS {
        let i = id as usize;
        let shared = core::CORE_JET_COSTS[i] == ELEMENTS_JET_COSTS[i];
        assert_eq!(
            core::CORE_JET_CMRS[i] == ELEMENTS_JET_CMRS[i],
            shared,
            "jet {id}"
        );
        if shared {
            shared_ids.push(id);
        }
    }

    assert_eq!(
        shared_ids,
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
fn elements_taproot_midstates() {
    assert_eq!(TAPLEAF_MIDSTATE, bip340_tag(b"TapLeaf/elements"));
    assert_eq!(TAPBRANCH_MIDSTATE, bip340_tag(b"TapBranch/elements"));
    assert_eq!(TAPTWEAK_MIDSTATE, bip340_tag(b"TapTweak/elements"));
}

#[test]
fn tx1_hashes_and_check_sig_hash_all() {
    let asset = Confidential::Explicit(hash(
        "230f4f5d4b7c6fa845806ee4f67713459e1b69e8e60fcee2e4940c7a0d5de1b2",
    ));
    let inputs = [prepare_input(
        base(0xffff_fffe),
        ABSENT,
        asset,
        Amount::Explicit(0x0002_540b_e400),
        &NO_ISSUANCE,
    )];
    let spk = hex_vec("1976a91448633e2c0ee9495dd3f9c43732c47f4702a362c888ac");
    let outputs = [
        output(asset, Amount::Explicit(0x0002_540b_d71c), &spk, &[], &[]),
        output(asset, Amount::Explicit(0xce4), &[], &[], &[]),
    ];
    let mut fees = [EMPTY_FEE];
    let genesis = hash("0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206");

    let cache = prepare_elements_cache(&view(&inputs, &outputs, &[]), &mut fees).unwrap();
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

    let program = hex_vec(
        "d36900000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63470702c0e28d8810",
    );
    let witness = hex_vec(
        "00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63cb176adea9659b35a79d44c78b940b363d0d6b6356b9ac8bb1dd1fbe9ba36986",
    );
    let env = NetEnv::Elements(&run);

    let root = redeem_tracked(env, &program, &witness, 9, 54_361);
    assert_eq!(root.cmr, tap().script_cmr);
    assert_eq!(
        root.ihr,
        hash("d3a5130df6abce0651eb717a6dd04222b75176519117ec5c07bb9edbac335e1b")
    );
    assert_eq!(
        root.amr,
        hash("b1a514f785458fae8e900fef45e97fa6aa8276de181f0a9d448a10ad6c38034d")
    );

    let ver = redeem_tracked(env, &[0xaf, 0x80, 0x40], &[0x80], 3, 359);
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
fn malformed_scripts_consume_no_slots_even_when_storage_is_full() {
    let mut used = 0;

    for suffix in [&[0x61][..], &[0x4c], &[0x4d, 1], &[0x4e, 1, 0, 0], &[2, 1]] {
        let script = [&[0x6a, 0][..], suffix].concat();

        let invalid = parse(&script, &mut [], &mut used).unwrap();

        assert!(!invalid.null_data);
        assert_eq!(used, 0);
    }
}

#[test]
fn output_null_datum_parsing_and_lookup() {
    let (script, pushed) = null_data_script();
    let mut data = [EMPTY_DATUM; 97];
    let mut used = 0;

    assert!(matches!(
        parse(&script, &mut data[..96], &mut used),
        Err(JetError::OutOfBounds)
    ));
    assert_eq!(used, 0);

    let all = parse(&script, &mut data, &mut used).unwrap();
    let empty = parse(&[0x6a], &mut data, &mut used).unwrap();
    let invalid = parse(&[0x6a, 0, 2, 1], &mut data, &mut used).unwrap();
    assert_eq!(used, 97);
    for outs in [[all], [empty]] {
        assert!(matches!(
            prepare_elements_cache(&view(&[], &outs, &data[..96]), &mut []),
            Err(JetError::OutOfBounds)
        ));
    }

    let outputs = [all, empty, invalid];
    let inputs = [input(0)];
    let cache = prepare_elements_cache(&view(&inputs, &outputs, &data), &mut []).unwrap();
    let run = default_run(&cache);
    let lookup = |i, j| {
        let mut cells = [0xa5; 34];
        write_u32(&mut cells, 3, i).unwrap();
        write_u32(&mut cells, 35, j).unwrap();
        run.check(JET_OUTPUT_NULL_DATUM, &mut cells, 3, 5, 261);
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
}

#[test]
fn fee_aggregation_and_output_is_fee() {
    // Asset IDs that differ only in the last byte must stay in distinct fee buckets.
    let b = [0x55; 32];
    let mut a = b;
    a[31] -= 1;
    let row = |asset, amount| output(asset, amount, &[], &[1], &[2]);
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

    let inputs = [input(0)];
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
    let run = default_run(&cache);
    let mut cells = [0xa5; 33];

    for (key, n) in [(a, 11), (b, 2), ([0; 32], 0), ([255; 32], 0)] {
        write_hash(&mut cells, 5, &key).unwrap();
        run.check(JET_TOTAL_FEE, &mut cells, 5, 3, 64);
        assert_eq!(read_uint(&cells, 3, 64), Ok(n));
    }

    // A missing amount normalizes to zero for the output jet but contributes no raw fee row.
    for (i, tag) in (0..).zip([3, 3, 3, 3, 3, 2, 2, 2]) {
        write_u32(&mut cells, 5, i).unwrap();
        run.check(JET_OUTPUT_IS_FEE, &mut cells, 5, 3, 2);
        assert_eq!(read_be(&cells, 3, 2), Ok(tag));
    }
}

#[test]
fn issuance_midstates_and_proof_selection() {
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
    assert!(matches!(new.asset, Amount::Explicit(0)));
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

    assert!(re.present && re.reissue);
    assert!(matches!(re.token, Amount::Explicit(0)));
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
}

#[test]
fn a_blinding_nonce_alone_does_not_issue_an_asset() {
    let raw = RawIssuance {
        blinding_nonce: [1; 32],
        ..NO_ISSUANCE
    };

    let none = issuance(&base(0), &raw);

    assert!(!none.present && !none.reissue);
    assert_eq!(none.asset_proof, hash_bytes(&[]));
    assert_eq!(none.token_proof, hash_bytes(&[]));
}

#[test]
fn legacy_lock_maxima_scan_all_enabled_sequences() {
    let lock_in = [
        3,
        0x0040_000c,
        0x8000_ffff,
        0x8040_ffff,
        0x0001_0009,
        0x0040_0001,
    ]
    .map(input);

    for (version, distance, duration) in [(0, 0, 0), (1, 0, 0), (2, 9, 12), (u32::MAX, 9, 12)] {
        let mut tx = view(&lock_in, &[], &[]);
        tx.header.version = version;
        let cache = prepare_elements_cache(&tx, &mut []).unwrap();
        let run = default_run(&cache);

        for (get, check, limit) in [
            (
                JET_BROKEN_DO_NOT_USE_TX_LOCK_DISTANCE,
                JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DISTANCE,
                distance,
            ),
            (
                JET_BROKEN_DO_NOT_USE_TX_LOCK_DURATION,
                JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DURATION,
                duration,
            ),
        ] {
            let mut c = [0xa5; 4];

            run.check(get, &mut c, 0, 5, 16);
            assert_eq!(read_uint(&c, 5, 16), Ok(limit));
            run.check(check, &mut c, 5, 0, 0);

            write_uint(&mut c, 5, 16, limit + 1).unwrap();
            run.reject(check, &mut c, 5, 0, JetError::Failed);
        }
    }
}

#[test]
fn run_rejects_missing_inputs_and_oversized_paths() {
    let inputs = [input(0)];
    let cache = input_cache(&inputs);

    assert_eq!(cache.run(&tap(), [0; 32], 1).err(), Some(JetError::Failed));

    let too_deep = TapView {
        path: &[[0; 32]; 129],
        ..tap()
    };
    assert_eq!(
        cache.run(&too_deep, [0; 32], 0).err(),
        Some(JetError::Failed)
    );
}

#[test]
fn outpoint_hash_commits_to_the_optional_pegin_before_the_outpoint() {
    let inputs = [input(0)];
    let cache = input_cache(&inputs);
    let run = default_run(&cache);
    let mut cells = [0xa5; 174];

    for present in [false, true] {
        write_ctx8(&mut cells, 3, &stream()).unwrap();
        write_bit(&mut cells, 833, present as u8).unwrap();
        write_hash(&mut cells, 834, &[7; 32]).unwrap();
        write_hash(&mut cells, 1090, &[8; 32]).unwrap();
        write_u32(&mut cells, 1346, 0x1122_3344).unwrap();

        run.check(JET_OUTPOINT_HASH, &mut cells, 3, 9, 830);

        let mut preimage = vec![present as u8];
        if present {
            preimage.extend([7; 32]);
        }
        preimage.extend([8; 32]);
        preimage.extend([0x11, 0x22, 0x33, 0x44]);
        assert_eq!(finish(read_ctx8(&cells, 9).unwrap()), hash_bytes(&preimage));
    }
}

#[test]
fn overflow_and_invalid_cursors_leave_cells_unchanged() {
    let inputs = [input(0)];
    let cache = input_cache(&inputs);
    let run = default_run(&cache);
    let mut cells = [0xa5; 174];

    for id in JET_OUTPOINT_HASH..=JET_ANNEX_HASH {
        for len in [(1 << 61) - 1, 1 << 61] {
            let mut ctx = stream();
            ctx.bytes = len;
            write_ctx8(&mut cells, 3, &ctx).unwrap();

            run.reject(id, &mut cells, 3, 7, JetError::Failed);
        }
    }

    for id in JET_SIG_ALL_HASH..=JET_TRANSACTION_ID {
        for (r, w) in [(u32::MAX, 0), (0, u32::MAX)] {
            run.reject(id, &mut cells, r, w, JetError::OutOfBounds);
        }
    }
}

#[test]
fn confidential_asset_amount_and_nonce_hashes() {
    let val = 0x0102_0304_0506_0708u64;

    for (asset, amount, [asset_prefix, value_prefix, nonce_prefix]) in [
        (
            Confidential::Explicit([4; 32]),
            Amount::Explicit(val),
            [1, 1, 1],
        ),
        (
            Confidential::Blinded(false, [4; 32]),
            Amount::Blinded(true, [5; 32]),
            [10, 9, 2],
        ),
        (
            Confidential::Blinded(true, [4; 32]),
            Amount::Blinded(false, [5; 32]),
            [11, 8, 3],
        ),
    ] {
        let inputs = [prepare_input(base(0), ABSENT, asset, amount, &NO_ISSUANCE)];
        let cache = input_cache(&inputs);
        let run = default_run(&cache);
        let mut cells = [0xff; 170];
        write_ctx8(&mut cells, 3, &stream()).unwrap();

        run.check(JET_CURRENT_AMOUNT, &mut cells, 0, 833, 516);
        let mut preimage = [&[asset_prefix][..], &[4; 32], &[value_prefix]].concat();
        match amount {
            Amount::Explicit(_) => {
                assert_eq!(read_be(&cells, 833, 2), Ok(3));
                assert_eq!(cells_of(&cells, 1091, 1285), [1; 194]);
                preimage.extend(val.to_be_bytes());
            }
            Amount::Blinded(..) => {
                assert_eq!(read_be(&cells, 833, 2), Ok(u32::from(asset_prefix & 1)));
                assert_eq!(read_be(&cells, 1091, 2), Ok(u32::from(value_prefix & 1)));
                preimage.extend([5; 32]);
            }
            Amount::None => unreachable!(),
        }

        run.check(JET_ASSET_AMOUNT_HASH, &mut cells, 3, 7, 830);
        assert_eq!(finish(read_ctx8(&cells, 7).unwrap()), hash_bytes(&preimage));

        let nonce = [&[nonce_prefix][..], &[4; 32]].concat();
        for (tag, nonce) in [(0, &[0][..]), (1, nonce.as_slice())] {
            write_ctx8(&mut cells, 3, &stream()).unwrap();
            write_bit(&mut cells, 833, tag).unwrap();

            run.check(JET_CURRENT_ASSET, &mut cells, 0, 834, 258);
            run.check(JET_NONCE_HASH, &mut cells, 3, 7, 830);

            assert_eq!(finish(read_ctx8(&cells, 7).unwrap()), hash_bytes(nonce));
        }
    }
}
