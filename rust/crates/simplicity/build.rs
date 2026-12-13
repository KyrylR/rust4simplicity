// SPDX-License-Identifier: MIT OR Apache-2.0

//! Generate type-root constants and jet catalog tables from `simplicity-core`.
#![forbid(unsafe_code)]

use std::{
    env,
    fs::File,
    io::{self, Write},
    path::{Path, PathBuf},
};

use simplicity_core::{
    codec::{JET, Profile, WireNode},
    infer::{self, EMPTY_BRANCH, EMPTY_VAR, PREDEFINED},
    merkle::{tmr_prod, tmr_sum, tmr_unit},
    types::{TY_SUM, TY_UNIT, TyEntry, ty_unit_entry},
};

type Root = [u8; 32];
type Powers = [Root; 32];

const CORE_SINGLETONS: &str = "\
bip_0340_verify check_sig_verify decompress div_mod_128_64 eq_256 fe_add fe_invert fe_is_odd \
fe_is_zero fe_multiply fe_multiply_beta fe_negate fe_normalize fe_square fe_square_root \
ge_is_on_curve ge_negate gej_add gej_double gej_equiv gej_ge_add gej_ge_add_ex gej_ge_equiv \
gej_infinity gej_is_infinity gej_is_on_curve gej_negate gej_normalize gej_rescale gej_x_equiv \
gej_y_is_odd generate hash_to_curve linear_combination_1 linear_verify_1 parse_lock \
parse_sequence point_verify_1 scalar_add scalar_invert scalar_is_zero scalar_multiply \
scalar_multiply_lambda scalar_negate scalar_normalize scalar_square scale sha_256_block \
sha_256_ctx_8_add_buffer_511 sha_256_ctx_8_finalize sha_256_ctx_8_init sha_256_iv swu \
tapdata_init verify";

const CORE_W1: &str = "and or xor ch maj xor_xor complement low high some eq";
const CORE_W8: &str = "\
add full_add subtract full_subtract multiply full_multiply div_mod divide modulo divides negate \
increment full_increment decrement full_decrement one is_zero is_one le lt min max median all \
left_shift left_shift_with right_shift right_shift_with left_rotate right_rotate";
const CORE_WIDEN: &str =
    "left_pad_low left_pad_high right_pad_low right_pad_high left_extend right_extend";
const CORE_NARROW: &str = "leftmost rightmost full_left_shift full_right_shift";

const COMMON_TX: &str = "\
annex_hash build_tapbranch build_tapleaf_simplicity build_taptweak check_lock_height \
check_lock_time current_annex_hash current_index current_prev_outpoint current_script_hash \
current_script_sig_hash current_sequence input_annex_hash input_annexes_hash input_hash \
input_outpoints_hash input_prev_outpoint input_script_hash input_script_sig_hash \
input_script_sigs_hash input_scripts_hash input_sequence input_sequences_hash input_utxo_hash \
input_utxos_hash inputs_hash internal_key lock_time num_inputs num_outputs outpoint_hash \
output_hash output_script_hash output_scripts_hash outputs_hash script_cmr sig_all_hash \
tap_env_hash tapleaf_hash tapleaf_version tappath tappath_hash transaction_id tx_hash \
tx_is_final tx_lock_height tx_lock_time version";

const BITCOIN_ONLY: &str = "\
check_lock_distance check_lock_duration current_value fee input_value input_values_hash \
output_value output_values_hash total_input_value total_output_value tx_lock_distance \
tx_lock_duration";

const ELEMENTS_ONLY: &str = "\
asset_amount_hash broken_do_not_use_check_lock_distance broken_do_not_use_check_lock_duration \
broken_do_not_use_tx_lock_distance broken_do_not_use_tx_lock_duration calculate_asset \
calculate_confidential_token calculate_explicit_token calculate_issuance_entropy \
current_amount current_asset current_issuance_asset_amount current_issuance_asset_proof \
current_issuance_token_amount current_issuance_token_proof current_new_issuance_contract \
current_pegin current_reissuance_blinding current_reissuance_entropy genesis_block_hash \
input_amount input_amounts_hash input_asset input_pegin issuance issuance_asset \
issuance_asset_amount issuance_asset_amounts_hash issuance_asset_proof \
issuance_blinding_entropy_hash issuance_entropy issuance_hash issuance_range_proofs_hash \
issuance_token issuance_token_amount issuance_token_amounts_hash issuance_token_proof \
issuances_hash lbtc_asset new_issuance_contract nonce_hash output_amount output_amounts_hash \
output_asset output_is_fee output_nonce output_nonces_hash output_null_datum \
output_range_proof output_range_proofs_hash output_surjection_proof \
output_surjection_proofs_hash reissuance_blinding reissuance_entropy total_fee";

fn main() -> io::Result<()> {
    println!("cargo:rerun-if-changed=build.rs");
    let dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());

    let unit = tmr_unit();
    let mut powers = [tmr_sum(&unit, &unit); 32];
    for i in 1..powers.len() {
        powers[i] = tmr_prod(&powers[i - 1], &powers[i - 1]);
    }

    let mut buffers = [tmr_sum(&unit, &powers[3]); 16];
    for i in 1..buffers.len() {
        buffers[i] = tmr_prod(&tmr_sum(&unit, &powers[i + 3]), &buffers[i - 1]);
    }
    let ctx8 = tmr_prod(&buffers[5], &tmr_prod(&powers[6], &powers[8]));

    let fmt_roots = |rs: &[Root]| list(rs.iter().map(|r| format!("Tmr({r:?})")));
    let mut out = File::create(dir.join("type_roots.rs"))?;
    writeln!(
        out,
        "impl Tmr {{\npub const TWO_TWO_N:[Tmr;32]=[{}];\npub const BUFFER8_TWO_N_PLUS_ONE:[Tmr;16]=[{}];\npub const CTX8:Tmr=Tmr({ctx8:?});\n}}",
        fmt_roots(&powers),
        fmt_roots(&buffers),
    )?;

    let core = core_names();
    for (name, profile, common, extra) in [
        ("Core", Profile::Core(false), "", ""),
        ("Bitcoin", Profile::Bitcoin, COMMON_TX, BITCOIN_ONLY),
        ("Elements", Profile::Elements, COMMON_TX, ELEMENTS_ONLY),
    ] {
        let names = core
            .iter()
            .map(String::as_str)
            .chain(common.split_whitespace())
            .chain(extra.split_whitespace());
        write_family(&dir, name, profile, names, &powers)?;
    }

    Ok(())
}

fn core_names() -> Vec<String> {
    const WIDTHS: &[u32] = &[1, 8, 16, 32, 64];

    let mut names: Vec<String> = CORE_SINGLETONS
        .split_whitespace()
        .map(str::to_owned)
        .collect();

    for (ops, widths) in [(CORE_W1, WIDTHS), (CORE_W8, &WIDTHS[1..])] {
        for op in ops.split_whitespace() {
            names.extend(widths.iter().map(|width| format!("{op}_{width}")));
        }
    }

    for op in CORE_WIDEN.split_whitespace() {
        for (i, &from) in WIDTHS.iter().enumerate() {
            if op == "right_extend" && from == 1 {
                continue;
            }
            for to in &WIDTHS[i + 1..] {
                names.push(format!("{op}_{from}_{to}"));
            }
        }
    }

    for op in CORE_NARROW.split_whitespace() {
        for &from in &WIDTHS[1..] {
            for to in [1, 2, 4, 8, 16, 32].into_iter().take_while(|&to| to < from) {
                names.push(format!("{op}_{from}_{to}"));
            }
        }
    }

    names.extend((0..10).map(|k| format!("sha_256_ctx_8_add_{}", 1 << k)));
    names
}

fn write_family<'a>(
    dir: &Path,
    enum_name: &str,
    profile: Profile,
    names: impl Iterator<Item = &'a str>,
    powers: &Powers,
) -> io::Result<()> {
    let lower = enum_name.to_ascii_lowercase();
    let count = format!("{}_JET_COUNT", enum_name.to_ascii_uppercase());
    let mut rows: Vec<_> = names.map(|s| (to_pascal(s), s)).collect();
    rows.sort_by(|a, b| a.0.cmp(&b.0));

    let all = list(rows.iter().map(|(v, _)| format!("Self::{v}")));
    let ids = list(
        rows.iter()
            .map(|(_, s)| format!("JET_{}", s.to_ascii_uppercase())),
    );
    let spellings = list(rows.iter().map(|(_, s)| format!("{s:?}")));
    let arrows = list((0..rows.len() as u32).map(|id| {
        let (s, t) = infer_arrow(profile, id, powers);
        format!("(b{s:?},b{t:?})")
    }));
    let variants = list(rows.into_iter().map(|(variant, _)| variant));

    let mut out = File::create(dir.join(format!("{lower}_jets.rs")))?;
    writeln!(
        out,
        "#[derive(Copy,Clone,PartialEq,Eq,PartialOrd,Ord,Debug,Hash)]\npub enum {enum_name}{{{variants}}}\n\
         impl {enum_name}{{pub const ALL:[Self;{count}]=[{all}];}}\n\
         const IDS:[u32;{count}]=[{ids}];\n\
         const NAMES:[&str;{count}]=[{spellings}];\n\
         const ARROWS:[(&[u8],&[u8]);{count}]=[{arrows}];"
    )
}

fn infer_arrow(profile: Profile, id: u32, powers: &Powers) -> (String, String) {
    const V: usize = PREDEFINED as usize + 6;
    let (mut vars, mut work, mut tree) = ([EMPTY_VAR; V], [0u32; 2 * V + 2], [EMPTY_BRANCH; V]);
    let (mut tys, mut tmrs) = ([ty_unit_entry(); V + 1], [[0u8; 32]; V + 1]);
    let wire = [WireNode {
        tag: JET,
        left: id,
        right: 0,
    }];

    infer::infer_types_for(
        profile, &wire, 1, &mut vars, &mut work, &mut tree, &mut tys, &mut tmrs,
    )
    .expect("catalog jet type inference");
    let (source, target) = infer::arrow(&vars, 0).expect("jet arrow");

    let render = |index| {
        let mut out = String::new();
        fmt_ty(index, &tys, &tmrs, powers, &mut out);
        out
    };
    (render(source), render(target))
}

fn fmt_ty(idx: u32, tys: &[TyEntry], tmrs: &[Root], powers: &Powers, out: &mut String) {
    let entry = tys[idx as usize];
    let root = tmrs[idx as usize];

    match entry.tag {
        TY_UNIT => out.push('1'),
        _ if root == powers[0] => out.push('2'),
        _ if root == powers[5] => out.push('i'),
        _ if root == powers[6] => out.push('l'),
        _ if root == powers[8] => out.push('h'),
        tag => {
            out.push(if tag == TY_SUM { '+' } else { '*' });
            fmt_ty(entry.left, tys, tmrs, powers, out);
            fmt_ty(entry.right, tys, tmrs, powers, out);
        }
    }
}

fn to_pascal(s: &str) -> String {
    if s == "script_cmr" {
        return "ScriptCMR".into();
    }

    let mut out = String::with_capacity(s.len());
    for part in s.split('_') {
        if out.ends_with(|c: char| c.is_ascii_digit())
            && part.starts_with(|c: char| c.is_ascii_digit())
        {
            out.push('_');
        }

        let mut chars = part.chars();
        if let Some(c) = chars.next() {
            out.push(c.to_ascii_uppercase());
            out.push_str(chars.as_str());
        }
    }

    out
}

fn list(it: impl IntoIterator<Item = String>) -> String {
    it.into_iter().collect::<Vec<_>>().join(",")
}
