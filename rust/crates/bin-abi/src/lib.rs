//! C ABI for the Track B proofs of [`simplicity_core`].
//!
//! These wrappers adapt raw pointers, register layouts and status codes to the core API.
//! `just bin-build` links the `aarch64-unknown-none-softfloat` crate into a relocation-free ELF.
//! The proofs in `proofs/lean-bin/` relate its `r4s_*` symbols to `SimplicityCore/Spec/`.
//! Hax extracts the core crate separately.

#![cfg_attr(not(test), no_std)]

use simplicity_core::analysis::{self, NodeBounds};
use simplicity_core::bit_machine;
use simplicity_core::jets::{core as jet, secp256k1 as secp};
use simplicity_core::merkle;
use simplicity_core::node::Node;
use simplicity_core::sha256::{self, Compress};
use simplicity_core::types::{self, TyEntry};

type Fe = [u32; 8];

/// Route in-place hashing through the verified [`r4s_sha256_compress`] symbol.
pub struct Linked;

/// A `2 × 2^32` jet result in `x0` with the carry in the low word and the sum in the high word.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CarryWord {
    /// The carry, `0` or `1`.
    pub carry: u32,
    /// The low 32 bits of the sum.
    pub word: u32,
}

/// Bare-metal builds abort on panic.
/// The proved symbols have no panic paths.
#[cfg(all(not(test), target_os = "none"))]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    loop {}
}

/// [`sha256::ch`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_ch(x: u32, y: u32, z: u32) -> u32 {
    sha256::ch(x, y, z)
}

/// [`sha256::maj`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_maj(x: u32, y: u32, z: u32) -> u32 {
    sha256::maj(x, y, z)
}

/// [`sha256::bsig0`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_bsig0(x: u32) -> u32 {
    sha256::bsig0(x)
}

/// [`sha256::bsig1`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_bsig1(x: u32) -> u32 {
    sha256::bsig1(x)
}

/// [`sha256::ssig0`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_ssig0(x: u32) -> u32 {
    sha256::ssig0(x)
}

/// [`sha256::ssig1`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_sha256_ssig1(x: u32) -> u32 {
    sha256::ssig1(x)
}

/// Write the result of [`sha256::round`] to `*out`.
///
/// # Safety
///
/// Both pointers must be 4-byte aligned and valid for a read of `*state` and a write of `*out` respectively.
/// The buffers may overlap because the round reads all eight words before writing any output.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_sha256_round(
    state: *const [u32; 8],
    k: u32,
    w: u32,
    out: *mut [u32; 8],
) {
    // The caller guarantees aligned buffers, and the right-hand side copies the state before the store.
    unsafe { *out = sha256::round(*state, k, w) }
}

/// Update `*state` with [`sha256::compress_into`].
///
/// The caller supplies an exclusive, 4-byte-aligned state and a disjoint 64-byte block.
/// Disabling inlining keeps the `bl` instruction in callers that use [`Linked`].
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    sha256::compress_into(state, block);
}

impl Compress for Linked {
    #[inline(always)]
    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        r4s_sha256_compress(state, block);
    }
}

/// Write the big-endian state from [`sha256::compress_2x32_into`] to `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_compress_2x32(
    iv: &[u32; 8],
    left: &[u8; 32],
    right: &[u8; 32],
    out: &mut [u8; 32],
) {
    sha256::compress_2x32_into::<Linked>(iv, left, right, out);
}

/// Write the big-endian state from [`sha256::compress_half_into`] to `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_compress_half(iv: &[u32; 8], right: &[u8; 32], out: &mut [u8; 32]) {
    sha256::compress_half_into::<Linked>(iv, right, out);
}

/// [`merkle::tmr_sum`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_tmr_sum(a: &[u8; 32], b: &[u8; 32], out: &mut [u8; 32]) {
    merkle::tmr_sum_into::<Linked>(a, b, out);
}

/// [`merkle::tmr_prod`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_tmr_prod(a: &[u8; 32], b: &[u8; 32], out: &mut [u8; 32]) {
    merkle::tmr_prod_into::<Linked>(a, b, out);
}

/// [`merkle::cmr_comp`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_cmr_comp(left: &[u8; 32], right: &[u8; 32], out: &mut [u8; 32]) {
    merkle::cmr_comp_into::<Linked>(left, right, out);
}

/// [`merkle::cmr_injl`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_cmr_injl(child: &[u8; 32], out: &mut [u8; 32]) {
    merkle::cmr_injl_into::<Linked>(child, out);
}

/// [`merkle::ihr_finalize`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_ihr_finalize(imr: &[u8; 32], a: &[u8; 32], b: &[u8; 32], out: &mut [u8; 32]) {
    merkle::ihr_finalize_into::<Linked>(imr, a, b, out);
}

/// [`merkle::amr_comp`] into `*out`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_amr_comp(
    a: &[u8; 32],
    b: &[u8; 32],
    c: &[u8; 32],
    left: &[u8; 32],
    right: &[u8; 32],
    out: &mut [u8; 32],
) {
    merkle::amr_comp_into::<Linked>(a, b, c, left, right, out);
}

/// Store the value and return zero on success.
/// On failure return the [`types::TyError`] discriminant and leave `*out` unchanged.
#[inline(always)]
fn ty_result(r: Result<u32, types::TyError>, out: &mut u32) -> u32 {
    match r {
        Ok(v) => {
            *out = v;
            0
        }
        Err(e) => e as u32,
    }
}

/// Query [`types::ty_bit_width`] for `tys[idx]` in the live prefix `tys[..len]`.
/// Success stores the width in `*out` and returns zero.
/// Failure returns the [`types::TyError`] discriminant and leaves `*out` unchanged.
///
/// # Safety
///
/// `tys` must be non-null, 4-byte aligned and readable for `tys_len` consecutive [`TyEntry`] values.
/// The slice must remain unmodified for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_ty_bit_width(
    tys: *const TyEntry,
    tys_len: usize,
    len: usize,
    idx: u32,
    out: &mut u32,
) -> u32 {
    // The caller guarantees the pointer validity described above.
    let tys = unsafe { core::slice::from_raw_parts(tys, tys_len) };
    ty_result(types::ty_bit_width(tys, len, idx), out)
}

/// Query [`types::ty_pad_left`] for `tys[idx]` using the status convention of [`r4s_ty_bit_width`].
///
/// # Safety
///
/// The slice must meet the requirements of [`r4s_ty_bit_width`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_ty_pad_left(
    tys: *const TyEntry,
    tys_len: usize,
    len: usize,
    idx: u32,
    out: &mut u32,
) -> u32 {
    // The caller guarantees the same slice validity as for `r4s_ty_bit_width`.
    let tys = unsafe { core::slice::from_raw_parts(tys, tys_len) };
    ty_result(types::ty_pad_left(tys, len, idx), out)
}

/// Query [`types::ty_pad_right`] for `tys[idx]` using the status convention of [`r4s_ty_bit_width`].
///
/// # Safety
///
/// The slice must meet the requirements of [`r4s_ty_bit_width`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_ty_pad_right(
    tys: *const TyEntry,
    tys_len: usize,
    len: usize,
    idx: u32,
    out: &mut u32,
) -> u32 {
    // The caller guarantees the same slice validity as for `r4s_ty_bit_width`.
    let tys = unsafe { core::slice::from_raw_parts(tys, tys_len) };
    ty_result(types::ty_pad_right(tys, len, idx), out)
}

/// `(carry, word)` as a [`CarryWord`].
#[inline(always)]
fn carry_word((carry, word): (bool, u32)) -> CarryWord {
    CarryWord {
        carry: u32::from(carry),
        word,
    }
}

/// Run the `verify` jet on one cell.
/// Return one on success and zero when the input is zero and the jet aborts.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_verify(bit: u32) -> u32 {
    u32::from(jet::jet_verify(bit != 0))
}

/// [`jet::jet_add_32`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_add_32(x: u32, y: u32) -> CarryWord {
    carry_word(jet::jet_add_32(x, y))
}

/// [`jet::jet_full_add_32`] with carry-in `c != 0`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_full_add_32(c: u32, x: u32, y: u32) -> CarryWord {
    carry_word(jet::jet_full_add_32(c != 0, x, y))
}

/// [`jet::jet_eq_32`] as `0` or `1`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_eq_32(x: u32, y: u32) -> u32 {
    u32::from(jet::jet_eq_32(x, y))
}

/// [`jet::jet_and_32`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_and_32(x: u32, y: u32) -> u32 {
    jet::jet_and_32(x, y)
}

/// [`jet::jet_or_32`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_or_32(x: u32, y: u32) -> u32 {
    jet::jet_or_32(x, y)
}

/// [`jet::jet_xor_32`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_xor_32(x: u32, y: u32) -> u32 {
    jet::jet_xor_32(x, y)
}

/// [`jet::jet_ch_32`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_ch_32(x: u32, y: u32, z: u32) -> u32 {
    jet::jet_ch_32(x, y, z)
}

/// [`jet::jet_maj_32`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_maj_32(x: u32, y: u32, z: u32) -> u32 {
    jet::jet_maj_32(x, y, z)
}

/// Write [`sha256::IV`] to `*out` with [`jet::jet_sha_256_iv_into`].
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_sha_256_iv(out: &mut [u32; 8]) {
    jet::jet_sha_256_iv_into(out);
}

/// Copy `*h` into `*out` and apply [`r4s_sha256_compress`] via [`jet::jet_sha_256_block_into`].
/// Return status zero.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_jet_sha_256_block(h: &[u32; 8], block: &[u8; 64], out: &mut [u32; 8]) -> u32 {
    jet::jet_sha_256_block_into::<Linked>(h, block, out);
    0
}

/// Read one cell with [`bit_machine::get_bit`].
/// Success stores zero or one in `*out` and returns zero.
/// Failure returns the [`bit_machine::ExecError`] discriminant and leaves `*out` unchanged.
///
/// # Safety
///
/// `cells` must be non-null and readable for `len` bytes.
/// The slice must remain unmodified for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_get_bit(cells: *const u8, len: usize, pos: u32, out: &mut u32) -> u32 {
    // The caller guarantees the pointer validity described above.
    let cells = unsafe { core::slice::from_raw_parts(cells, len) };

    match bit_machine::get_bit(cells, pos) {
        Ok(b) => {
            *out = u32::from(b);
            0
        }
        Err(e) => e as u32,
    }
}

/// Write one cell with [`bit_machine::set_bit`] and return zero.
/// On failure return the [`bit_machine::ExecError`] discriminant without writing.
///
/// # Safety
///
/// `cells` must be non-null and valid for exclusive access to `len` bytes throughout the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_set_bit(cells: *mut u8, len: usize, pos: u32, bit: u8) -> u32 {
    // The caller guarantees the pointer validity described above.
    let cells = unsafe { core::slice::from_raw_parts_mut(cells, len) };

    match bit_machine::set_bit(cells, pos, bit) {
        Ok(()) => 0,
        Err(e) => e as u32,
    }
}

/// [`analysis::is_consensus_cost_valid`] as `0` or `1`.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_is_consensus_cost_valid(cost: u32) -> u32 {
    u32::from(analysis::is_consensus_cost_valid(cost))
}

/// Store the value and return zero on success.
/// On failure return the [`analysis::AnalysisError`] discriminant and leave `*out` unchanged.
#[inline(always)]
fn analysis_result(r: Result<u32, analysis::AnalysisError>, out: &mut u32) -> u32 {
    match r {
        Ok(v) => {
            *out = v;
            0
        }
        Err(e) => e as u32,
    }
}

/// Store [`analysis::total_frames`] in `*out` and return zero.
/// On failure return the [`analysis::AnalysisError`] discriminant and leave `*out` unchanged.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_total_frames(b: &NodeBounds, out: &mut u32) -> u32 {
    analysis_result(analysis::total_frames(*b), out)
}

/// Compute [`analysis::total_cells`] for `*node` and bounds `*b` over `tys[..ty_len]`.
/// Use the same status and output convention as [`r4s_total_frames`].
///
/// # Safety
///
/// The slice must meet the requirements of [`r4s_ty_bit_width`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn r4s_total_cells(
    tys: *const TyEntry,
    tys_len: usize,
    ty_len: usize,
    node: &Node,
    b: &NodeBounds,
    out: &mut u32,
) -> u32 {
    // The caller guarantees the pointer validity described above.
    let tys = unsafe { core::slice::from_raw_parts(tys, tys_len) };
    analysis_result(analysis::total_cells(tys, ty_len, *node, *b), out)
}

/// [`secp::FE_NORMALIZE`] on little-endian limbs.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_fe_normalize(x: &[u32; 8], out: &mut [u32; 8]) {
    *out = secp::FE_NORMALIZE(*x);
}

/// [`secp::FE_NEGATE`] on little-endian limbs.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_fe_negate(x: &[u32; 8], out: &mut [u32; 8]) {
    *out = secp::FE_NEGATE(*x);
}

/// [`secp::FE_ADD`] on little-endian limbs.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_fe_add(x: &[u32; 8], y: &[u32; 8], out: &mut [u32; 8]) {
    *out = secp::FE_ADD(*x, *y);
}

/// [`secp::FE_MULTIPLY`] on little-endian limbs.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_fe_multiply(x: &[u32; 8], y: &[u32; 8], out: &mut [u32; 8]) {
    *out = secp::FE_MULTIPLY(*x, *y);
}

/// [`secp::FE_SQUARE`] on little-endian limbs.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_fe_square(x: &[u32; 8], out: &mut [u32; 8]) {
    *out = secp::FE_SQUARE(*x);
}

/// [`secp::FE_IS_ZERO`] on little-endian limbs, returning zero or one.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_fe_is_zero(x: &[u32; 8]) -> u32 {
    u32::from(secp::FE_IS_ZERO(*x))
}

/// [`secp::FE_IS_ODD`] on little-endian limbs, returning zero or one.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_fe_is_odd(x: &[u32; 8]) -> u32 {
    u32::from(secp::FE_IS_ODD(*x))
}

/// [`secp::SCALAR_NORMALIZE`] on little-endian limbs.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_scalar_normalize(x: &[u32; 8], out: &mut [u32; 8]) {
    *out = secp::SCALAR_NORMALIZE(*x);
}

/// [`secp::SCALAR_NEGATE`] on little-endian limbs.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_scalar_negate(x: &[u32; 8], out: &mut [u32; 8]) {
    *out = secp::SCALAR_NEGATE(*x);
}

/// [`secp::SCALAR_ADD`] on little-endian limbs.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_scalar_add(x: &[u32; 8], y: &[u32; 8], out: &mut [u32; 8]) {
    *out = secp::SCALAR_ADD(*x, *y);
}

/// [`secp::SCALAR_IS_ZERO`] on little-endian limbs, returning zero or one.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_scalar_is_zero(x: &[u32; 8]) -> u32 {
    u32::from(secp::SCALAR_IS_ZERO(*x))
}

impl secp::Field for Linked {
    #[inline(always)]
    fn normalize(x: &Fe, out: &mut Fe) {
        r4s_fe_normalize(x, out)
    }

    #[inline(always)]
    fn add_into(x: &Fe, y: &Fe, out: &mut Fe) {
        r4s_fe_add(x, y, out)
    }

    #[inline(always)]
    fn mul_into(x: &Fe, y: &Fe, out: &mut Fe) {
        r4s_fe_multiply(x, y, out)
    }

    #[inline(always)]
    fn neg_into(x: &Fe, out: &mut Fe) {
        r4s_fe_negate(x, out)
    }

    #[inline(always)]
    fn is_zero(x: &Fe) -> bool {
        r4s_fe_is_zero(x) != 0
    }

    #[inline(always)]
    fn sq(x: Fe) -> Fe {
        let mut out = [0; 8];
        r4s_fe_square(&x, &mut out);
        out
    }

    #[inline(always)]
    fn mul(x: Fe, y: Fe) -> Fe {
        let mut out = [0; 8];
        r4s_fe_multiply(&x, &y, &mut out);
        out
    }

    #[inline(always)]
    fn add(x: Fe, y: Fe) -> Fe {
        let mut out = [0; 8];
        r4s_fe_add(&x, &y, &mut out);
        out
    }

    #[inline(always)]
    fn neg(x: Fe) -> Fe {
        let mut out = [0; 8];
        r4s_fe_negate(&x, &mut out);
        out
    }
}

/// Test whether the Jacobian Z coordinate reduces to zero.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_gej_is_infinity(a: &[[u32; 8]; 3]) -> u32 {
    u32::from(secp::gej_is_infinity::<Linked>(a))
}

/// Negate a Jacobian point, reducing all three coordinates.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_gej_negate(a: &[[u32; 8]; 3], out: &mut [[u32; 8]; 3]) {
    secp::gej_negate::<Linked>(a, out)
}

/// Test the affine curve equation, returning zero or one.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_ge_is_on_curve(a: &[[u32; 8]; 2]) -> u32 {
    u32::from(secp::ge_is_on_curve::<Linked>(a))
}

/// Double a Jacobian point in the jet's observable coordinate system.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_gej_double(a: &[[u32; 8]; 3], out: &mut [[u32; 8]; 3]) {
    secp::gej_double::<Linked>(a, out)
}

impl secp::Curve for Linked {
    #[inline(always)]
    fn double(a: &[Fe; 3], out: &mut [Fe; 3]) {
        r4s_gej_double(a, out)
    }

    #[inline(always)]
    fn negate(a: &[Fe; 3], out: &mut [Fe; 3]) {
        r4s_gej_negate(a, out)
    }

    #[inline(always)]
    fn sum(a: &[Fe; 3], b: &[Fe; 3], out: &mut [Fe; 4]) {
        r4s_gej_add(a, b, out)
    }

    #[inline(always)]
    fn mixed(a: &[Fe; 3], b: &[Fe; 2], out: &mut [Fe; 4]) {
        r4s_gej_add_ge(a, b, out)
    }
}

/// Add two Jacobian points.
/// The output is the Z ratio followed by X, Y, Z.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_gej_add(a: &[Fe; 3], b: &[Fe; 3], out: &mut [Fe; 4]) {
    secp::gej_add::<Linked>(a, b, out)
}

/// Add an affine point.
/// The output is the Z ratio followed by X, Y, Z.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_gej_add_ge(a: &[Fe; 3], b: &[Fe; 2], out: &mut [Fe; 4]) {
    secp::gej_add_ge::<Linked>(a, b, out)
}

/// Test Jacobian equivalence, returning zero or one.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_gej_equiv(a: &[Fe; 3], b: &[Fe; 3]) -> u32 {
    u32::from(secp::gej_equiv::<Linked, 3>(
        a,
        b,
        <Linked as secp::Curve>::sum,
    ))
}

/// Test Jacobian-affine equivalence, returning zero or one.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_gej_ge_equiv(a: &[Fe; 3], b: &[Fe; 2]) -> u32 {
    u32::from(secp::gej_equiv::<Linked, 2>(
        a,
        b,
        <Linked as secp::Curve>::mixed,
    ))
}

/// Multiply a field element by the secp256k1 endomorphism constant β.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_fe_multiply_beta(x: &Fe, out: &mut Fe) {
    r4s_fe_multiply(x, &secp::BETA, out)
}

/// Multiply two 256-bit integers modulo the secp256k1 group order.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn r4s_scalar_multiply(x: &Fe, y: &Fe, out: &mut Fe) {
    // Copy individual limbs so the soft-float build needs no external `memcpy` for the aggregate.
    let copy = |a: &Fe| [a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]];
    *out = copy(&secp::SCALAR_MULTIPLY(copy(x), copy(y)));
}

/// Square a scalar using the linked multiplier.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_scalar_square(x: &Fe, out: &mut Fe) {
    r4s_scalar_multiply(x, x, out)
}

/// Multiply a scalar by the secp256k1 endomorphism eigenvalue λ.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_scalar_multiply_lambda(x: &Fe, out: &mut Fe) {
    r4s_scalar_multiply(x, &secp::LAMBDA, out)
}

/// Rescale a Jacobian point by c, including its observable coordinates at infinity.
#[unsafe(no_mangle)]
pub extern "C" fn r4s_gej_rescale(a: &[Fe; 3], c: &Fe, out: &mut [Fe; 3]) {
    let mut square = [0; 8];
    let mut cube = [0; 8];

    r4s_fe_square(c, &mut square);
    r4s_fe_multiply(&square, c, &mut cube);

    r4s_fe_multiply(&a[0], &square, &mut out[0]);
    r4s_fe_multiply(&a[1], &cube, &mut out[1]);
    r4s_fe_multiply(&a[2], c, &mut out[2]);
}

#[cfg(test)]
mod tests {
    use super::*;

    type Export = unsafe extern "C" fn(*const TyEntry, usize, usize, u32, &mut u32) -> u32;
    type Core = fn(&[TyEntry], usize, u32) -> Result<u32, types::TyError>;

    const ZERO: Fe = [0; 8];
    const ONE: Fe = [1, 0, 0, 0, 0, 0, 0, 0];
    const MAX: Fe = [u32::MAX; 8];
    const FIELD_PRIME: Fe = [
        0xffff_fc2f,
        0xffff_fffe,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
    ];
    const GROUP_ORDER: Fe = [
        0xd036_4141,
        0xbfd2_5e8c,
        0xaf48_a03b,
        0xbaae_dce6,
        0xffff_fffe,
        u32::MAX,
        u32::MAX,
        u32::MAX,
    ];
    const CASES: [(Export, Core); 3] = [
        (r4s_ty_bit_width, types::ty_bit_width),
        (r4s_ty_pad_left, types::ty_pad_left),
        (r4s_ty_pad_right, types::ty_pad_right),
    ];
    const WORDS: [u32; 7] = [0, 1, 2, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff];

    fn predecessor(mut limbs: Fe) -> Fe {
        limbs[0] -= 1;
        limbs
    }

    // Jets read big-endian frames.
    // The ABI takes the least significant limb first.
    fn frame(point: &[Fe]) -> Vec<u8> {
        point
            .iter()
            .flat_map(|coordinate| coordinate.iter().rev())
            .flat_map(|word| word.to_be_bytes())
            .collect()
    }

    #[track_caller]
    fn check_jet(id: u32, input: &[Fe], expected: &[Fe]) {
        let mut cells = frame(input);
        let bits = expected.len() as u32 * 256;

        assert_eq!(
            jet::exec_core_jet(id, &mut cells, 0, 0),
            Ok(bits),
            "jet {id}"
        );
        assert_eq!(frame(expected), cells[..expected.len() * 32], "jet {id}");
    }

    #[track_caller]
    fn check_predicate(id: u32, input: &[Fe], expected: u32) {
        let mut cells = frame(input);

        assert_eq!(jet::exec_core_jet(id, &mut cells, 0, 0), Ok(1), "jet {id}");
        assert_eq!(expected, u32::from(cells[0] >> 7), "jet {id}");
    }

    fn abc_block() -> [u8; 64] {
        let mut block = [0; 64];
        block[..4].copy_from_slice(b"abc\x80");
        block[63] = 24;
        block
    }

    #[test]
    fn sha256_word_exports_match_core() {
        let (x, y, z) = (0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372);

        assert_eq!(r4s_sha256_ch(x, y, z), sha256::ch(x, y, z));
        assert_eq!(r4s_sha256_maj(x, y, z), sha256::maj(x, y, z));
        assert_eq!(r4s_sha256_bsig0(x), sha256::bsig0(x));
        assert_eq!(r4s_sha256_bsig1(x), sha256::bsig1(x));
        assert_eq!(r4s_sha256_ssig0(x), sha256::ssig0(x));
        assert_eq!(r4s_sha256_ssig1(x), sha256::ssig1(x));
    }

    #[test]
    fn field_and_scalar_boundaries() {
        type Unary = extern "C" fn(&Fe, &mut Fe);
        type Binary = extern "C" fn(&Fe, &Fe, &mut Fe);
        type Predicate = extern "C" fn(&Fe) -> u32;

        let cases: [(Fe, Unary, Unary, Binary, Predicate); 2] = [
            (
                FIELD_PRIME,
                r4s_fe_normalize,
                r4s_fe_negate,
                r4s_fe_add,
                r4s_fe_is_zero,
            ),
            (
                GROUP_ORDER,
                r4s_scalar_normalize,
                r4s_scalar_negate,
                r4s_scalar_add,
                r4s_scalar_is_zero,
            ),
        ];

        for (modulus, normalize, negate, add, is_zero) in cases {
            let mut out = MAX;

            normalize(&modulus, &mut out);
            assert_eq!(out, ZERO);
            assert_eq!(is_zero(&modulus), 1);
            assert_eq!(is_zero(&ONE), 0);

            add(&modulus, &ONE, &mut out);
            assert_eq!(out, ONE);
            negate(&modulus, &mut out);
            assert_eq!(out, ZERO);

            // Adding two canonical minus ones carries beyond bit 255.
            let minus_one = predecessor(modulus);
            negate(&ONE, &mut out);
            assert_eq!(out, minus_one);
            add(&minus_one, &minus_one, &mut out);
            assert_eq!(out, predecessor(minus_one));
        }

        assert_eq!(r4s_fe_is_odd(&FIELD_PRIME), 0);
        assert_eq!(r4s_fe_is_odd(&ONE), 1);
    }

    #[test]
    fn field_products() {
        let mut out = MAX;
        let minus_one = predecessor(FIELD_PRIME);

        r4s_fe_multiply(&FIELD_PRIME, &minus_one, &mut out);
        assert_eq!(out, ZERO);
        r4s_fe_square(&minus_one, &mut out);
        assert_eq!(out, ONE);

        // 2^256 - 1 reduces to 2^32 + 976.
        // Exercise the full carry chain with coincident read-only operands and a noncanonical input.
        let square = [976 * 976, 2 * 976, 1, 0, 0, 0, 0, 0];
        r4s_fe_multiply(&MAX, &MAX, &mut out);
        assert_eq!(out, square);

        out.fill(0);
        r4s_fe_square(&MAX, &mut out);
        assert_eq!(out, square);

        let x = [1, 0, 0, 0, 0, 0, 0, 1 << 31];
        let y = [17, 0, 0, 0, 0, 0, 0, 1];
        r4s_fe_multiply(&x, &y, &mut out);
        assert_eq!(out, [0x226a, 9, 0, 0, 0, 0, 1 << 31, 0x1e9]);

        r4s_fe_multiply(&x, &[0; 8], &mut out);
        assert_eq!(out, [0; 8]);
    }

    #[test]
    fn scalar_products_and_endomorphisms_match_core_jets() {
        let minus_one = predecessor(GROUP_ORDER);
        let operands = [ZERO, ONE, minus_one, GROUP_ORDER, MAX, secp::LAMBDA];
        let mut out = [0; 8];

        for x in operands {
            for y in operands {
                r4s_scalar_multiply(&x, &y, &mut out);
                check_jet(jet::JET_SCALAR_MULTIPLY, &[x, y], &[out]);
            }

            let unary: [(_, extern "C" fn(&Fe, &mut Fe)); 3] = [
                (jet::JET_FE_MULTIPLY_BETA, r4s_fe_multiply_beta),
                (jet::JET_SCALAR_SQUARE, r4s_scalar_square),
                (jet::JET_SCALAR_MULTIPLY_LAMBDA, r4s_scalar_multiply_lambda),
            ];
            for (id, op) in unary {
                op(&x, &mut out);
                check_jet(id, &[x], &[out]);
            }
        }

        r4s_scalar_square(&minus_one, &mut out);
        assert_eq!(out, ONE);
    }

    #[test]
    fn curve_exports_match_core_jets() {
        let gx = [
            0x16f81798, 0x59f2815b, 0x2dce28d9, 0x029bfcdb, 0xce870b07, 0x55a06295, 0xf9dcbbac,
            0x79be667e,
        ];
        let gy = [
            0xfb10d4b8, 0x9c47d08f, 0xa6855419, 0xfd17b448, 0x0e1108a8, 0x5da4fbfc, 0x26a3c465,
            0x483ada77,
        ];

        assert_eq!(r4s_ge_is_on_curve(&[gx, gy]), 1);
        assert_eq!(r4s_ge_is_on_curve(&[gx, ZERO]), 0);

        for a in [
            [gx, gy, ONE],
            [gx, gy, ZERO],
            [MAX, gy, FIELD_PRIME],
            [gx, ZERO, ONE],
            [FIELD_PRIME, MAX, gy],
            [MAX; 3],
        ] {
            for (id, bit) in [
                (jet::JET_GEJ_IS_INFINITY, r4s_gej_is_infinity(&a)),
                (jet::JET_GE_IS_ON_CURVE, r4s_ge_is_on_curve(&[a[0], a[1]])),
            ] {
                check_predicate(id, &a, bit);
            }

            for c in [ZERO, ONE, FIELD_PRIME, MAX, gx] {
                let mut scaled = [MAX; 3];
                r4s_gej_rescale(&a, &c, &mut scaled);
                check_jet(jet::JET_GEJ_RESCALE, &[a[0], a[1], a[2], c], &scaled);
            }

            let mut neg = [MAX; 3];
            let mut dbl = [MAX; 3];
            r4s_gej_negate(&a, &mut neg);
            r4s_gej_double(&a, &mut dbl);
            check_jet(jet::JET_GEJ_NEGATE, &a, &neg);
            check_jet(jet::JET_GEJ_DOUBLE, &a, &dbl);
        }

        let g = [gx, gy, ONE];
        let mut minus_g = [ZERO; 3];
        r4s_gej_negate(&g, &mut minus_g);
        let mut twice_g = [ZERO; 3];
        r4s_gej_double(&g, &mut twice_g);

        let two = [2, 0, 0, 0, 0, 0, 0, 0];
        let mut scaled = [ZERO, ZERO, two];
        r4s_fe_multiply(&gx, &[4, 0, 0, 0, 0, 0, 0, 0], &mut scaled[0]);
        r4s_fe_multiply(&gy, &[8, 0, 0, 0, 0, 0, 0, 0], &mut scaled[1]);

        let mut p1 = FIELD_PRIME;
        p1[0] += 1;

        for (a, b) in [
            ([MAX, gy, FIELD_PRIME], g),
            (g, [MAX, gy, FIELD_PRIME]),
            ([ONE, gy, FIELD_PRIME], [MAX, gx, ZERO]),
            (g, g),
            (g, minus_g),
            (scaled, g),
            (g, scaled),
            (scaled, minus_g),
            (twice_g, g),
            (g, twice_g),
            ([MAX; 3], [p1, MAX, p1]),
            ([p1, FIELD_PRIME, p1], [ONE, ZERO, ONE]),
        ] {
            let q = [b[0], b[1]];
            let input = [a[0], a[1], a[2], b[0], b[1], b[2]];
            let affine = &input[..5];
            let mut full = [MAX; 4];
            let mut mixed = [MAX; 4];

            r4s_gej_add(&a, &b, &mut full);
            r4s_gej_add_ge(&a, &q, &mut mixed);

            check_jet(jet::JET_GEJ_ADD, &input, &full[1..]);
            check_jet(jet::JET_GEJ_GE_ADD, affine, &mixed[1..]);
            check_jet(jet::JET_GEJ_GE_ADD_EX, affine, &mixed);
            check_predicate(jet::JET_GEJ_EQUIV, &input, r4s_gej_equiv(&a, &b));
            check_predicate(jet::JET_GEJ_GE_EQUIV, affine, r4s_gej_ge_equiv(&a, &q));
            if b[2] == ONE {
                assert_eq!(full, mixed);
            }
        }
    }

    #[test]
    fn compress_forwarder_matches_core() {
        let block = abc_block();
        let mut state = sha256::IV;

        r4s_sha256_compress(&mut state, &block);

        assert_eq!(state, sha256::compress(sha256::IV, &block));
        assert_eq!(state, sha256::bytes_to_state(&sha256::hash_bytes(b"abc")));
    }

    #[test]
    fn round_forwarder_matches_core_and_allows_aliasing() {
        let state = sha256::IV;
        let (k, w) = (sha256::K[0], 0x6162_6380);
        let expected = sha256::round(state, k, w);

        let mut out = [0u32; 8];
        // Both buffers are live, distinct and aligned for eight words.
        unsafe { r4s_sha256_round(&state, k, w, &mut out) };
        assert_eq!(out, expected);

        let mut inout = state;
        let p = &raw mut inout;
        // The same live, aligned buffer serves as input and output.
        unsafe { r4s_sha256_round(p, k, w, p) };
        assert_eq!(inout, expected);
    }

    #[test]
    fn merkle_exports_match_core() {
        let (a, b, c) = (merkle::tmr_unit(), merkle::cmr_unit(), merkle::cmr_iden());
        let (l, r) = (merkle::tmr_sum(&a, &b), merkle::tmr_prod(&b, &c));
        let iv = sha256::IV;
        let mut out = [0u8; 32];

        r4s_compress_2x32(&iv, &l, &r, &mut out);
        assert_eq!(
            out,
            sha256::state_to_bytes(sha256::compress_2x32(iv, &l, &r))
        );
        r4s_compress_half(&iv, &r, &mut out);
        assert_eq!(out, sha256::state_to_bytes(sha256::compress_half(iv, &r)));

        r4s_tmr_sum(&a, &b, &mut out);
        assert_eq!(out, merkle::tmr_sum(&a, &b));
        r4s_tmr_prod(&a, &b, &mut out);
        assert_eq!(out, merkle::tmr_prod(&a, &b));

        r4s_cmr_comp(&l, &r, &mut out);
        assert_eq!(out, merkle::cmr_comp(&l, &r));
        r4s_cmr_injl(&c, &mut out);
        assert_eq!(out, merkle::cmr_injl(&c));

        r4s_ihr_finalize(&a, &b, &c, &mut out);
        assert_eq!(out, merkle::ihr_finalize(&a, &b, &c));
        r4s_amr_comp(&a, &b, &c, &l, &r, &mut out);
        assert_eq!(out, merkle::amr_comp(&a, &b, &c, &l, &r));
    }

    #[test]
    fn type_exports_match_core() {
        let mut tys = [types::ty_unit_entry(); 4];
        let mut tmrs = [[0u8; 32]; 4];
        let mut len = 0;

        let one = types::ty_push_unit(&mut tys, &mut tmrs, &mut len).unwrap();
        let two = types::ty_push_sum(&mut tys, &mut tmrs, &mut len, one, one).unwrap();
        let four = types::ty_push_prod(&mut tys, &mut tmrs, &mut len, two, two).unwrap();
        let sum = types::ty_push_sum(&mut tys, &mut tmrs, &mut len, two, four).unwrap();
        let p = tys.as_ptr();

        for tys_len in [0, 2, 4] {
            for idx in [one, two, four, sum, 7] {
                for (export, core) in CASES {
                    let mut out = 0xdead_beef;
                    // The array behind `p` has four entries and `tys_len` never exceeds four.
                    let code = unsafe { export(p, tys_len, len, idx, &mut out) };

                    match core(&tys[..tys_len], len, idx) {
                        Ok(v) => assert_eq!((code, out), (0, v)),
                        Err(e) => assert_eq!((code, out), (e as u32, 0xdead_beef)),
                    }
                }
            }
        }
    }

    #[test]
    fn word_jet_exports_match_core() {
        assert_eq!(r4s_jet_verify(0), 0);
        assert_eq!(r4s_jet_verify(1), 1);
        assert_eq!(r4s_jet_verify(u32::MAX), 1);

        for x in WORDS {
            for y in WORDS {
                assert_eq!(r4s_jet_add_32(x, y), carry_word(jet::jet_add_32(x, y)));
                for c in [0, 1, 2] {
                    assert_eq!(
                        r4s_jet_full_add_32(c, x, y),
                        carry_word(jet::jet_full_add_32(c != 0, x, y))
                    );
                }

                assert_eq!(r4s_jet_eq_32(x, y), u32::from(jet::jet_eq_32(x, y)));
                assert_eq!(r4s_jet_and_32(x, y), jet::jet_and_32(x, y));
                assert_eq!(r4s_jet_or_32(x, y), jet::jet_or_32(x, y));
                assert_eq!(r4s_jet_xor_32(x, y), jet::jet_xor_32(x, y));

                for z in WORDS {
                    assert_eq!(r4s_jet_ch_32(x, y, z), jet::jet_ch_32(x, y, z));
                    assert_eq!(r4s_jet_maj_32(x, y, z), jet::jet_maj_32(x, y, z));
                }
            }
        }
    }

    #[test]
    fn sha256_jet_exports_match_core() {
        let mut out = [0u32; 8];
        r4s_jet_sha_256_iv(&mut out);
        assert_eq!(out, sha256::IV);

        let block = abc_block();
        let h = [1, 2, 3, 4, 5, 6, 7, 8];
        for h in [sha256::IV, h] {
            assert_eq!(r4s_jet_sha_256_block(&h, &block, &mut out), 0);
            assert_eq!(out, jet::jet_sha_256_block(h, &block));
        }
    }

    #[test]
    fn bit_exports_match_core() {
        let cells = [0b1010_0110u8, 0x0f, 0xff];

        for len in 0..=cells.len() {
            for pos in [0, 1, 6, 7, 8, 15, 16, 23, 24, 31, u32::MAX] {
                let mut out = 0xdead_beef;
                // The read stays within the live `len`-byte prefix of `cells`.
                let code = unsafe { r4s_get_bit(cells.as_ptr(), len, pos, &mut out) };
                match bit_machine::get_bit(&cells[..len], pos) {
                    Ok(b) => assert_eq!((code, out), (0, u32::from(b))),
                    Err(e) => assert_eq!((code, out), (e as u32, 0xdead_beef)),
                }

                for bit in [0, 1, 2, 3] {
                    let mut ours = cells;
                    let mut core = cells;
                    // The write has exclusive access to the live `len`-byte prefix of `ours`.
                    let code = unsafe { r4s_set_bit(ours.as_mut_ptr(), len, pos, bit) };
                    match bit_machine::set_bit(&mut core[..len], pos, bit) {
                        Ok(()) => assert_eq!(code, 0),
                        Err(e) => assert_eq!(code, e as u32),
                    }
                    assert_eq!(ours, core);
                }
            }
        }
    }

    #[test]
    fn analysis_exports_match_core() {
        for cost in [0, 1, 4_000_049_999, 4_000_050_000, 4_000_050_001, u32::MAX] {
            assert_eq!(
                r4s_is_consensus_cost_valid(cost),
                u32::from(analysis::is_consensus_cost_valid(cost))
            );
        }

        let mut tys = [types::ty_unit_entry(); 4];
        let mut tmrs = [[0u8; 32]; 4];
        let mut len = 0;

        let one = types::ty_push_unit(&mut tys, &mut tmrs, &mut len).unwrap();
        let two = types::ty_push_sum(&mut tys, &mut tmrs, &mut len, one, one).unwrap();
        let four = types::ty_push_prod(&mut tys, &mut tmrs, &mut len, two, two).unwrap();
        let mut bad = tys;
        bad[1].tag = 7;

        for extra in [0, 3, u32::MAX - 4, u32::MAX - 2, u32::MAX - 1, u32::MAX] {
            let b = NodeBounds {
                extra_cells: extra,
                extra_frames: extra,
                cost: 0,
                max_stack: 1,
            };

            let mut out = 0xdead_beef;
            match analysis::total_frames(b) {
                Ok(v) => assert_eq!((r4s_total_frames(&b, &mut out), out), (0, v)),
                Err(e) => assert_eq!(
                    (r4s_total_frames(&b, &mut out), out),
                    (e as u32, 0xdead_beef)
                ),
            }

            for arena in [&tys, &bad] {
                for tys_len in [0, 2, 3, 4] {
                    for (src, tgt) in [(one, two), (four, four), (two, 3), (7, one)] {
                        let node = Node {
                            op: 0,
                            left: 0,
                            right: 0,
                            src_ty: src,
                            tgt_ty: tgt,
                            aux0: 0,
                            aux1: 0,
                            aux2: 0,
                        };
                        let mut out = 0xdead_beef;
                        // The four entries in `arena` cover all `tys_len` reads.
                        let code = unsafe {
                            r4s_total_cells(arena.as_ptr(), tys_len, len, &node, &b, &mut out)
                        };

                        match analysis::total_cells(&arena[..tys_len], len, node, b) {
                            Ok(v) => assert_eq!((code, out), (0, v)),
                            Err(e) => assert_eq!((code, out), (e as u32, 0xdead_beef)),
                        }
                    }
                }
            }
        }
    }
}
