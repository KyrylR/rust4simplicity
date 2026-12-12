/- Panic freedom for the secp256k1 curve jets, including arbitrary frame offsets. -/
import SimplicityCore.Verification.Secp256k1Arith

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core jets.secp256k1_curve

private abbrev LimbArray := Array Std.U32 8#usize
private abbrev Point := LimbArray × LimbArray
private abbrev Table := Array Point 8#usize
private abbrev Digit := Std.U16 × Bool
private abbrev Digits := Array Digit 129#usize
private abbrev Block := Array Std.U8 64#usize

-- Reduce the tuple patterns in the extracted point and digit operations.
local macro "curve_steps" : tactic =>
  `(tactic| (step* <;> repeat' (
    (first | split | casesm Jacobian, Point, Digit) <;>
    (try simp only [bind_tc_ok, uncurry]) <;> step*)))

theorem jacobian_clone_total (a : Jacobian) :
    Jacobian.Insts.CoreCloneClone.clone a = ok a := rfl

theorem curve_op_clone_total (op : jets.catalog.CurveOp) :
    jets.catalog.CurveOp.Insts.CoreCloneClone.clone op = ok op := rfl

@[local step] theorem cube_total (x : LimbArray) : cube x ⦃ fun _ => True ⦄ := by
  unfold cube
  step*

@[local step] theorem on_curve_total (a : Jacobian) : on_curve a ⦃ fun _ => True ⦄ := by
  unfold on_curve
  curve_steps

@[local step] theorem decompress_total (odd : Bool) (x : LimbArray) :
    decompress odd x ⦃ fun _ => True ⦄ := by
  unfold decompress
  step*

@[local step] theorem negate_total (p : Point) : negate p ⦃ fun _ => True ⦄ := by
  unfold negate
  curve_steps

@[local step] theorem scale_xy_total (p : Point) (c : LimbArray) :
    scale_xy p c ⦃ fun _ => True ⦄ := by
  unfold scale_xy
  curve_steps

@[local step] theorem normalize_total (a : Jacobian) : normalize a ⦃ fun _ => True ⦄ := by
  unfold jets.secp256k1_curve.normalize
  curve_steps

@[local step] theorem double_total (a : Jacobian) : double a ⦃ fun _ => True ⦄ := by
  unfold double
  curve_steps

@[local step] theorem add_ex_total (a b : Jacobian) : add_ex a b ⦃ fun _ => True ⦄ := by
  unfold add_ex
  curve_steps

@[local step] theorem mixed_add_total (a : Jacobian) (b : Point) :
    mixed_add a b ⦃ fun _ => True ⦄ := by
  unfold mixed_add
  step*

@[local step] theorem equiv_total (a b : Jacobian) : equiv a b ⦃ fun _ => True ⦄ := by
  unfold equiv
  curve_steps

/-! ### Strauss multiplication -/

@[local step] theorem rounded_product_total (k g : LimbArray) :
    rounded_product k g ⦃ fun _ => True ⦄ := by
  unfold rounded_product
  step*

@[local step] theorem split_lambda_total (k : LimbArray) :
    split_lambda k ⦃ fun _ => True ⦄ := by
  unfold split_lambda
  step*

@[local step] private theorem wnaf_loop_total (gen sign : Bool) (s : LimbArray)
    (radix : Std.U32) (out : Digits) (hr : 0 < radix.val) :
    wnaf_loop gen sign s radix out 0#u32 0#usize ⦃ fun _ => True ⦄ := by
  unfold wnaf_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 129 - i.val) (inv := fun _ => True)
  · rintro ⟨ds, carry, i⟩ _
    unfold wnaf_loop.body
    simp only [u32_wrap_add, u32_wrap_sub, bind_tc_ok]
    curve_steps <;> scalar_tac
  · trivial

@[local step] theorem wnaf_total (k : LimbArray) (gen : Bool) :
    wnaf k gen ⦃ fun _ => True ⦄ := by
  unfold wnaf
  curve_steps

@[local step] private theorem odd_multiples_loop0_total (d p : Point) (z : LimbArray)
    (t : Table) (rs : Array LimbArray 8#usize) :
    odd_multiples_loop0 d p z t rs 1#usize ⦃ fun _ => True ⦄ := by
  unfold odd_multiples_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨xy, a, table, ratios, i⟩ _
    unfold odd_multiples_loop0.body
    curve_steps
  · trivial

@[local step] private theorem odd_multiples_loop1_total (t : Table)
    (rs : Array LimbArray 8#usize) (c : LimbArray) :
    odd_multiples_loop1 t rs c 7#usize ⦃ fun _ => True ⦄ := by
  unfold odd_multiples_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, i) => i.val) (inv := fun (_, _, i) => i.val < 8)
  · rintro ⟨table, suffix, i⟩ hi
    unfold odd_multiples_loop1.body
    step*
  · dsimp only; decide

@[local step] theorem odd_multiples_total (a : Jacobian) :
    odd_multiples a ⦃ fun _ => True ⦄ := by
  unfold odd_multiples
  curve_steps

@[local step] theorem add_digit_total (r : Jacobian) (d : Digit) (t : Table) (lam : Bool) :
    add_digit r d t lam ⦃ fun _ => True ⦄ := by
  unfold add_digit
  curve_steps

@[local step] private theorem add_generator_loop_total (m : Std.U16) (p : Point) (q : Jacobian) :
    add_generator_loop m p q 14#u32 ⦃ fun _ => True ⦄ := by
  unfold add_generator_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => i.val) (inv := fun (_, i) => i.val ≤ 14)
  · rintro ⟨a, i⟩ hi
    unfold add_generator_loop.body
    step*
  · dsimp only; decide

@[local step] theorem add_generator_total (r : Jacobian) (d : Digit) (p : Point) (z : LimbArray) :
    add_generator r d p z ⦃ fun _ => True ⦄ := by
  unfold add_generator
  curve_steps

@[local step] private theorem ecmult_loop_total (t : Table) (z : LimbArray)
    (a b g h : Digits) (r : Jacobian) :
    ecmult_loop t z a b g h r 129#usize ⦃ fun _ => True ⦄ := by
  unfold ecmult_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => i.val) (inv := fun (_, i) => i.val ≤ 129)
  · rintro ⟨q, i⟩ hi
    unfold ecmult_loop.body
    step*
  · dsimp only; decide

@[local step] theorem ecmult_total (k : LimbArray) (a : Jacobian) (g : LimbArray) :
    ecmult k a g ⦃ fun _ => True ⦄ := by
  unfold ecmult
  curve_steps

@[local step] theorem linear_verify_total (k : LimbArray) (a : Point) (g : LimbArray) (b : Point) :
    linear_verify k a g b ⦃ fun _ => True ⦄ := by
  unfold linear_verify
  step*

/-! ### Mapping and tagged hashes -/

@[local step] private theorem finalize_wp (s : LimbArray) (b : Block) (n : Std.U64) :
    sha256.finalize s b n ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨_, h⟩ := finalize_total s b n; ⟨_, h, trivial⟩)

@[local step] private theorem tag_wp (tag : Slice Std.U8) :
    sha256.bip340_tag tag ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨_, h, _⟩ := bip340_tag_refines tag; ⟨_, h, trivial⟩)

@[local step] theorem bytes_total (x : LimbArray) : bytes x ⦃ fun _ => True ⦄ := by
  unfold bytes
  step*

@[local step] theorem swu_total (t : LimbArray) : swu t ⦃ fun _ => True ⦄ := by
  unfold swu
  curve_steps

@[local step] theorem map_hashes_total (a b : LimbArray) : map_hashes a b ⦃ fun _ => True ⦄ := by
  unfold map_hashes
  curve_steps

@[local step] private theorem generation_hash_loop0_total (p : Array Std.U8 16#usize) (b : Block) :
    generation_hash_loop0 p b 0#usize ⦃ fun _ => True ⦄ := by
  unfold generation_hash_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => 16 - i.val) (inv := fun _ => True)
  · rintro ⟨block, i⟩ _
    unfold generation_hash_loop0.body
    step*
  · trivial

@[local step] private theorem generation_hash_loop1_total (k : Array Std.U8 32#usize) (b : Block) :
    generation_hash_loop1 k b 0#usize ⦃ fun _ => True ⦄ := by
  unfold generation_hash_loop1
  apply loop.spec_decr_nat (measure := fun (_, i) => 32 - i.val) (inv := fun _ => True)
  · rintro ⟨block, i⟩ _
    unfold generation_hash_loop1.body
    step*
  · trivial

@[local step] theorem generation_hash_total (p : Array Std.U8 16#usize) (k : Array Std.U8 32#usize) :
    generation_hash p k ⦃ fun _ => True ⦄ := by
  unfold generation_hash
  step*

@[local step] theorem hash_to_curve_total (k : LimbArray) :
    hash_to_curve k ⦃ fun _ => True ⦄ := by
  unfold hash_to_curve
  step*

@[local step] private theorem challenge_loop_total (m : Array Std.U8 32#usize) (b : Block) :
    challenge_loop m b 0#usize ⦃ fun _ => True ⦄ := by
  unfold challenge_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 32 - i.val) (inv := fun _ => True)
  · rintro ⟨block, i⟩ _
    unfold challenge_loop.body
    step*
  · trivial

@[local step] theorem challenge_total (r pk m : LimbArray) :
    challenge r pk m ⦃ fun _ => True ⦄ := by
  unfold challenge
  step*

@[local step] theorem signature_hash_total (m : Block) : signature_hash m ⦃ fun _ => True ⦄ := by
  unfold signature_hash
  step*

@[local step] theorem bip_0340_verify_total (pk m r s : LimbArray) :
    bip_0340_verify pk m r s ⦃ fun _ => True ⦄ := by
  unfold bip_0340_verify
  curve_steps

/-! ### Frame reads and writes -/

@[local step] private theorem read_bit_wp (cells : Slice Std.U8) (r : Std.U32) :
    jets.read_bit cells r ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨_, h⟩ := read_bit_total cells r; ⟨_, h, trivial⟩)

set_option maxRecDepth 2048 in
@[local step] private theorem read_block_wp (cells : Slice Std.U8) (r : Std.U32) :
    jets.read_bytes_64 cells r ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨_, h⟩ := read_bytes_64_total cells r; ⟨_, h, trivial⟩)

variable (cells : Slice Std.U8) (r w : Std.U32)

@[local step] theorem raw_total : raw cells r ⦃ fun _ => True ⦄ := by
  unfold raw
  step*

@[local step] theorem field_total : field cells r ⦃ fun _ => True ⦄ := by
  unfold field
  step*

@[local step] theorem affine_total : affine cells r ⦃ fun _ => True ⦄ := by
  unfold affine
  step*

@[local step] theorem jacobian_total : jacobian cells r ⦃ fun _ => True ⦄ := by
  unfold jacobian
  step*

@[local step] theorem compressed_total : compressed cells r ⦃ fun _ => True ⦄ := by
  unfold compressed
  step*

@[local step] theorem write_affine_total (a : Point) :
    write_affine cells w a ⦃ fun _ => True ⦄ := by
  unfold write_affine
  curve_steps

@[local step] theorem write_optional_total (a : Option Point) :
    write_optional cells w a ⦃ fun _ => True ⦄ := by
  unfold write_optional
  step*

@[local step] theorem write_jacobian_total (a : Jacobian) :
    write_jacobian cells w a ⦃ fun _ => True ⦄ := by
  unfold write_jacobian
  curve_steps

@[local step] theorem verify_total (b : Bool) : verify b ⦃ fun _ => True ⦄ := by
  unfold verify
  step*

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem exec_curve_wp (op : jets.catalog.CurveOp) :
    exec_curve op cells r w ⦃ fun _ => True ⦄ := by
  unfold exec_curve
  curve_steps

theorem exec_curve_total (op : jets.catalog.CurveOp) :
    ∃ p, exec_curve op cells r w = ok p := by
  obtain ⟨_, he, _⟩ := WP.spec_imp_exists (exec_curve_wp cells r w op)
  exact ⟨_, he⟩

end SimplicityCore.Verification.Jets.Secp
