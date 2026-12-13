import SimplicityCore.Verification.JetsCodec
import SimplicityCore.Verification.Secp256k1Hashes

/-! Typed reads and writes for the curve frame. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open Simplicity
open Simplicity.Secp hiding cube decompress swu ecmult wnaf challenge

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core jets.secp256k1_arith jets.secp256k1_curve

open Simplicity.BitMachine (encode encode_length)
open CurveJet (putGe putGej optional)

structure Input (cells : Slice Std.U8) (pos : Nat) {A : Ty} (a : A.Sem) : Prop where
  fits : pos + A.bitSize ≤ min (8 * cells.length) U32.max
  matches' : CellsMatch cells pos (encode a)

variable {cells : Slice Std.U8} {r w : Std.U32} {pos : Nat}

theorem Input.left {A B : Ty} {a : (Ty.prod A B).Sem} (h : Input cells pos a) :
    Input (A := A) cells pos a.1 := by
  have hf := h.fits
  rw [Ty.bitSize] at hf
  exact ⟨by omega, CellsMatch.append_left (cs₂ := encode (A := B) a.2) h.matches'⟩

theorem Input.right {A B : Ty} {a : (Ty.prod A B).Sem} (h : Input cells pos a) :
    Input (A := B) cells (pos + A.bitSize) a.2 := by
  have hm := CellsMatch.append_right (cs₁ := encode (A := A) a.1)
    (cs₂ := encode (A := B) a.2) h.matches'
  rw [encode_length] at hm
  refine ⟨?_, hm⟩
  rw [Nat.add_assoc]
  exact h.fits

theorem Input.advance {A : Ty} {a : A.Sem} (h : Input cells pos a) (r k : Std.U32)
    (he : pos = r.val + k.val) :
    ∃ s, core.num.U32.wrapping_add r k = ok s ∧ Input cells s.val a := by
  have hf := h.fits
  obtain ⟨s, hs, es⟩ := wrapping_add_no_wrap (x := r) (y := k) (by omega)
  exact ⟨s, hs, (es.trans he.symm).symm ▸ h⟩

theorem Input.raw {a : (Ty.word 8).Sem} (h : Input cells r.val a) :
    ∃ x, jets.secp256k1_curve.raw cells r = ok (core.result.Result.Ok x) ∧
      limbsVal x = SecpJet.read a := by
  obtain ⟨b, x, hb, hx, ex⟩ := read_limbs (a := a) (r := r) h.fits h.matches'
  exact ⟨x, by simp only [jets.secp256k1_curve.raw, hb, hx, bind_tc_ok], ex⟩

theorem Input.field {a : (Ty.word 8).Sem} (h : Input cells r.val a) :
    ∃ x, jets.secp256k1_curve.field cells r = ok (core.result.Result.Ok x) ∧
      limbsVal x = CurveJet.field a := by
  obtain ⟨b, hb, eb⟩ := h.raw
  obtain ⟨x, hx, ex⟩ := normalize fieldMod b
  exact ⟨x, by simp only [jets.secp256k1_curve.field, hb, fe_normalize, hx, bind_tc_ok], by
    rw [ex, eb]
    rfl⟩

theorem Input.affine {a : geTy.Sem} (h : Input cells r.val a) :
    ∃ p, jets.secp256k1_curve.affine cells r = ok (core.result.Result.Ok p) ∧
      xy p = CurveJet.affine a ∧ Reduced (xy p) := by
  obtain ⟨x, hx, ex⟩ := h.left.field
  obtain ⟨s, hs, h'⟩ := h.right.advance r 256#u32 rfl
  obtain ⟨y, hy, ey⟩ := h'.field
  refine ⟨(x, y), by simp only [jets.secp256k1_curve.affine, hx, hs, hy, bind_tc_ok], ?_⟩
  rw [xy, ex, ey]
  exact ⟨rfl, reduced_norm _, reduced_norm _⟩

theorem Input.jacobian {a : gejTy.Sem} (h : Input cells r.val a) :
    ∃ j, jets.secp256k1_curve.jacobian cells r = ok (core.result.Result.Ok j) ∧
      xyz j = CurveJet.jacobian a ∧ Reduced (xy j.1) := by
  obtain ⟨p, hp, ep, pr⟩ := h.left.affine
  obtain ⟨s, hs, h'⟩ := h.right.advance r 512#u32 rfl
  obtain ⟨z, hz, ez⟩ := h'.field
  refine ⟨(p, z), by simp only [jets.secp256k1_curve.jacobian, hp, hs, hz, bind_tc_ok], ?_, pr⟩
  rw [xyz, ep, ez]
  rfl

theorem Input.compressed {a : pointTy.Sem} (h : Input cells r.val a) :
    ∃ o, jets.secp256k1_curve.compressed cells r = ok (core.result.Result.Ok o) ∧
      optXY o = Simplicity.Secp.decompress (CurveJet.compressed a) ∧
      ∀ p, o = some p → Reduced (xy p) := by
  have hb := (cellsMatch_bit_iff cells r.val a.1).mp h.left.matches'
  have hf : r.val + 1 ≤ min (8 * cells.length) U32.max := h.left.fits
  obtain ⟨s, hs, h'⟩ := h.right.advance r 1#u32 rfl
  obtain ⟨x, hx, ex⟩ := h'.field
  obtain ⟨o, ho, eo⟩ := WP.spec_imp_exists (decompress_spec (CoreJet.toBit a.1) x)
  have bit (b : Bool) : ((if b then 1#u8 else 0#u8) != 0#u8) = b := by cases b <;> rfl

  refine ⟨o, by simp only [jets.secp256k1_curve.compressed, read_bit_refines,
    if_pos (show r.val < 8 * cells.length by omega), hb, bit, hs, hx, ho, bind_tc_ok], by
      rw [eo, ex]
      rfl, ?_⟩
  rintro p rfl
  exact liftX_reduced (x := limbsVal x) (by
    rw [ex]
    exact reduced_norm _) eo.symm

theorem Input.block {a : geTy.Sem} (h : Input cells r.val a) :
    ∃ b, jets.read_bytes_64 cells r = ok (core.result.Result.Ok b) ∧
      toBytesList b = be (SecpJet.read a.1) ++ be (SecpJet.read a.2) := by
  obtain ⟨b, hb, eb⟩ := read_bytes_64_of_match (r := r) (bl := a.1) (br := a.2) h.fits h.matches'
  exact ⟨b, hb, by
    rw [eb]
    simp only [be, SecpJet.read, BitVec.ofNat_toNat, BitVec.setWidth_eq, CoreJet.toHash256]⟩

private def put (x : Limbs) : Writer := fun buf p => do
  let a ← reverse_words x
  jets.write_u32s_8 buf p a

theorem write_affine_spec (p : Aff) (hw : w.val + 512 ≤ min (8 * cells.length) U32.max) :
    Writes cells w (putGe (xy p)) (write_affine cells w p) := by
  rcases p with ⟨x, y⟩
  have h := write_two (put x) (put y) 256#u32 (n := 256) (cells := cells) (w := w)
    (a := encode (SecpJet.write (limbsVal x))) (b := encode (SecpJet.write (limbsVal y)))
    hw (encode_length _) (write_limbs x (by omega)) (fun h => write_limbs y h)
  simp only [put, bind_assoc] at h
  exact h

theorem write_jacobian_spec (j : Jacobian) (hw : w.val + 768 ≤ min (8 * cells.length) U32.max) :
    Writes cells w (putGej (xyz j)) (write_jacobian cells w j) := by
  rcases j with ⟨p, z⟩
  exact write_two (fun buf u => write_affine buf u p) (put z) 512#u32 (n := 256)
    (a := encode (putGe (xy p))) (b := encode (SecpJet.write (limbsVal z)))
    hw (encode_length _) (write_affine_spec p (by omega)) (fun h => write_limbs z h)

theorem write_ratio_spec (x : Limbs) (j : Jacobian) (hw : w.val + 1024 ≤ min (8 * cells.length) U32.max) :
    Writes (B := .prod (.word 8) gejTy) cells w (SecpJet.write (limbsVal x), putGej (xyz j)) (do
      let a ← reverse_words x
      let (r, buf) ← jets.write_u32s_8 cells w a
      match r with
      | .Ok _ =>
        let i ← core.num.U32.wrapping_add w 256#u32
        write_jacobian buf i j
      | .Err _ => ok (r, buf)) := by
  have h := write_two (put x) (fun buf u => write_jacobian buf u j) 256#u32 (n := 768)
    (cells := cells) (w := w) (a := encode (SecpJet.write (limbsVal x))) (b := encode (putGej (xyz j)))
    hw (encode_length _) (write_limbs x (by omega)) (fun h => write_jacobian_spec j h)
  simp only [put, bind_assoc] at h
  exact h

theorem write_optional_spec (o : core.option.Option Aff)
    (hw : w.val + 513 ≤ min (8 * cells.length) U32.max) :
    Writes cells w (optional (optXY o)) (write_optional cells w o) := by
  rcases o with _ | p
  · obtain ⟨buf, hb, hl, hc, hf⟩ := write_bit_of_bool false (cells := cells) (w := w) (by omega)
    refine ⟨buf, hb, hl, ?_, fun q h => hf q (by
      change q < w.val ∨ w.val + 513 ≤ q at h
      omega)⟩
    simp only [optXY, CurveJet.optional, encode, List.append_nil]
    exact CellsMatch.append (show CellsMatch buf w.val [some false] from hc)
      (CellsMatch.replicate_none _ _ 512)

  · exact write_two (fun buf u => jets.write_bit buf u 1#u8)
      (fun buf u => write_affine buf u p) 1#u32 (n := 512) (a := [some true])
      (b := encode (putGe (xy p))) hw rfl (write_bit_of_bool true (by omega))
      (fun h => write_affine_spec p h)

theorem verify_spec (b : Bool) : JetResult (B := .unit) cells w
    (do
      let r ← verify b
      ok (r, cells)) (CurveJet.verify b) := by
  cases b
  · rfl
  · exact ⟨cells, rfl, rfl, CellsMatch.nil _ _, fun _ _ => rfl⟩

end SimplicityCore.Verification.Jets.Secp
