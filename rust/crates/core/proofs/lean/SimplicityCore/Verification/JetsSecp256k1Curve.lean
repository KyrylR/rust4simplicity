/- Frame-level functional refinement of all 26 curve, mapping and signature jets. -/
import SimplicityCore.Verification.Secp256k1Frames

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open Simplicity
open Simplicity.Secp hiding cube decompress swu ecmult wnaf challenge

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core jets.secp256k1_arith jets.secp256k1_curve
open Simplicity.BitMachine (encode)
open jets.catalog (CurveOp)

def curveOp : {A B : Ty} → CurveJet A B → CurveOp
  | _, _, .gejInfinity => .GejInfinity
  | _, _, .gejRescale => .GejRescale
  | _, _, .gejNormalize => .GejNormalize
  | _, _, .gejNegate => .GejNegate
  | _, _, .geNegate => .GeNegate
  | _, _, .gejDouble => .GejDouble
  | _, _, .gejAdd => .GejAdd
  | _, _, .gejGeAddEx => .GejGeAddEx
  | _, _, .gejGeAdd => .GejGeAdd
  | _, _, .gejIsInfinity => .GejIsInfinity
  | _, _, .gejEquiv => .GejEquiv
  | _, _, .gejGeEquiv => .GejGeEquiv
  | _, _, .gejXEquiv => .GejXEquiv
  | _, _, .gejYIsOdd => .GejYIsOdd
  | _, _, .gejIsOnCurve => .GejIsOnCurve
  | _, _, .geIsOnCurve => .GeIsOnCurve
  | _, _, .decompress => .Decompress
  | _, _, .scale => .Scale
  | _, _, .generate => .Generate
  | _, _, .swu => .Swu
  | _, _, .hashToCurve => .HashToCurve
  | _, _, .linearCombination1 => .LinearCombination1
  | _, _, .linearVerify1 => .LinearVerify1
  | _, _, .pointVerify1 => .PointVerify1
  | _, _, .bip0340Verify => .Bip0340Verify
  | _, _, .checkSigVerify => .CheckSigVerify

variable {cells : Slice Std.U8} {r w : Std.U32}

private theorem xyz_one (p : Aff) : xyz (p, ONE) = (xy p, 1) := by
  rw [xyz, one_val]

private theorem advance_eq {A : Ty} {pos : Nat} {a : A.Sem} (h : Input cells pos a) (p k : Std.U32)
    (he : pos = p.val + k.val) :
    ∃ s, core.num.U32.wrapping_add p k = ok s ∧ s.val = pos ∧ Input cells s.val a := by
  have hf := h.fits
  obtain ⟨s, hs, es⟩ := wrapping_add_no_wrap (x := p) (y := k) (by omega)
  exact ⟨s, hs, es.trans he.symm, by rw [es, ← he]; exact h⟩

private theorem run_bip_tail {a : geTy.Sem} {u : Std.U32} (pk msg : Limbs) (h : Input cells u.val a) :
    JetResult (B := Ty.unit) cells w (do
      let rx ← jets.secp256k1_curve.raw cells u
      match rx with
      | core.result.Result.Ok x =>
        let v ← core.num.U32.wrapping_add u 256#u32
        let rs ← jets.secp256k1_curve.raw cells v
        match rs with
        | core.result.Result.Ok s =>
          let ok' ← bip_0340_verify pk msg x s
          let v ← verify ok'
          ok (v, cells)
        | core.result.Result.Err e => ok (core.result.Result.Err e, cells)
      | core.result.Result.Err e => ok (core.result.Result.Err e, cells))
      (if bip0340Verify (limbsVal pk) (limbsVal msg) (SecpJet.read a.1) (SecpJet.read a.2)
       then some () else none) := by
  obtain ⟨x, hx, ex⟩ := h.left.raw
  obtain ⟨v, hv, h'⟩ := h.right.advance u 256#u32 rfl
  obtain ⟨s, hs, es⟩ := h'.raw
  simp only [hx, hv, hs, bip_refines, bind_tc_ok, ex, es]
  exact verify_spec _

private theorem run_checked (k : Limbs) (a : Jacobian) (g : Limbs) (ha : Reduced (xy a.1))
    (hw : w.val + 768 ≤ min (8*cells.length) U32.max) :
    JetResult (B := gejTy) cells w (do
      let b ← on_curve a
      let v ← verify b
      match v with
      | .Ok _ => let j ← ecmult k a g; write_jacobian cells w j
      | .Err _ => ok (v, cells))
      ((linearCombination1 (limbsVal k) (xyz a) (limbsVal g)).map CurveJet.putGej) := by
  rw [on_curve_refines, bind_tc_ok, linearCombination1]
  split
  · rename_i h; obtain ⟨j, hj, _, ej⟩ := WP.spec_imp_exists (ecmult_spec k a g ha)
    simp only [verify, h, ↓reduceIte, bind_tc_ok, hj, Option.map_some, ← ej]
    exact write_jacobian_spec j hw
  · rename_i h
    rw [verify, if_neg h]; rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1800000 in
theorem exec_curve_refines {A B : Ty} (op : CurveJet A B) (a : A.Sem)
    (hr : r.val + A.bitSize ≤ min (8*cells.length) U32.max)
    (hw : w.val + B.bitSize ≤ min (8*cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode a)) :
    JetResult cells w (exec_curve (curveOp op) cells r w) (op.eval a) := by
  have h : Input cells r.val a := ⟨hr, hin⟩
  cases op <;> simp only [curveOp, exec_curve, CurveJet.eval]
  · rw [← inf_val]; exact write_jacobian_spec INFINITY hw
  · obtain ⟨⟨p, z⟩, hj, ej, _⟩ := h.left.jacobian; obtain ⟨s, hs, h'⟩ := h.right.advance r 768#u32 rfl
    obtain ⟨c, hc, ec⟩ := h'.field; obtain ⟨q, hq, eq⟩ := WP.spec_imp_exists (scale_spec p c)
    obtain ⟨u, hu, eu⟩ := WP.spec_imp_exists (mul_spec z c)
    simp only [hj, hs, hc, hq, hu, bind_tc_ok, uncurry, ← ej, ← ec, gejRescale, xyz, ← eq, ← eu]
    exact write_jacobian_spec (q, u) hw
  · obtain ⟨j, hj, ej, _⟩ := h.jacobian; obtain ⟨p, hp, ep⟩ := WP.spec_imp_exists (normalize_spec j)
    simp only [hj, hp, bind_tc_ok, ← ej, ← ep]; exact write_optional_spec p hw
  · obtain ⟨⟨p, z⟩, hj, ej, _⟩ := h.jacobian; obtain ⟨q, hq, eq⟩ := WP.spec_imp_exists (negate_spec p)
    simp only [hj, hq, uncurry, bind_tc_ok, ← ej, gejNegate, xyz, ← eq]; exact write_jacobian_spec (q, z) hw
  · obtain ⟨p, hp, ep, _⟩ := h.affine; obtain ⟨q, hq, eq⟩ := WP.spec_imp_exists (negate_spec p)
    simp only [hp, hq, bind_tc_ok, ← ep, ← eq]; exact write_affine_spec q hw
  · obtain ⟨j, hj, ej, _⟩ := h.jacobian; obtain ⟨k, hk, ek⟩ := WP.spec_imp_exists (double_spec j)
    simp only [hj, hk, bind_tc_ok, ← ej, ← ek]; exact write_jacobian_spec k hw
  · obtain ⟨j, hj, ej, jr⟩ := h.left.jacobian; obtain ⟨s, hs, h'⟩ := h.right.advance r 768#u32 rfl
    obtain ⟨k, hk, ek, kr⟩ := h'.jacobian; obtain ⟨⟨x, u⟩, hu, eu⟩ := WP.spec_imp_exists (add_ex_spec j k jr kr)
    simp only [hj, hs, hk, hu, bind_tc_ok, uncurry, gejAdd, ← ej, ← ek, ← eu]; exact write_jacobian_spec u hw
  · obtain ⟨j, hj, ej, jr⟩ := h.left.jacobian; obtain ⟨s, hs, h'⟩ := h.right.advance r 768#u32 rfl
    obtain ⟨p, hp, ep, pr⟩ := h'.affine; obtain ⟨⟨x, u⟩, hu, eu⟩ := WP.spec_imp_exists (add_ex_spec j (p, ONE) jr pr)
    rw [xyz_one] at eu
    simp only [hj, hs, hp, hu, bind_tc_ok, uncurry, gejGeAddEx, ← ej, ← ep, ← eu]; exact write_ratio_spec x u hw
  · obtain ⟨j, hj, ej, jr⟩ := h.left.jacobian; obtain ⟨s, hs, h'⟩ := h.right.advance r 768#u32 rfl
    obtain ⟨p, hp, ep, pr⟩ := h'.affine; obtain ⟨⟨x, u⟩, hu, eu⟩ := WP.spec_imp_exists (add_ex_spec j (p, ONE) jr pr)
    rw [xyz_one] at eu
    simp only [hj, hs, hp, hu, bind_tc_ok, uncurry, gejGeAdd, gejGeAddEx, ← ej, ← ep, ← eu]; exact write_jacobian_spec u hw
  · obtain ⟨⟨p, z⟩, hj, ej, _⟩ := h.jacobian; simp only [hj, bind_tc_ok, uncurry, ← ej]
    exact write_pred hw (by rw [equal_refines, zero_val]; rfl)
  · obtain ⟨j, hj, ej, jr⟩ := h.left.jacobian; obtain ⟨s, hs, h'⟩ := h.right.advance r 768#u32 rfl
    obtain ⟨k, hk, ek, kr⟩ := h'.jacobian
    simp only [hj, hs, hk, bind_tc_ok, ← ej, ← ek]; exact write_pred hw (equiv_refines j k jr kr)
  · obtain ⟨j, hj, ej, jr⟩ := h.left.jacobian; obtain ⟨s, hs, h'⟩ := h.right.advance r 768#u32 rfl
    obtain ⟨p, hp, ep, pr⟩ := h'.affine; have he := equiv_refines j (p, ONE) jr pr
    rw [xyz_one] at he
    simp only [hj, hs, hp, bind_tc_ok, ← ej, ← ep]; exact write_pred hw he
  · obtain ⟨x, hx, ex⟩ := h.left.field; obtain ⟨s, hs, h'⟩ := h.right.advance r 256#u32 rfl
    obtain ⟨⟨⟨u, v⟩, z⟩, hj, ej, _⟩ := h'.jacobian
    obtain ⟨a, ha, ea⟩ := WP.spec_imp_exists (sq_spec z); obtain ⟨b, hb, eb⟩ := WP.spec_imp_exists (mul_spec x a)
    simp only [hx, hs, hj, bind_tc_ok, uncurry, ← ex, ← ej, equal_refines, zero_val, ha, hb, eb, ea,
      gejXEquiv, gejIsInfinity, xyz, xy]
    cases limbsVal z == 0 <;> exact write_pred hw rfl
  · obtain ⟨j, hj, ej, _⟩ := h.jacobian; obtain ⟨o, ho, eo⟩ := WP.spec_imp_exists (normalize_spec j)
    simp only [hj, ho, bind_tc_ok, ← ej, gejYIsOdd, ← eo]
    rcases o with _ | ⟨x, y⟩
    · exact write_pred hw rfl
    · exact write_pred hw (odd_refines y)
  · obtain ⟨j, hj, ej, _⟩ := h.jacobian
    simp only [hj, bind_tc_ok, ← ej]; exact write_pred hw (on_curve_refines j)
  · obtain ⟨p, hp, ep, _⟩ := h.affine; simp only [hp, bind_tc_ok, ← ep]
    have he := on_curve_refines (p, ONE)
    rw [xyz_one] at he; exact write_pred hw he
  · obtain ⟨o, ho, eo, _⟩ := h.compressed
    simp only [ho, bind_tc_ok, ← eo]; exact write_optional_spec o hw
  · obtain ⟨k, hk, ek⟩ := h.left.raw; obtain ⟨s, hs, h'⟩ := h.right.advance r 256#u32 rfl
    obtain ⟨j, hj, ej, jr⟩ := h'.jacobian; simp only [hk, hs, hj, bind_tc_ok, ← ek, ← ej]
    have he := run_checked k j ZERO jr hw; rwa [zero_val] at he
  · obtain ⟨g, hg, eg⟩ := h.raw
    obtain ⟨j, hj, _, ej⟩ := WP.spec_imp_exists (ecmult_spec ZERO INFINITY g (by unfold Reduced; decide +kernel))
    rw [zero_val, inf_val, eg] at ej
    simp only [hg, hj, bind_tc_ok, generate, ← ej]; exact write_jacobian_spec j hw
  · obtain ⟨t, ht, et⟩ := h.field; obtain ⟨p, hp, _, ep⟩ := WP.spec_imp_exists (swu_spec t)
    simp only [ht, hp, bind_tc_ok, ← et, ← ep]; exact write_affine_spec p hw
  · obtain ⟨k, hk, ek⟩ := h.raw; obtain ⟨v, hv, ev⟩ := WP.spec_imp_exists (hash_spec k)
    simp only [hk, hv, bind_tc_ok, ← ek]
    rcases v with p | e
    · change some (xy p) = _ at ev
      rw [← ev]; exact write_affine_spec p hw
    · obtain ⟨rfl, he⟩ := ev
      rw [← he]; rfl
  · obtain ⟨k, hk, ek⟩ := h.left.left.raw; obtain ⟨s, hs, h'⟩ := h.left.right.advance r 256#u32 rfl
    obtain ⟨j, hj, ej, jr⟩ := h'.jacobian; obtain ⟨u, hu, h''⟩ := h.right.advance r 1024#u32 rfl
    obtain ⟨g, hg, eg⟩ := h''.raw
    simp only [hk, hs, hj, hu, hg, bind_tc_ok, ← ek, ← ej, ← eg]; exact run_checked k j g jr hw
  · obtain ⟨k, hk, ek⟩ := h.left.left.left.raw; obtain ⟨s, hs, h'⟩ := h.left.left.right.advance r 256#u32 rfl
    obtain ⟨p, hp, ep, pr⟩ := h'.affine; obtain ⟨u, hu, h''⟩ := h.left.right.advance r 768#u32 rfl
    obtain ⟨g, hg, eg⟩ := h''.raw; obtain ⟨v, hv, h'''⟩ := h.right.advance r 1024#u32 rfl
    obtain ⟨q, hq, eq, qr⟩ := h'''.affine
    simp only [hk, hs, hp, hu, hg, hv, hq, bind_tc_ok, ← ek, ← ep, ← eg, ← eq, linear_refines k p g q pr qr]
    exact verify_spec _
  · obtain ⟨k, hk, ek⟩ := h.left.left.left.raw; obtain ⟨s, hs, h'⟩ := h.left.left.right.advance r 256#u32 rfl
    obtain ⟨p, hp, ep, pr⟩ := h'.compressed; obtain ⟨u, hu, h''⟩ := h.left.right.advance r 513#u32 rfl
    obtain ⟨g, hg, eg⟩ := h''.raw; obtain ⟨v, hv, h'''⟩ := h.right.advance r 769#u32 rfl
    obtain ⟨q, hq, eq, qr⟩ := h'''.compressed
    simp only [hk, hs, hp, hu, hg, hv, hq, bind_tc_ok, pointVerify1, ← ek, ← ep, ← eg, ← eq]
    rcases p with _ | p; · rfl
    rcases q with _ | q; · rfl
    simp only [linear_refines k p g q (pr p rfl) (qr q rfl), bind_tc_ok]; exact verify_spec _
  · obtain ⟨pk, hpk, epk⟩ := h.left.left.raw
    obtain ⟨m, hm, em, hm'⟩ := advance_eq h.left.right r 256#u32 rfl
    obtain ⟨msg, hmsg, emsg⟩ := hm'.raw
    obtain ⟨u, hu, h'⟩ := h.right.advance m 256#u32 (by rw [em]; rfl)
    simp only [hpk, hm, hmsg, hu, bind_tc_ok, ← epk, ← emsg]
    exact run_bip_tail pk msg h'
  · obtain ⟨pk, hpk, epk⟩ := h.left.left.raw
    obtain ⟨m, hm, em, hm'⟩ := advance_eq h.left.right r 256#u32 rfl
    obtain ⟨b, hb, eb⟩ := hm'.block; obtain ⟨msg, hmsg, emsg⟩ := WP.spec_imp_exists (signature_spec b)
    rw [eb] at emsg
    obtain ⟨u, hu, h'⟩ := h.right.advance m 512#u32 (by rw [em]; rfl)
    simp only [hpk, hm, hb, checkSigVerify, hmsg, hu, bind_tc_ok, ← epk, ← emsg]
    exact run_bip_tail pk msg h'

end SimplicityCore.Verification.Jets.Secp
