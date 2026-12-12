import SimplicityCore.Verification.JetsSecp256k1Arith
import SimplicityCore.Verification.Secp256k1Curve

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open Simplicity
open Simplicity.Secp hiding cube decompress swu ecmult wnaf challenge

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core jets.secp256k1_arith jets.secp256k1_curve

abbrev Limbs := Array Std.U32 8#usize
abbrev Aff := Limbs × Limbs
def xy (p : Aff) : Ge := (limbsVal p.1, limbsVal p.2)
def xyz (a : Jacobian) : Gej := (xy a.1, limbsVal a.2)
def optXY : core.option.Option Aff → Option Ge
  | .None => none
  | .Some p => some (xy p)

@[scoped step] theorem sq_spec (x : Limbs) :
    fe_square x ⦃ fun y => limbsVal y = feSqr (limbsVal x) ⦄ :=
  WP.exists_imp_spec (mul_mod_refines fieldMod x x)

@[scoped step] theorem mul_spec (x y : Limbs) :
    fe_multiply x y ⦃ fun z => limbsVal z = feMul (limbsVal x) (limbsVal y) ⦄ :=
  WP.exists_imp_spec (mul_mod_refines fieldMod x y)

@[scoped step] theorem add_spec (x y : Limbs) :
    fe_add x y ⦃ fun z => limbsVal z = feAdd (limbsVal x) (limbsVal y) ⦄ :=
  WP.exists_imp_spec (add_mod_refines fieldMod x y)

@[scoped step] theorem neg_spec (x : Limbs) :
    fe_negate x ⦃ fun z => limbsVal z = feNeg (limbsVal x) ⦄ :=
  WP.exists_imp_spec (neg_refines fieldMod x P (by decide +kernel))

@[scoped step] theorem inv_spec (x : Limbs) :
    fe_invert x ⦃ fun z => limbsVal z = feInv (limbsVal x) ⦄ :=
  WP.exists_imp_spec (inv_refines fieldMod x P_MINUS_TWO (by decide +kernel))

@[scoped step] theorem cube_spec (x : Limbs) :
    cube x ⦃ fun y => limbsVal y = Simplicity.Secp.cube (limbsVal x) ⦄ := by
  unfold cube
  step*
  simp_all only [Simplicity.Secp.cube]

theorem seven_val : limbsVal SEVEN = 7 := by decide +kernel
theorem inf_val : xyz INFINITY = gejInfinity := by decide +kernel
theorem halves_val : limbsVal double.THREE_HALVES = (secpP + 3) / 2 := by decide +kernel

theorem spec_eq {α : Type} {f : RustM α} {x : α} (h : f ⦃ fun a => a = x ⦄) : f = ok x := by
  obtain ⟨_, hf, rfl⟩ := WP.spec_imp_exists h
  exact hf

theorem on_curve_refines (a : Jacobian) :
    on_curve a = ok (gejIsOnCurve (xyz a)) := by
  rcases a with ⟨⟨x,y⟩,z⟩
  simp only [on_curve, equal_refines]
  apply spec_eq
  step*
  simp only [*, xyz, xy, gejIsOnCurve, seven_val]

@[scoped step] theorem negate_spec (p : Aff) :
    negate p ⦃ fun q => xy q = geNegate (xy p) ⦄ := by
  rcases p with ⟨x,y⟩
  unfold negate
  step*
  simp only [*, xy, geNegate]

@[scoped step] theorem scale_spec (p : Aff) (c : Limbs) :
    scale_xy p c ⦃ fun q => xy q = scaleXY (xy p) (limbsVal c) ⦄ := by
  rcases p with ⟨x,y⟩
  unfold scale_xy
  simp only [uncurry, equal_refines, one_val, bind_tc_ok, scaleXY]
  split <;> step*
  simp only [*, xy, Simplicity.Secp.cube]

@[scoped step] theorem double_spec (a : Jacobian) :
    double a ⦃ fun b => xyz b = gejDouble (xyz a) ⦄ := by
  rcases a with ⟨⟨x,y⟩,z⟩
  unfold double
  simp only [uncurry, equal_refines, zero_val, bind_tc_ok, gejDouble, gejIsInfinity, xyz, xy]
  split
  · exact (WP.spec_ok _).mpr inf_val
  · step*
    simp only [*, halves_val, and_self]

@[scoped step] theorem normalize_spec (a : Jacobian) :
    jets.secp256k1_curve.normalize a ⦃ fun p => optXY p = gejNormalize (xyz a) ⦄ := by
  rcases a with ⟨p,z⟩
  unfold jets.secp256k1_curve.normalize
  simp only [uncurry, equal_refines, zero_val, bind_tc_ok,
    gejNormalize, gejIsInfinity, xyz]
  split <;> step* <;> simp only [*, optXY]

theorem decompress_spec (odd : Bool) (x : Limbs) :
    decompress odd x ⦃ fun p => optXY p = Simplicity.Secp.liftX odd (limbsVal x) ⦄ := by
  unfold decompress
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  obtain ⟨o, ho, he⟩ := sqrt_refines b
  rw [ho, bind_tc_ok, Simplicity.Secp.liftX, rhs, ← ha, ← seven_val, ← hb, ← he]
  cases o with
  | none => exact (WP.spec_ok _).mpr rfl
  | some y =>
    simp only [odd_refines, bind_tc_ok, Option.map_some, beq_iff_eq]
    split <;> step* <;> simp only [*, optXY, xy]

def Reduced (p : Ge) := p.1 < secpP ∧ p.2 < secpP

theorem reduced_norm (x : Nat) : feNorm x < secpP := Nat.mod_lt _ secpP_prime.pos

theorem liftX_reduced {odd : Bool} {x : Nat} {q : Ge} (hx : x < secpP)
    (h : liftX odd x = some q) : Reduced q := by
  simp only [liftX,Option.map_eq_some_iff] at h
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨hx,?_⟩
  dsimp only
  split
  · exact ((feSqrt_eq_some_iff _ _).mp hy).1
  · exact reduced_norm _

theorem Reduced.scaleXY {p : Ge} (hp : Reduced p) (c : Nat) :
    Reduced (Simplicity.Secp.scaleXY p c) := by
  unfold Simplicity.Secp.scaleXY
  split
  · exact hp
  · exact ⟨reduced_norm _, reduced_norm _⟩

theorem Reduced.neg {p : Ge} (hp : Reduced p) : Reduced (geNegate p) :=
  ⟨hp.1, reduced_norm _⟩

theorem double_reduced (a : Gej) : Reduced (gejDouble a).1 := by
  unfold gejDouble
  split
  · exact ⟨secpP_prime.pos, secpP_prime.pos⟩
  · exact ⟨reduced_norm _, reduced_norm _⟩

theorem add_reduced {a b : Gej} (ha : Reduced a.1) (hb : Reduced b.1) :
    Reduced (addEx a b).2.1 := by
  simp only [addEx]
  split
  · exact hb
  split
  · exact ha
  generalize scaleXY a.1 b.2 = p
  generalize scaleXY b.1 a.2 = q
  generalize feSub q.1 p.1 = h
  generalize feSub p.2 q.2 = i
  split
  · split
    · exact double_reduced a
    · exact ⟨secpP_prime.pos, secpP_prime.pos⟩
  · exact ⟨reduced_norm _, reduced_norm _⟩

theorem sub_field (x y : Limbs) (hx : limbsVal x < secpP) (hy : limbsVal y < secpP) :
    ∃ z, sub x y P = ok z ∧ limbsVal z = feSub (limbsVal x) (limbsVal y) := by
  have hp : limbsVal P = secpP := by decide +kernel
  simpa only [hp, feSub, feNorm] using
    sub_refines x y P (hp.symm ▸ hx) (hp.symm ▸ hy)

theorem add_ex_spec (a b : Jacobian) (ha : Reduced (xy a.1)) (hb : Reduced (xy b.1)) :
    add_ex a b ⦃ fun v => (limbsVal v.1, xyz v.2) = addEx (xyz a) (xyz b) ⦄ := by
  rcases a with ⟨p,z⟩
  rcases b with ⟨q,w⟩
  simp only [add_ex, uncurry, equal_refines, bind_tc_ok, zero_val, addEx, gejIsInfinity, xyz]
  split
  · simp only [WP.spec_ok, zero_val]
  split
  · simp only [WP.spec_ok, one_val]
  obtain ⟨⟨u,s⟩, hu, eu⟩ := WP.spec_imp_exists (scale_spec p w)
  obtain ⟨⟨v,t⟩, hv, ev⟩ := WP.spec_imp_exists (scale_spec q z)
  have hu' : Reduced (xy (u,s)) := eu.symm ▸ ha.scaleXY _
  have hv' : Reduced (xy (v,t)) := ev.symm ▸ hb.scaleXY _
  obtain ⟨h, hh, eh⟩ := sub_field v u hv'.1 hu'.1
  obtain ⟨i, hi, ei⟩ := sub_field s t hu'.2 hv'.2
  simp only [hu, hv, bind_tc_ok, uncurry, hh, hi, ← eu, ← ev]
  simp only [xy, eh, ei]
  split
  · split
    · step*
      exact j_post
    · exact (WP.spec_ok _).mpr (Prod.ext zero_val inf_val)
  · step as ⟨h2, e2⟩
    step as ⟨h3, e3⟩
    step as ⟨k, ek⟩
    step as ⟨i2, ei2⟩
    step as ⟨r, er⟩
    step as ⟨l, el⟩
    obtain ⟨x, hx, ex⟩ := sub_field i2 l (by rw [ei2]; exact reduced_norm _)
      (by rw [el]; exact reduced_norm _)
    obtain ⟨d, hd, ed⟩ := sub_field x k (by rw [ex]; exact reduced_norm _)
      (by rw [ek]; exact reduced_norm _)
    simp only [hx, hd, bind_tc_ok]
    step as ⟨m, em⟩
    step as ⟨n, en⟩
    obtain ⟨y, hy, ey⟩ := sub_field m n (by rw [em]; exact reduced_norm _)
      (by rw [en]; exact reduced_norm _)
    rw [hy, bind_tc_ok]
    step*

theorem mixed_spec (a : Jacobian) (p : Aff) (ha : Reduced (xy a.1)) (hp : Reduced (xy p)) :
    mixed_add a p ⦃ fun j => xyz j = gejGeAdd (xyz a) (xy p) ⦄ := by
  obtain ⟨⟨k,j⟩, he, hv⟩ := WP.spec_imp_exists (add_ex_spec a (p,ONE) ha hp)
  simp only [mixed_add, he, bind_tc_ok, uncurry, WP.spec_ok]
  exact (congrArg Prod.snd hv).trans (by rw [gejGeAdd, gejGeAddEx, xyz, xyz, one_val])

theorem equiv_refines (a b : Jacobian) (ha : Reduced (xy a.1)) (hb : Reduced (xy b.1)) :
    equiv a b = ok (gejEquiv (xyz a) (xyz b)) := by
  rcases a with ⟨p,z⟩
  obtain ⟨q, hq, eq⟩ := WP.spec_imp_exists (negate_spec p)
  obtain ⟨⟨k,⟨_,_⟩⟩, he, hv⟩ := WP.spec_imp_exists (add_ex_spec (q,z) b (by
    change Reduced (xy q); rw [eq]; exact ha.neg) hb)
  simp only [equiv, uncurry, hq, he, bind_tc_ok, equal_refines, zero_val]
  have h := congrArg (fun v : Nat × Gej => v.2.2) hv
  simp only [xyz, eq] at h
  rw [h]
  rfl

end SimplicityCore.Verification.Jets.Secp
