/- Group interpretation of the affine law and the generator constants. -/
import SimplicityCore.Verification.Secp256k1CurveMath
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

open Simplicity Simplicity.Secp
namespace SimplicityCore.Verification.Jets.Secp
local instance : Fact secpP.Prime := ⟨secpP_prime⟩
local instance : Fact secpN.Prime := ⟨secpN_prime⟩

def curve : WeierstrassCurve.Affine F := ⟨0,0,0,0,7⟩
abbrev EC := curve.Point
open WeierstrassCurve.Affine

def coords : EC → Option (F × F)
  | .zero => none
  | .some x y _ => some (x,y)

theorem coords_inj : Function.Injective coords := by
  rintro (_|⟨x,y,h⟩) (_|⟨u,v,k⟩) he <;> simp only [coords,Option.some.injEq,
    Prod.mk.injEq,reduceCtorEq] at he <;> first | contradiction | rfl | obtain ⟨rfl,rfl⟩ := he; rfl

@[simp] theorem coords_zero : coords 0 = none := rfl

theorem curve_eq {x y : F} (h : curve.Nonsingular x y) : y^2 = x^3 + 7 := by
  simpa [curve,equation_iff] using h.1

theorem nonzero_y {x y : F} (h : y^2 = x^3 + 7) : y ≠ 0 := by
  intro e; apply rhs_ne_zero x; rw [← h,e]; ring

theorem no_fixed_y {x y : F} (h : y^2 = x^3 + 7) : y ≠ -y := by
  intro e
  apply mul_ne_zero (show (2 : F) ≠ 0 by decide +kernel) (nonzero_y h)
  rw [two_mul,← sub_neg_eq_add,← e,sub_self]

theorem nonsing {x y : F} (h : y^2 = x^3 + 7) : curve.Nonsingular x y := by
  rw [nonsingular_iff]
  exact ⟨by simpa [curve,equation_iff] using h,.inr (by simpa [curve] using no_fixed_y h)⟩

def point (p : Ge) (h : geIsOnCurve p) : EC :=
  .some p.1 p.2 (nonsing ((ge_iff p).mp h))

theorem point_ne (p : Ge) (h : geIsOnCurve p) : point p h ≠ 0 := Point.some_ne_zero _

theorem coords_neg (p : EC) :
    coords (-p) = (coords p).map (fun q => (q.1,-q.2)) := by
  cases p with
  | zero => rfl
  | some x y h => rw [Point.neg_some]; simp [coords,curve]

theorem coords_add (p q : EC) : coords (p+q) = affineAdd (coords p) (coords q) := by
  rcases p with _|⟨x,y,h⟩
  · rfl
  rcases q with _|⟨u,v,k⟩
  · rfl
  by_cases hx : x = u
  · subst u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((curve_eq h).trans (curve_eq k).symm) with e|e
    · subst v
      have hn : y ≠ curve.negY x y := by simpa [curve] using no_fixed_y (curve_eq h)
      rw [Point.add_self_of_Y_ne hn]
      simp only [coords,affineAdd,if_true,true_and,if_pos (nonzero_y (curve_eq h)),lineSum,
        addY,negAddY,addX,slope_of_Y_ne rfl hn]
      simp [curve,← two_mul]
      ring
    · have hv : y = curve.negY x v := by simpa [curve] using e
      have hn : y ≠ v := by intro he; subst v; exact no_fixed_y (curve_eq h) e
      rw [Point.add_of_Y_eq rfl hv]
      simp [coords,affineAdd,hn]
  · rw [Point.add_of_X_ne hx]
    simp only [coords,affineAdd,if_neg hx,lineSum,addY,negAddY,addX,slope_of_X_ne hx,
      show (y-v)/(x-u) = (v-y)/(u-x) from by rw [← neg_div_neg_eq,neg_sub,neg_sub]]
    simp [curve]
    ring

def transform (a b : F) (p : Option (F × F)) := p.map fun q => (q.1*a,q.2*b)

private theorem transform_line (a b x y u l : F) (ha : a ≠ 0) (h : b^2 = a^3) :
    ( (lineSum x y u l).1*a, (lineSum x y u l).2*b ) =
      lineSum (x*a) (y*b) (u*a) (l*b/a) := by
  have he : (l*b/a)^2 = l^2*a := by rw [div_pow,mul_pow,h]; field_simp
  simp only [lineSum,he]
  congr 1 <;> field_simp

theorem transform_add (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (h : b^2 = a^3)
    (p q : Option (F × F)) : transform a b (affineAdd p q) =
      affineAdd (transform a b p) (transform a b q) := by
  rcases p with _|⟨x,y⟩ <;> rcases q with _|⟨u,v⟩ <;> try rfl
  simp only [affineAdd,transform,Option.map_some,mul_left_inj' ha,mul_left_inj' hb,
    ne_eq,mul_eq_zero,hb,or_false]
  split
  · split
    · rename_i he
      rw [Option.map_some,transform_line _ _ _ _ _ _ ha h]
      have h2 : (2 : F) ≠ 0 := by decide +kernel
      congr 2
      have := he.2
      field_simp
      rw [h]
    · rfl
  · rename_i he
    rw [Option.map_some,transform_line _ _ _ _ _ _ ha h,← sub_mul,← sub_mul]
    have := sub_ne_zero.mpr (Ne.symm he)
    congr 2
    field_simp

theorem double_eq_zero (p : EC) (h : p+p = 0) : p = 0 := by
  rcases p with _|⟨x,y,k⟩
  · rfl
  have e := eq_neg_of_add_eq_zero_left h
  rw [Point.neg_some] at e
  exact (no_fixed_y (curve_eq k) (by simpa [curve] using (Point.some.inj e).2)).elim

/-- The accumulator represents P on the isomorphic curve scaled by c. -/
structure Rep (c : F) (a : Gej) (P : EC) : Prop where
  nz : c ≠ 0
  red : Reduced a.1
  bound : a.2 < secpP
  inf : a.2 = 0 → a.1 = (0,0)
  eq : project a = transform (c^2) (c^3) (coords P)

variable {c : F} {a b : Gej} {P Q : EC}

theorem Rep.zero (hc : c ≠ 0) : Rep c gejInfinity 0 :=
  ⟨hc,⟨secpP_prime.pos,secpP_prime.pos⟩,secpP_prime.pos,fun _ => rfl,rfl⟩

theorem Rep.affine {p : Ge} (hp : Reduced p) (h : geIsOnCurve p) : Rep 1 (p,1) (point p h) := by
  exact ⟨one_ne_zero,hp,show 1 < secpP by decide,by simp,by simp [project,transform,point,coords]⟩

theorem Rep.z_iff (r : Rep c a P) : a.2 = 0 ↔ P = 0 := by
  have he := congrArg Option.isNone r.eq
  simp only [project, cast_zero r.bound, transform, Option.isNone_map] at he
  split at he <;> cases P <;> simp_all only [coords,Option.isNone_none,Option.isNone_some,
    Bool.false_eq_true,reduceCtorEq,Point.zero_def]

theorem Rep.z_ne (r : Rep c a P) (hp : P ≠ 0) : (a.2 : F) ≠ 0 :=
  (cast_zero r.bound).not.mpr (r.z_iff.not.mpr hp)

private theorem dbl_bound (a : Gej) : (gejDouble a).2 < secpP := by
  unfold gejDouble; split
  · exact secpP_prime.pos
  · exact reduced_norm _

theorem Rep.dbl (r : Rep c a P) : Rep c (gejDouble a) (P+P) := by
  have he : project (gejDouble a) = transform (c^2) (c^3) (coords (P+P)) := by
    rw [gejDouble_correct r.bound,r.eq,coords_add,transform_add _ _ (pow_ne_zero _ r.nz)
      (pow_ne_zero _ r.nz) (by ring)]
  refine ⟨r.nz,double_reduced a,dbl_bound _,?_,he⟩
  intro hz
  have h : P+P = 0 := by
    rw [project,if_pos ((cast_zero (dbl_bound _)).mpr hz)] at he
    generalize P+P = Q at he ⊢
    cases Q
    · rfl
    · cases he
  simp [gejDouble,gejIsInfinity,r.z_iff.mpr (double_eq_zero P h),gejInfinity]

private theorem sum_valid (r : Rep c a P) (s : Rep c b Q) :
    (gejAdd a b).2 < secpP ∧ ((gejAdd a b).2 = 0 → (gejAdd a b).1 = (0,0)) := by
  simp only [gejAdd,addEx,gejIsInfinity,beq_iff_eq]
  split
  · exact ⟨s.bound,s.inf⟩
  rename_i ha
  split
  · exact ⟨r.bound,r.inf⟩
  rename_i hb
  generalize hh : feSub (scaleXY b.1 a.2).1 (scaleXY a.1 b.2).1 = h
  have hr : h < secpP := by rw [← hh]; exact reduced_norm _
  split
  · split
    · exact ⟨r.dbl.bound,r.dbl.inf⟩
    · exact ⟨secpP_prime.pos,fun _ => rfl⟩
  rename_i hn
  refine ⟨reduced_norm _,fun hz => ?_⟩
  have he : (feMul a.2 (feMul h b.2) : F) = 0 := (cast_zero (reduced_norm _)).mpr hz
  rw [cast_mul,cast_mul] at he
  exact (mul_ne_zero ((cast_zero r.bound).not.mpr ha)
    (mul_ne_zero ((cast_zero hr).not.mpr hn) ((cast_zero s.bound).not.mpr hb)) he).elim

theorem Rep.add (r : Rep c a P) (s : Rep c b Q) : Rep c (gejAdd a b) (P+Q) := by
  have hv := sum_valid r s
  refine ⟨r.nz,add_reduced r.red s.red,hv.1,hv.2,?_⟩
  rw [gejAdd_correct r.red s.red r.bound s.bound,r.eq,s.eq,coords_add,
    transform_add _ _ (pow_ne_zero _ r.nz) (pow_ne_zero _ r.nz) (by ring)]

theorem Rep.mixed {p : Ge} (r : Rep c a P) (s : Rep c (p,1) Q) :
    Rep c (gejGeAdd a p) (P+Q) := r.add s

theorem Rep.neg (r : Rep c a P) : Rep c (gejNegate a) (-P) := by
  refine ⟨r.nz,r.red.neg,r.bound,fun h => ?_,?_⟩
  · rw [gejNegate,r.inf h]; rfl
  · rw [gejNegate_correct,r.eq,coords_neg]
    cases coords P <;> simp [transform]

theorem Rep.on_curve (r : Rep 1 a P) : gejIsOnCurve a := by
  by_cases hz : a.2 = 0
  · rw [gej_iff,r.inf hz,hz]; simp
  have nz := (cast_zero r.bound).not.mpr hz
  have he := r.eq
  rcases P with _|⟨x,y,h⟩
  · exact (hz (r.z_iff.mpr rfl)).elim
  simp [project,nz,transform,coords] at he
  have e := curve_eq h
  rw [← he.1,← he.2] at e
  field_simp at e
  rw [gej_iff]
  linear_combination e

theorem Rep.normalized (r : Rep 1 a P) :
    (gejNormalize a).map (fun p => ((p.1 : F),(p.2 : F))) = coords P := by
  rw [gejNormalize_correct r.bound,r.eq]
  cases coords P <;> simp [transform]

private theorem smallMul_aux {p : Ge} (s : Rep 1 (p,1) P) (m i : Nat) (r : Rep 1 a Q) :
    Rep 1 (smallMul m p a i) ((2^i : Nat) • Q + (m % 2^i) • P) := by
  induction i generalizing a Q with
  | zero => simpa [smallMul,Nat.mod_one,zero_nsmul] using r
  | succ i ih =>
    rw [smallMul,pow_succ,Nat.mod_mul,add_smul,mul_smul,mul_smul,two_smul]
    by_cases h : m / 2^i % 2 = 0
    · simp only [h,if_true,zero_nsmul,nsmul_zero,add_zero]
      exact ih r.dbl
    · have e : m / 2^i % 2 = 1 := by omega
      simp only [e,one_ne_zero,if_false,one_smul]
      convert ih (r.dbl.mixed s) using 1
      simp only [nsmul_add]; abel

theorem smallMul_correct {p : Ge} (s : Rep 1 (p,1) P) {m i : Nat} (hm : m < 2^i) :
    Rep 1 (smallMul m p gejInfinity i) (m • P) := by
  simpa only [nsmul_zero,zero_add,Nat.mod_eq_of_lt hm] using
    smallMul_aux s m i (Rep.zero one_ne_zero)

def generator := point G (by decide +kernel)
def highGenerator := point H (by decide +kernel)
theorem gen_rep : Rep 1 (G,1) generator := Rep.affine (by unfold Reduced G; decide) _
theorem high_rep : Rep 1 (H,1) highGenerator := Rep.affine (by unfold Reduced H; decide) _

set_option maxRecDepth 4096 in
theorem generator_order : addOrderOf generator = secpN := by
  apply addOrderOf_eq_prime _ (point_ne _ _)
  apply (smallMul_correct gen_rep (show secpN < 2^256 by decide)).z_iff.mp
  decide +kernel

set_option maxRecDepth 4096 in
theorem high_eq : highGenerator = (2^128 : Nat) • generator := by
  apply coords_inj
  rw [← (smallMul_correct gen_rep (show 2^128 < 2^129 by decide)).normalized,
    show gejNormalize (smallMul (2^128) G gejInfinity 129) = some H by decide +kernel]
  rfl

set_option maxRecDepth 4096 in
private theorem lambda_gen : coords (secpLambda • generator) =
    transform secpBeta 1 (coords generator) := by
  rw [← (smallMul_correct gen_rep (show secpLambda < 2^256 by decide)).normalized,
    show gejNormalize (smallMul secpLambda G gejInfinity 256) = some (feMulBeta G.1,G.2)
      by decide +kernel]
  simp [generator,point,coords,transform,feMulBeta,cast_mul]

private def compressPoint : EC → Option (F × Bool)
  | .zero => none
  | .some x y _ => some (x,decide (y.val < (-y).val))

private theorem compress_inj : Function.Injective compressPoint := by
  rintro (_|⟨x,y,h⟩) (_|⟨u,v,k⟩) he <;> try rfl
  · cases he
  · cases he
  simp only [compressPoint,Option.some.injEq,Prod.mk.injEq,decide_eq_decide] at he
  obtain ⟨rfl,he⟩ := he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((curve_eq h).trans (curve_eq k).symm) with e|e
  · subst v; rfl
  rw [e,neg_neg] at he
  exact (no_fixed_y (curve_eq k) (ZMod.val_injective _ (by omega))).elim

local instance : Finite EC := Finite.of_injective _ compress_inj

/-- The generator gives a lower bound on the order. Compression bounds it
above by 2p+1, and a second coset would force a point of order two. -/
theorem curve_order : Nat.card EC = secpN := by
  have h := Nat.card_le_card_of_injective _ compress_inj
  rw [Nat.card_eq_fintype_card (α := Option _),Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool] at h
  have cf : Fintype.card F = secpP := ZMod.card secpP
  rw [cf] at h
  have hd := addOrderOf_dvd_natCard generator
  rw [generator_order] at hd
  obtain ⟨m,hm⟩ := hd
  have hp : 0 < Nat.card EC := Nat.card_pos
  have he : m = 1 ∨ m = 2 := by unfold secpN at hm; unfold secpP at h; omega
  rcases he with rfl|rfl
  · simpa using hm
  obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card' (G := EC) 2 (hm ▸ dvd_mul_left _ _)
  obtain ⟨hz,hn⟩ := addOrderOf_eq_prime_iff.mp hP
  exact (hn (double_eq_zero _ (by rwa [two_smul] at hz))).elim

theorem nsmul_order (P : EC) : secpN • P = 0 := by
  rw [← curve_order]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard P)

theorem mul_ne {m : Nat} (hp : P ≠ 0) (hm : m ≠ 0) (hlt : m < secpN) : m • P ≠ 0 := by
  intro h
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [addOrderOf_eq_prime (nsmul_order P) hp] at hd
  exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd)

private theorem spans (P : EC) : ∃ k : Nat, k • generator = P := by
  letI := Fintype.ofFinite EC
  let f : Fin secpN → EC := fun k => k.val • generator
  have inj : Function.Injective f := by
    intro i j h
    have he := nsmul_eq_nsmul_iff_modEq.mp h
    rw [generator_order,Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at he
    exact Fin.ext he
  have card : Fintype.card (Fin secpN) = Fintype.card EC := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,curve_order]
  obtain ⟨k,hk⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2 P
  exact ⟨k,hk⟩

theorem lambda_eq (P : EC) : coords (secpLambda • P) = transform secpBeta 1 (coords P) := by
  obtain ⟨k,rfl⟩ := spans P
  induction k with
  | zero => simp [zero_nsmul,transform]
  | succ k ih =>
    rw [succ_nsmul,nsmul_add,coords_add,ih,lambda_gen,coords_add,
      transform_add _ _ (by decide +kernel) one_ne_zero (by decide +kernel)]

private theorem Rep.map_result (r : Rep 1 a P) :
    scaleXY a.1 (feInv a.2) = (0,0) ∨ geIsOnCurve (scaleXY a.1 (feInv a.2)) := by
  by_cases hz : a.2 = 0
  · left
    rw [r.inf hz,hz,feInv_zero]
    rfl
  · right
    exact (gejNormalize_on_curve r.on_curve r.bound (by
      simp only [gejNormalize,gejIsInfinity,beq_iff_eq,if_neg hz])).1

/-- The consensus map clears both coordinates if the summands cancel. -/
theorem mapHashes_result {u v : Nat} {p : Ge} (h : mapHashes u v = some p) :
    p = (0,0) ∨ geIsOnCurve p := by
  unfold mapHashes at h
  split at h
  · obtain ⟨ru,hu⟩ := swu_valid u
    obtain ⟨rv,hv⟩ := swu_valid v
    rw [← Option.some.inj h]
    exact ((Rep.affine ru hu).mixed (Rep.affine rv hv)).map_result
  · cases h

end SimplicityCore.Verification.Jets.Secp
