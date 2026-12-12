/- The coordinate formulas interpreted in the secp256k1 prime field. -/
import SimplicityCore.Verification.Secp256k1CurveOps
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

open Simplicity Simplicity.Secp
namespace SimplicityCore.Verification.Jets.Secp

abbrev F := ZMod secpP
local instance : Fact secpP.Prime := ⟨secpP_prime⟩
local instance : Fact secpN.Prime := ⟨secpN_prime⟩

theorem cast_inj {x y : Nat} (hx : x < secpP) (hy : y < secpP) :
    (x : F) = y ↔ x = y := by
  rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem cast_zero {x : Nat} (h : x < secpP) : (x : F) = 0 ↔ x = 0 :=
  by simpa only [Nat.cast_zero] using cast_inj h secpP_prime.pos

@[local simp] theorem cast_norm (x : Nat) : (feNorm x : F) = x := ZMod.natCast_mod _ _
@[local simp] theorem cast_add (x y : Nat) : (feAdd x y : F) = (x : F) + y := by
  rw [feAdd,cast_norm,Nat.cast_add]
@[local simp] theorem cast_mul (x y : Nat) : (feMul x y : F) = (x : F) * y := by
  rw [feMul,cast_norm,Nat.cast_mul]
@[local simp] theorem cast_sqr (x : Nat) : (feSqr x : F) = (x : F)^2 := by
  rw [feSqr,cast_norm,Nat.cast_mul,pow_two]
@[local simp] theorem cast_cube (x : Nat) : (cube x : F) = (x : F)^3 := by
  rw [cube,cast_mul,cast_sqr,pow_succ _ 2]
@[local simp] theorem cast_rhs (x : Nat) : (rhs x : F) = (x : F)^3 + 7 := by
  rw [rhs,cast_add,cast_cube,Nat.cast_ofNat]
@[local simp] theorem cast_neg (x : Nat) : (feNeg x : F) = -(x : F) := by
  rw [feNeg,cast_norm,Nat.cast_sub (reduced_norm x).le,cast_norm,ZMod.natCast_self,zero_sub]

theorem cast_sub (x y : Nat) (hy : y < secpP) : (feSub x y : F) = (x : F) - y := by
  rw [feSub,cast_norm,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]

theorem cast_inv (x : Nat) (hx : (x : F) ≠ 0) : (feInv x : F) = (x : F)⁻¹ := by
  have hn : x % secpP ≠ 0 := by
    intro he
    apply hx
    rw [← ZMod.natCast_mod x secpP,he,Nat.cast_zero]
  have h := congrArg (Nat.cast : Nat → F) (feInv_mul_cancel x hn)
  rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem gej_iff (a : Gej) : gejIsOnCurve a = true ↔
    (a.1.2 : F)^2 = (a.1.1 : F)^3 + 7*(a.2 : F)^6 := by
  rw [gejIsOnCurve,beq_iff_eq,← cast_inj (x := feSqr a.1.2) (y := feAdd (cube a.1.1) (feMul 7 (feSqr (cube a.2)))) (reduced_norm _) (reduced_norm _)]
  simp only [cast_sqr,cast_add,cast_cube,cast_mul,Nat.cast_ofNat,← pow_mul]

theorem ge_iff (p : Ge) : geIsOnCurve p = true ↔ (p.2 : F)^2 = (p.1 : F)^3 + 7 := by
  rw [geIsOnCurve,gej_iff]
  simp

theorem geNegate_on_curve {p : Ge} (h : geIsOnCurve p) : geIsOnCurve (geNegate p) := by
  simp only [ge_iff,geNegate,cast_neg,neg_sq] at h ⊢
  exact h

theorem gejNegate_on_curve {a : Gej} (h : gejIsOnCurve a) : gejIsOnCurve (gejNegate a) := by
  simp only [gej_iff,gejNegate,geNegate,cast_neg,neg_sq] at h ⊢
  exact h

theorem scaleX (p : Ge) (c : Nat) : ((scaleXY p c).1 : F) = (p.1 : F) * (c : F)^2 := by
  unfold scaleXY
  split
  · rename_i h; rw [beq_iff_eq] at h; simp [h]
  · rw [cast_mul,cast_sqr]

theorem scaleY (p : Ge) (c : Nat) : ((scaleXY p c).2 : F) = (p.2 : F) * (c : F)^3 := by
  unfold scaleXY
  split
  · rename_i h; rw [beq_iff_eq] at h; simp [h]
  · rw [cast_mul,cast_cube]

theorem gejRescale_on_curve {a : Gej} (h : gejIsOnCurve a) (c : Nat) :
    gejIsOnCurve (gejRescale a c) := by
  rw [gej_iff] at h ⊢
  simp only [gejRescale,scaleX,scaleY,cast_mul,mul_pow,← pow_mul,h]
  ring

theorem gejNormalize_on_curve {a : Gej} {p : Ge} (h : gejIsOnCurve a)
    (hz : a.2 < secpP) (he : gejNormalize a = some p) :
    geIsOnCurve p ∧ (p.1 : F)*(a.2 : F)^2 = a.1.1 ∧ (p.2 : F)*(a.2 : F)^3 = a.1.2 := by
  simp only [gejNormalize,gejIsInfinity,beq_iff_eq] at he
  split at he
  · contradiction
  rename_i hn
  have nz := (cast_zero hz).not.mpr hn
  obtain rfl := Option.some.inj he
  rw [gej_iff] at h
  simp only [ge_iff,scaleX,scaleY,cast_inv _ nz]
  constructor
  · field_simp
    rw [h,mul_comm (7 : F)]
  · constructor <;> field_simp

private theorem pow_neg_seven :
    (-7 : F)^((secpP-1)/3) ≠ 1 := by
  have hn : (-7 : F) = ↑(secpP - 7) := by
    rw [Nat.cast_sub (by decide : 7 ≤ secpP),ZMod.natCast_self,zero_sub,Nat.cast_ofNat]
  rw [hn,← Nat.cast_pow,← ZMod.natCast_mod _ secpP,← powMod_eq _ _ 256 _ (by decide)]
  have h : powMod secpP (secpP-7) 256 ((secpP-1)/3) = secpBeta := by decide +kernel
  rw [h]
  exact fun h' => secpBeta_cube.2 (by
    have := congrArg ZMod.val h'
    rwa [ZMod.val_natCast,ZMod.val_one] at this)

theorem rhs_ne_zero (x : F) : x^3 + 7 ≠ 0 := by
  intro h
  have e := eq_neg_of_add_eq_zero_left h
  have hx : x ≠ 0 := by
    intro he; rw [he,zero_pow (by decide : 3 ≠ 0),zero_add] at h
    exact (by decide +kernel : (7 : F) ≠ 0) h
  apply pow_neg_seven
  rw [← e,← pow_mul,show 3*((secpP-1)/3) = secpP-1 by decide,ZMod.pow_card_sub_one_eq_one hx]

theorem sqrt_sound {x r : Nat} (h : feSqrt x = some r) : (r : F)^2 = x := by
  have he := ((feSqrt_eq_some_iff _ _).mp h).2.1
  rw [pow_two,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact he

theorem decompress_on_curve {odd : Bool} {x u y : Nat}
    (h : decompress (odd,x) = some (u,y)) :
    u = x % secpP ∧ geIsOnCurve (u,y) ∧ y % 2 = if odd then 1 else 0 := by
  simp only [decompress,liftX,Option.map_eq_some_iff] at h
  obtain ⟨r,hr,he⟩ := h
  have hr' := ((feSqrt_eq_some_iff _ _).mp hr).1
  have eq := sqrt_sound hr
  rw [cast_rhs] at eq
  have rp : r ≠ 0 := by
    intro hz
    apply rhs_ne_zero (feNorm x)
    rw [← eq,hz,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  refine ⟨rfl,?_,?_⟩
  · rw [ge_iff]
    dsimp only
    split
    · exact eq
    · rw [cast_neg,neg_sq,eq]
  · simp only [feIsOdd,feNeg,feNorm,Nat.mod_eq_of_lt hr',
      Nat.mod_eq_of_lt (show secpP - r < secpP by omega)]
    cases odd <;> simp <;> split <;> unfold secpP at * <;> omega

theorem square_iff (x : Nat) : (feSqrt x).isSome ↔ IsSquare (x : F) := by
  rw [feSqrt_iff_isSquare]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,by rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]; exact hy.symm⟩
  · rintro ⟨y,hy⟩
    refine ⟨y.val,?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,hy]

private theorem two_nonsquares {a b : F} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a*b) := by
  by_contra h
  rw [← quadraticChar_neg_one_iff_not_isSquare,map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr ha,quadraticChar_neg_one_iff_not_isSquare.mpr hb] at h
  contradiction

private theorem swu_constants :
    (negC : F)^2 = -3 ∧ 2*(swuD : F) = -1 - (negC : F) ∧
    (swuD : F)^3 = 1 := by decide +kernel

private theorem swu_product (x y t d n : F) (ht : t ≠ 0) (hw : t^2+8 ≠ 0)
    (hn : n^2 = -3) (hd : 2*d = -1-n)
    (hx : x = d + n*t^2/(t^2+8)) (hy : y = -(x+1)) :
    (1 - (t^2+8)^2 / (3*t^2))^3 + 7 =
      ((x^3+7)*(y^3+7)) * (n*(t^2+8)^3/(72*t^3))^2 := by
  have h2 : (2 : F) ≠ 0 := by decide +kernel
  have h3 : (3 : F) ≠ 0 := by decide +kernel
  have h72 : (72 : F) ≠ 0 := by decide +kernel
  have q : x*y = 1 - 24*t^2/(t^2+8)^2 := by
    have hd' : d = (-1-n)/2 := by field_simp; linear_combination hd
    rw [hy,hx,hd']
    field_simp
    linear_combination -(t^2-8)^2 * hn
  have prod : (x^3+7)*(y^3+7) = (x*y)^3+21*(x*y)+42 := by rw [hy]; ring
  rw [prod,q,div_pow,mul_pow n,hn]
  field_simp
  ring

private theorem swu_square (t : Nat) :
    let u := feSqr t
    let w := feAdd u 8
    let v := feNeg (feAdd u (feAdd u u))
    let j := feInv (feMul w v)
    let a := feAdd swuD (feMul (feMul negC u) (feMul v j))
    let b := feNeg (feAdd a 1)
    let c := feAdd 1 (feMul (cube w) j)
    feSqrt (rhs a) = none → feSqrt (rhs b) = none → IsSquare (rhs c : F) := by
  intro u w v j a b c ha hb
  have na : ¬ IsSquare (rhs a : F) := by rw [← square_iff, ha]; decide
  have nb : ¬ IsSquare (rhs b : F) := by rw [← square_iff, hb]; decide
  have h := two_nonsquares na nb
  obtain ⟨hn,hd,hD⟩ := swu_constants
  have hj : (feMul w v : F) ≠ 0 := by
    intro hz
    have ez := (cast_zero (x := feMul w v) (reduced_norm _)).mp hz
    have j0 : j = 0 := by rw [show j = feInv (feMul w v) from rfl, ez,feInv_zero]
    have hv : IsSquare (8 : F) := by
      simpa only [Nat.cast_ofNat] using (square_iff 8).mp (by decide +kernel)
    apply na
    simp only [a,j0,cast_rhs,cast_add,cast_mul,Nat.cast_zero,mul_zero,add_zero,hD]
    convert hv using 1
    norm_num
  have hwv := hj
  rw [cast_mul] at hwv
  have hw := left_ne_zero_of_mul hwv
  have hv := right_ne_zero_of_mul hwv
  have ew : (w : F) = (t : F)^2 + 8 := by simp [w,u]
  have ev : (v : F) = -(3*(t : F)^2) := by simp only [v,u,cast_neg,cast_add,cast_sqr]; ring
  rw [ew] at hw
  have ht : (t : F) ≠ 0 := by intro e; apply hv; rw [ev,e]; ring
  have h3 : (3 : F) ≠ 0 := by decide +kernel
  have ea : (a : F) = (swuD : F) + (negC : F)*(t : F)^2 / ((t : F)^2+8) := by
    simp only [a,j,cast_add,cast_mul,cast_inv _ hj,u,cast_sqr,ew]
    field_simp
  have eb : (b : F) = -((a : F)+1) := by simp [b]
  have ec : (c : F) = 1 - ((t : F)^2+8)^2 / (3*(t : F)^2) := by
    simp only [c,j,cast_add,Nat.cast_one,cast_mul,cast_cube,cast_inv _ hj,ew,ev]
    field_simp
    ring
  rw [cast_rhs,ec,swu_product _ _ _ _ _ ht hw hn hd ea eb]
  rw [cast_rhs,cast_rhs] at h
  exact h.mul (IsSquare.sq _)

private theorem root_on_curve {x y : Nat} (h : feSqrt (rhs x) = some y) :
    geIsOnCurve (x,y) := (ge_iff _).mpr ((sqrt_sound h).trans (cast_rhs x))

theorem swu_valid (t : Nat) : Reduced (swu t) ∧ geIsOnCurve (swu t) := by
  let u := feSqr t
  let w := feAdd u 8
  let v := feNeg (feAdd u (feAdd u u))
  let j := feInv (feMul w v)
  let a := feAdd swuD (feMul (feMul negC u) (feMul v j))
  let b := feNeg (feAdd a 1)
  let c := feAdd 1 (feMul (cube w) j)
  have signed (p : Ge) (hp : Reduced p ∧ geIsOnCurve p) :
      let q := if feIsOdd t then geNegate p else p
      Reduced q ∧ geIsOnCurve q := by
    split
    · exact ⟨hp.1.neg,geNegate_on_curve hp.2⟩
    · exact hp
  have root {x y : Nat} (hx : x < secpP) (h : feSqrt (rhs x) = some y) :
      Reduced (x,y) ∧ geIsOnCurve (x,y) :=
    ⟨⟨hx,((feSqrt_eq_some_iff _ _).mp h).1⟩,root_on_curve h⟩
  unfold swu
  apply signed
  dsimp only
  split
  · rename_i ha
    exact root (reduced_norm _) ha
  · rename_i ha
    split
    · rename_i hb
      exact root (reduced_norm _) hb
    · rename_i hb
      have hc : (feSqrt (rhs c)).isSome := (square_iff _).mpr (swu_square t ha hb)
      obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hc
      have h := root (x := c) (reduced_norm _) hr
      simp only [feSqrt] at hr
      split at hr
      · obtain rfl := Option.some.inj hr; exact h
      · cases hr

theorem swu_on_curve (t : Nat) : geIsOnCurve (swu t) := (swu_valid t).2

private theorem halves : (↑((secpP+3)/2) : F) = 3/2 := by decide +kernel

private theorem tangent (x y z : F) (h : y^2 = x^3 + 7*z^6) :
    let l := 3 / 2 * x^2
    let u := l^2 + (-(x*y^2) + -(x*y^2))
    (-(l*(u + -(x*y^2)) + (y^2)^2))^2 = u^3 + 7*(y*z)^6 := by
  dsimp only
  have h2 : (2 : F) ≠ 0 := by decide +kernel
  field_simp
  linear_combination 64 * y^6 * h

theorem gejDouble_on_curve {a : Gej} (h : gejIsOnCurve a) : gejIsOnCurve (gejDouble a) := by
  unfold gejDouble
  split
  · rfl
  · rw [gej_iff] at h ⊢
    simp only [cast_add,cast_sqr,cast_neg,cast_mul,halves]
    exact tangent _ _ _ h

private theorem chord (u s v t z : F) (ha : s^2 = u^3 + 7*z^6) (hb : t^2 = v^3 + 7*z^6) :
    let h := v-u
    let i := s-t
    let x := i^2 - (h^2*h + (u*h^2 + u*h^2))
    ((x-u*h^2)*i-s*(h^2*h))^2 = x^3+7*(z*h)^6 := by
  intro h i x
  linear_combination (x-u*h^2)*h^3*(hb-ha) + h^6*ha

private theorem scaled_on_curve {a : Gej} (h : gejIsOnCurve a) (z : Nat) :
    ((scaleXY a.1 z).2 : F)^2 = ((scaleXY a.1 z).1 : F)^3 + 7*((a.2 : F)*z)^6 := by
  have he := (gej_iff _).mp (gejRescale_on_curve h z)
  simpa only [gejRescale,cast_mul] using he

private theorem chord_on_curve (p q : Ge) (z w : Nat)
    (hp : Reduced p) (hq : Reduced q)
    (ha : (p.2 : F)^2 = (p.1 : F)^3 + 7*((z : F)*w)^6)
    (hb : (q.2 : F)^2 = (q.1 : F)^3 + 7*((z : F)*w)^6) :
    let h := feSub q.1 p.1
    let i := feSub p.2 q.2
    let h₂ := feSqr h
    let h₃ := feMul h₂ h
    let v := feMul p.1 h₂
    let x := feSub (feSqr i) (feAdd h₃ (feAdd v v))
    let y := feSub (feMul (feSub x v) i) (feMul p.2 h₃)
    gejIsOnCurve ((x,y),feMul z (feMul h w)) := by
  intro h i h₂ h₃ v x y
  have eh : (h : F) = (q.1 : F) - p.1 := cast_sub _ _ hp.1
  have ei : (i : F) = (p.2 : F) - q.2 := cast_sub _ _ hq.2
  have ex : (x : F) = (feSqr i : F) - (feAdd h₃ (feAdd v v) : F) :=
    cast_sub _ _ (reduced_norm _)
  have ey : (y : F) = (feMul (feSub x v) i : F) - (feMul p.2 h₃ : F) :=
    cast_sub _ _ (reduced_norm _)
  have hv : v < secpP := reduced_norm _
  rw [gej_iff]
  simp only [ey,ex,cast_sub x v hv,cast_mul,cast_add,cast_sqr,h₃,h₂,v,eh,ei]
  rw [mul_comm ((q.1 : F)-p.1) (w : F), ← mul_assoc (z : F)]
  exact chord _ _ _ _ _ ha hb

theorem gejAdd_on_curve {a b : Gej} (ra : Reduced a.1) (rb : Reduced b.1)
    (ha : gejIsOnCurve a) (hb : gejIsOnCurve b) : gejIsOnCurve (gejAdd a b) := by
  have s := scaled_on_curve ha b.2
  have t := scaled_on_curve hb a.2
  rw [mul_comm (b.2 : F)] at t
  have h := chord_on_curve _ _ a.2 b.2 (ra.scaleXY b.2) (rb.scaleXY a.2) s t
  simp only [gejAdd,addEx]
  split
  · exact hb
  split
  · exact ha
  split
  · split
    · exact gejDouble_on_curve ha
    · rfl
  · exact h

theorem gejGeAddEx_on_curve {a : Gej} {p : Ge} (ra : Reduced a.1) (rp : Reduced p)
    (ha : gejIsOnCurve a) (hp : geIsOnCurve p) : gejIsOnCurve (gejGeAddEx a p).2 :=
  gejAdd_on_curve (b := (p,1)) ra rp ha hp

/-- Interpret a Jacobian triple as an affine pair or the point at infinity. -/
def project (a : Gej) : Option (F × F) :=
  if (a.2 : F) = 0 then none
  else some ((a.1.1 : F) / (a.2 : F)^2, (a.1.2 : F) / (a.2 : F)^3)

def lineSum (x y u slope : F) : F × F :=
  let X := slope^2-x-u
  (X, slope*(x-X)-y)

/-- The chord and tangent law on y² = x³ + 7. -/
def affineAdd : Option (F × F) → Option (F × F) → Option (F × F)
  | none, q => q
  | p, none => p
  | some (x,y), some (u,v) =>
    if x = u then
      if y = v ∧ y ≠ 0 then some (lineSum x y x (3*x^2/(2*y))) else none
    else some (lineSum x y u ((v-y)/(u-x)))

theorem gejNormalize_correct {a : Gej} (hz : a.2 < secpP) :
    (gejNormalize a).map (fun p => ((p.1 : F),(p.2 : F))) = project a := by
  simp only [gejNormalize, gejIsInfinity, beq_iff_eq,project,cast_zero hz]
  split
  · rfl
  · rename_i h
    simp only [Option.map_some,scaleX,scaleY,cast_inv _ ((cast_zero hz).not.mpr h),
      div_eq_mul_inv, inv_pow]

theorem gejRescale_correct (a : Gej) (c : Nat) (hc : (c : F) ≠ 0) :
    project (gejRescale a c) = project a := by
  simp only [project,gejRescale,cast_mul,scaleX,scaleY,mul_eq_zero,hc,or_false]
  split
  · rfl
  · congr 2 <;> field_simp

theorem gejNegate_correct (a : Gej) :
    project (gejNegate a) = (project a).map (fun p => (p.1,-p.2)) := by
  simp only [project,gejNegate,geNegate,cast_neg,neg_div]
  split <;> rfl

private theorem tangent_correct (x y z : F) (hz : z ≠ 0) :
    let l := 3/2*x^2
    let u := l^2+(-(x*y^2) + -(x*y^2))
    let v := -(l*(u + -(x*y^2)) + (y^2)^2)
    (if y*z = 0 then none else some (u/(y*z)^2,v/(y*z)^3)) =
      affineAdd (some (x/z^2,y/z^3)) (some (x/z^2,y/z^3)) := by
  simp only [affineAdd, if_true, true_and,mul_eq_zero, hz,or_false]
  by_cases hy : y = 0
  · simp [hy]
  have h2 : (2 : F) ≠ 0 := by decide +kernel
  rw [if_neg hy,if_pos (div_ne_zero hy (pow_ne_zero _ hz))]
  unfold lineSum
  congr 2 <;> field_simp <;> ring

theorem gejDouble_correct {a : Gej} (hz : a.2 < secpP) :
    project (gejDouble a) = affineAdd (project a) (project a) := by
  simp only [gejDouble,gejIsInfinity,beq_iff_eq]
  split
  · rename_i h
    simp [project,h,gejInfinity,affineAdd]
  · rename_i h
    have hn := (cast_zero hz).not.mpr h
    simp only [project,cast_add,cast_sqr,cast_mul,cast_neg,halves,if_neg hn]
    exact tangent_correct _ _ _ hn

private theorem chord_correct (u s v t z : F) (hz : z ≠ 0) (hne : v - u ≠ 0) :
    let h := v-u
    let i := s-t
    let x := i^2 - (h^2*h + (u*h^2 + u*h^2))
    let y := (x-u*h^2)*i-s*(h^2*h)
    some (x/(z*h)^2,y/(z*h)^3) =
      affineAdd (some (u/z^2,s/z^3)) (some (v/z^2,t/z^3)) := by
  have h : u/z^2 ≠ v/z^2 := fun he =>
    hne (sub_eq_zero.mpr ((div_left_inj' (pow_ne_zero _ hz)).mp he).symm)
  simp only [affineAdd,if_neg h,lineSum,← sub_div]
  congr 2 <;> field_simp <;> ring

private theorem project_shared {a : Gej} {z : Nat} (ha : (a.2 : F) ≠ 0) (hz : (z : F) ≠ 0) :
    project a = some (((scaleXY a.1 z).1 : F)/((a.2 : F)*z)^2,
      ((scaleXY a.1 z).2 : F)/((a.2 : F)*z)^3) := by
  rw [project,if_neg ha,scaleX,scaleY]
  congr 2 <;> field_simp

private theorem chord_project (p q : Ge) (z w : Nat) (hp : Reduced p) (hq : Reduced q)
    (hz : (z : F) ≠ 0) (hw : (w : F) ≠ 0) (hne : feSub q.1 p.1 ≠ 0) :
    let h := feSub q.1 p.1
    let i := feSub p.2 q.2
    let h₂ := feSqr h
    let h₃ := feMul h₂ h
    let v := feMul p.1 h₂
    let x := feSub (feSqr i) (feAdd h₃ (feAdd v v))
    let y := feSub (feMul (feSub x v) i) (feMul p.2 h₃)
    project ((x,y),feMul z (feMul h w)) =
      affineAdd (some ((p.1 : F)/((z : F)*w)^2,(p.2 : F)/((z : F)*w)^3))
        (some ((q.1 : F)/((z : F)*w)^2,(q.2 : F)/((z : F)*w)^3)) := by
  have hh := (cast_zero (x := feSub q.1 p.1) (reduced_norm _)).not.mpr hne
  rw [cast_sub _ _ hp.1] at hh
  have sm (a x y : Nat) := cast_sub a (feMul x y) (reduced_norm _)
  have sa (a x y : Nat) := cast_sub a (feAdd x y) (reduced_norm _)
  simp only [project,sm,sa,cast_sub _ _ hp.1,cast_sub _ _ hq.2,cast_mul,cast_sqr,cast_add]
  rw [mul_comm ((q.1 : F)-p.1) (w : F),← mul_assoc (z : F),
    if_neg (mul_ne_zero (mul_ne_zero hz hw) hh)]
  exact chord_correct _ _ _ _ _ (mul_ne_zero hz hw) hh

theorem gejAdd_correct {a b : Gej} (ra : Reduced a.1) (rb : Reduced b.1)
    (za : a.2 < secpP) (zb : b.2 < secpP) :
    project (gejAdd a b) = affineAdd (project a) (project b) := by
  simp only [gejAdd,addEx,gejIsInfinity,beq_iff_eq]
  split
  · rename_i h
    rw [show project a = none by simp [project,h]]
    rfl
  rename_i ha
  split
  · rename_i h
    rw [show project b = none by simp [project,h]]
    cases project a <;> rfl
  rename_i hb
  have hz := (cast_zero za).not.mpr ha
  have hw := (cast_zero zb).not.mpr hb
  have ea := project_shared hz hw
  have eb := project_shared hw hz
  rw [mul_comm (b.2 : F)] at eb
  have hp := ra.scaleXY b.2
  have hq := rb.scaleXY a.2
  generalize scaleXY a.1 b.2 = p at ea hp ⊢
  generalize scaleXY b.1 a.2 = q at eb hq ⊢
  split
  · rename_i hx
    have ex := (cast_zero (x := feSub q.1 p.1) (reduced_norm _)).mpr hx
    rw [cast_sub _ _ hp.1,sub_eq_zero] at ex
    split
    · rename_i hy
      have ey := (cast_zero (x := feSub p.2 q.2) (reduced_norm _)).mpr hy
      rw [cast_sub _ _ hq.2,sub_eq_zero] at ey
      rw [ex,← ey,← ea] at eb
      rw [eb]
      exact gejDouble_correct za
    · rename_i hy
      have ey := (cast_zero (x := feSub p.2 q.2) (reduced_norm _)).not.mpr hy
      rw [cast_sub _ _ hq.2] at ey
      have hne := mt (div_left_inj' (pow_ne_zero 3 (mul_ne_zero hz hw))).mp
        (sub_ne_zero.mp ey)
      rw [ea,eb,ex]
      simp only [affineAdd,if_true,hne,false_and,if_false]
      rfl
  · rw [ea,eb]
    exact chord_project p q _ _ hp hq hz hw (by assumption)

theorem gejGeAddEx_ratio {a : Gej} (p : Ge) (hz : a.2 ≠ 0) :
    (gejGeAddEx a p).2.2 = feMul a.2 (gejGeAddEx a p).1 := by
  simp only [gejGeAddEx,addEx,gejIsInfinity,beq_iff_eq,hz,if_false,Nat.one_ne_zero]
  split
  · split
    · simp only [gejDouble,gejIsInfinity,beq_iff_eq,hz,if_false,feMul,Nat.mul_comm]
    · simp [gejInfinity,feMul,feNorm]
  · rfl

end SimplicityCore.Verification.Jets.Secp
