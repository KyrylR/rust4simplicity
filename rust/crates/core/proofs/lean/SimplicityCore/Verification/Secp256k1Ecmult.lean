import SimplicityCore.Verification.Secp256k1Group
import SimplicityCore.Verification.Secp256k1Recode

open Simplicity Simplicity.Secp
namespace SimplicityCore.Verification.Jets.Secp
local instance : Fact secpP.Prime := ⟨secpP_prime⟩
local instance : Fact secpN.Prime := ⟨secpN_prime⟩

/-! ### Strauss odd multiples and their common denominator -/

section

variable {c : F} {a : Gej} {p : Ge} {P : EC}

abbrev AtScale (c : F) (p : Ge) (P : EC) := Rep c (p,1) P

theorem at_iff : AtScale c p P ↔ c ≠ 0 ∧ Reduced p ∧
    some ((p.1 : F),(p.2 : F)) = transform (c^2) (c^3) (coords P) := by
  constructor
  · intro r
    exact ⟨r.nz,r.red,by simpa [project] using r.eq⟩
  · rintro ⟨nz,red,e⟩
    exact ⟨nz,red,show 1 < secpP by decide,by simp,by simpa [project] using e⟩

theorem Rep.top (r : Rep c a P) (hp : P ≠ 0) : AtScale (c*a.2) a.1 P := by
  have hz := r.z_ne hp
  refine at_iff.mpr ⟨mul_ne_zero r.nz hz,r.red,?_⟩
  have he := r.eq
  rcases P with _|⟨x,y,h⟩
  · exact (hp rfl).elim
  simp [project,hz,transform,coords] at he
  simp only [transform,coords,Option.map_some,Option.some.injEq,Prod.mk.injEq,mul_pow,← mul_assoc]
  exact ⟨(div_eq_iff (pow_ne_zero _ hz)).mp he.1,(div_eq_iff (pow_ne_zero _ hz)).mp he.2⟩

theorem rescale_top (r : AtScale c p P) {d : Nat} (hd : (d : F) ≠ 0) :
    AtScale (c*d) (scaleXY p d) P := by
  have he := (at_iff.mp r).2.2
  refine at_iff.mpr ⟨mul_ne_zero r.nz hd,r.red.scaleXY _,?_⟩
  cases h : coords P <;> simp [h,transform,scaleX,scaleY,mul_pow,← mul_assoc] at he ⊢
  simp [he.1,he.2]

theorem from_top {z : Nat} (hc : c ≠ 0) (hz : z < secpP)
    (r : AtScale (c*z) p P) : Rep c (p,z) P := by
  have hn := right_ne_zero_of_mul r.nz
  have he := (at_iff.mp r).2.2
  refine ⟨hc,r.red,hz,fun h => (hn ((cast_zero hz).mpr h)).elim,?_⟩
  cases h : coords P <;> simp [h,project,hn,transform,mul_pow,← mul_assoc] at he ⊢
  exact ⟨(div_eq_iff (pow_ne_zero _ hn)).mpr he.1,(div_eq_iff (pow_ne_zero _ hn)).mpr he.2⟩

theorem Rep.restore {z : Nat} (r : Rep (z : F) a P) :
    Rep 1 (a.1,feMul a.2 z) P := by
  by_cases h : P = 0
  · have he := r.z_iff.mpr h
    rw [h,r.inf he,he,show feMul 0 z = 0 by simp [feMul,feNorm]]
    exact Rep.zero one_ne_zero
  apply from_top (z := feMul a.2 z) one_ne_zero (reduced_norm _)
  rw [cast_mul,one_mul,mul_comm]
  exact r.top h

theorem at_beta (r : AtScale c p P) : AtScale c (feMulBeta p.1,p.2) (secpLambda • P) := by
  refine at_iff.mpr ⟨r.nz,⟨reduced_norm _,r.red.2⟩,?_⟩
  have he := (at_iff.mp r).2.2
  rw [lambda_eq]
  cases h : coords P <;> simp [h,transform,feMulBeta,cast_mul] at he ⊢
  rw [he.1,he.2,mul_right_comm]
  exact ⟨rfl,rfl⟩

def entry (P : EC) (j : Nat) := (2*j+1) • P

def TableOK (t : List Ge) (z : Nat) (P : EC) :=
  ∀ j < 8, AtScale z (t.getD j (0,0)) (entry P j)

private theorem share_fixed (rs : List Nat) (i j : Nat) (hj : i ≤ j)
    (t : List Ge) (s : Nat) :
    (shareZ rs t s i).getD j (0,0) = t.getD j (0,0) := by
  induction i generalizing t s with
  | zero => rfl
  | succ i ih =>
    rw [shareZ,ih (by omega)]
    simp [show i ≠ j by omega]

private theorem share_lower (P : EC) (C : Nat → F) (rs : List Nat) (i : Nat)
    (hc : C i ≠ 0)
    (hr : ∀ j < i, C (j+1) = C j * rs.getD (j+1) 0)
    (t : List Ge) (hl : i ≤ t.length)
    (ht : ∀ j < i, AtScale (C j) (t.getD j (0,0)) (entry P j))
    (s : Nat) (hs : (s : F) ≠ 0) (j : Nat) (hj : j < i) :
    AtScale (C i * s) ((shareZ rs t s i).getD j (0,0)) (entry P j) := by
  induction i generalizing s t with
  | zero => omega
  | succ i ih =>
    let d := feMul s (rs.getD (i+1) 0)
    have he : C (i+1) * s = C i * d := by rw [hr i (by omega),mul_right_comm, mul_assoc,cast_mul]
    have hz : C i * d ≠ 0 := he ▸ mul_ne_zero hc hs
    have hi : i < t.length := hl
    rw [he,shareZ]
    by_cases h : j = i
    · subst j
      rw [share_fixed _ i i le_rfl,read_set _ _ _ hi,if_pos rfl]
      exact rescale_top (ht _ (by omega)) (right_ne_zero_of_mul hz)
    · refine ih (left_ne_zero_of_mul hz) (fun k hk => hr k (by omega)) _
        (by rw [List.length_set]; omega) ?_ d (right_ne_zero_of_mul hz) (by omega)
      intro k hk
      rw [read_set _ _ _ hi,if_neg (by omega)]
      exact ht _ (by omega)

private theorem build_correct {d : Ge} (hd : AtScale c d (P+P)) (hp : P ≠ 0)
    (q : Gej) (t : List Ge) (rs : List Nat) (i : Nat) (lo : 0 < i) (hi : i ≤ 8)
    (ht : t.length = 8) (hr : rs.length = 8)
    (r : Rep c q (entry P (i-1))) (C : Nat → F) (he : C (i-1) = c*q.2)
    (hs : ∀ j < i, AtScale (C j) (t.getD j (0,0)) (entry P j))
    (hz : ∀ j, j+1 < i → C (j+1) = C j * rs.getD (j+1) 0) :
    let u := buildTable d q t rs i
    ∀ z : Nat, (z : F) = c*u.1.2 → TableOK (shareZ u.2.2 u.2.1 1 7) z P := by
  rw [buildTable]
  split
  · rename_i h
    let p := gejGeAddEx q d
    have hq : entry P (i-1) ≠ 0 := mul_ne hp (by omega) (by unfold secpN; omega)
    have hn : entry P i ≠ 0 := mul_ne hp (by omega) (by unfold secpN; omega)
    have rp : Rep c p.2 (entry P i) := by
      rw [show entry P i = entry P (i-1) + (P+P) by
        unfold entry; rw [show 2*i+1 = (2*(i-1)+1)+2 by omega,add_smul,two_smul]]
      exact r.mixed hd
    let D := fun j => if j = i then c * p.2.2 else C j
    refine build_correct hd hp p.2 _ _ (i+1) (by omega) h (by simpa) (by simpa) rp D
      (by simp [D]) ?_ ?_
    · intro j hj
      rw [read_set _ _ _ (show i < t.length by omega)]
      by_cases e : i = j
      · subst j; rw [if_pos rfl]; simpa [D] using rp.top hn
      · rw [if_neg e,show D j = C j by simp [D,Ne.symm e]]
        exact hs _ (by omega)
    · intro j hj
      rw [read_set _ _ _ (show i < rs.length by omega)]
      by_cases e : i = j+1
      · have eq : C j = c*q.2 := by rw [← he,show i-1 = j by omega]
        rw [if_pos e,← e,show D i = _ from if_pos rfl,show D j = C j by simp [D,show j ≠ i by omega],
          eq,mul_assoc,← cast_mul]
        exact congrArg (fun z : Nat => c * (z : F)) (gejGeAddEx_ratio d (r.z_iff.not.mpr hq))
      · simp only [D,if_neg e,if_neg (Ne.symm e),if_neg (show j ≠ i by omega)]
        exact hz _ (by omega)
  · have e : i = 8 := by omega
    subst i
    dsimp only
    intro z h j hj
    change (z : F) = c*q.2 at h
    rw [h,← he]
    by_cases e : j = 7
    · subst j
      rw [share_fixed _ 7 7 le_rfl]
      exact hs _ (by decide)
    · simpa using share_lower P C rs 7 (hs 7 (by decide)).nz
        (fun k hk => hz k (by omega)) t (by omega) (fun k hk => hs k (by omega))
        1 (by simp) j (by omega)
termination_by 8 - i

theorem table_correct (r : Rep 1 a P) (hp : P ≠ 0) :
    TableOK (oddMultiples a).1 (oddMultiples a).2 P := by
  let d := gejDouble a
  let p := scaleXY a.1 d.2
  have hn : P+P ≠ 0 := fun e => hp (double_eq_zero P e)
  have hd : AtScale d.2 d.1 (P+P) := by simpa [d] using r.dbl.top hn
  have h : AtScale ((d.2 : F)*a.2) p P := by
    rw [mul_comm,← one_mul (a.2 : F)]
    exact rescale_top (r.top hp) (r.dbl.z_ne hn)
  have he : entry P 0 = P := by simp [entry]
  have hr : Rep d.2 (p,a.2) (entry P 0) := he.symm ▸ from_top hd.nz r.bound h
  apply build_correct hd hp (p,a.2) (List.replicate 8 p) (List.replicate 8 0) 1
    (by decide) (by decide) (by simp) (by simp) hr (fun _ => (d.2 : F)*a.2) rfl
  · intro j hj
    rw [show j = 0 by omega,he]
    exact h
  · intros; omega
  · dsimp only [oddMultiples]
    rw [cast_mul,mul_comm]

end

/-! ### Joint signed-digit multiplication -/

variable {r : Gej} {P Q : EC} {z : Nat} {t : List Ge} {d : Digit}

private theorem signed_add {p : Ge} (hr : Rep (z : F) r Q)
    (hp : AtScale z p (d.1 • P)) :
    Rep (z : F) (gejGeAdd r (if d.2 then geNegate p else p)) (Q + digitVal d • P) := by
  unfold digitVal
  split
  · rw [neg_zsmul,natCast_zsmul]
    exact hr.mixed hp.neg
  · rw [natCast_zsmul]
    exact hr.mixed hp

private theorem addDigit_correct (hr : Rep (z : F) r Q) (hd : Fits false d)
    (ht : d.1 ≠ 0 → TableOK t z P) (lam : Bool) :
    Rep (z : F) (addDigit r d t lam) (Q + digitVal d • (if lam then secpLambda • P else P)) := by
  by_cases he : d.1 = 0
  · simp only [addDigit,he,true_or,if_true,digitVal,Nat.cast_zero,neg_zero,ite_self,
      zero_zsmul,add_zero]
    exact hr
  have h : d.1 < 16 ∧ d.1 % 2 = 1 := ⟨hd.1,hd.2.resolve_left he⟩
  have hp := ht he (d.1/2) (by omega)
  rw [entry,show 2*(d.1/2)+1 = d.1 by omega] at hp
  rw [addDigit,if_neg (by omega)]
  have es (p : Ge) : (p.1,if d.2 then feNeg p.2 else p.2) =
      (if d.2 then geNegate p else p) := by split <;> rfl
  cases lam
  · simp only [Bool.false_eq_true,if_false,es]
    exact signed_add (d := d) hr hp
  · have hb := at_beta hp
    rw [← mul_smul,mul_comm,mul_smul] at hb
    simp only [if_true]
    have h := signed_add (d := d) hr hb
    rw [← es] at h
    exact h

private theorem addGenerator_correct {p : Ge} (hr : Rep (z : F) r Q) (hd : Fits true d)
    (hp : AtScale 1 p P) :
    Rep (z : F) (addGenerator r d p z) (Q + digitVal d • P) := by
  by_cases he : d.1 = 0
  · simp only [addGenerator,he,if_true,digitVal,Nat.cast_zero,neg_zero,ite_self,
      zero_zsmul,add_zero]
    exact hr
  have h : d.1 < 2^14 := hd.1
  have ha := smallMul_correct hp h
  have hn : d.1 • P ≠ 0 := mul_ne (hp.z_iff.not.mp one_ne_zero) he
    (h.trans (show 2^14 < secpN by decide))
  have nz := ha.z_ne hn
  have hh := rescale_top (ha.top hn) (d := feMul (feInv (smallMul d.1 p gejInfinity 14).2) z)
    (by rw [cast_mul,cast_inv _ nz]; exact mul_ne_zero (inv_ne_zero nz) hr.nz)
  rw [one_mul,cast_mul,cast_inv _ nz,mul_inv_cancel_left₀ nz] at hh
  rw [addGenerator,if_neg he]
  exact signed_add hr hh

private theorem strauss_correct {a b g h : List Digit} (ha : ValidDigits false a)
    (hb : ValidDigits false b) (hg : ValidDigits true g) (hh : ValidDigits true h)
    (ht : ∀ i, (a.getD i (0,false)).1 ≠ 0 ∨ (b.getD i (0,false)).1 ≠ 0 → TableOK t z P)
    (n : Nat) (hn : n ≤ 129) (hr : Rep (z : F) r Q) :
    Rep (z : F) (strauss t z a b g h r n)
      ((2^n : ℤ) • Q + digitsVal a n • P + digitsVal b n • (secpLambda • P) +
       digitsVal g n • generator + digitsVal h n • highGenerator) := by
  induction n generalizing r Q with
  | zero => simpa [strauss,digitsVal] using hr
  | succ n ih =>
    have hi : n < 129 := hn
    have u := addDigit_correct hr.dbl (ha n hi) (fun h => ht n (.inl h)) false
    have v := addDigit_correct u (hb n hi) (fun h => ht n (.inr h)) true
    have s := addGenerator_correct v (hg n hi) gen_rep
    have w := addGenerator_correct s (hh n hi) high_rep
    rw [strauss]
    convert ih hi.le w using 1
    simp only [digitsVal,Finset.sum_range_succ,add_zsmul,mul_zsmul,pow_succ,two_zsmul,
      Bool.false_eq_true,if_false,if_true,zsmul_add]
    abel

theorem scalar_action {k : ℤ} {m : Nat} (P : EC) (h : (k : Scalar) = m) :
    k • P = m • P := by
  by_cases hp : P = 0
  · rw [hp,zsmul_zero,nsmul_zero]
  rw [← natCast_zsmul,zsmul_eq_zsmul_iff_modEq,addOrderOf_eq_prime (nsmul_order P) hp]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)

theorem action_norm (k : Nat) (P : EC) : scNorm k • P = k • P := by
  rw [← natCast_zsmul]
  exact scalar_action P (by rw [Int.cast_natCast,sc_cast])

private theorem gen_split (g : Nat) :
    (g % 2^128) • generator + (g / 2^128) • highGenerator = g • generator := by
  rw [high_eq,← mul_smul,Nat.mul_comm,← add_smul,Nat.mod_add_div]

private theorem run_correct {a b : Nat} (ha : Short a) (hb : Short b)
    (ht : a ≠ 0 ∨ b ≠ 0 → TableOK t z P) (hz : (z : F) ≠ 0) (g : Nat) (hg : g < secpN) :
    let q := strauss t z (wnaf a false) (wnaf b false)
      (wnaf (g % 2^128) true) (wnaf (g / 2^128) true) gejInfinity 129
    Rep 1 (q.1,feMul q.2 z)
      (a • P + b • (secpLambda • P) + g • generator) := by
  obtain ⟨va,ea⟩ := wnaf_correct false ha
  obtain ⟨vb,eb⟩ := wnaf_correct false hb
  have lo : Short (g % 2^128) := by unfold Short secpN; omega
  have hi : Short (g / 2^128) := by unfold Short secpN at *; omega
  obtain ⟨vg,eg⟩ := wnaf_correct true lo
  obtain ⟨vh,eh⟩ := wnaf_correct true hi
  have valid : ∀ i, ( (wnaf a false).getD i (0,false)).1 ≠ 0 ∨
      ((wnaf b false).getD i (0,false)).1 ≠ 0 → TableOK t z P := by
    intro i h
    apply ht
    by_contra! e
    simp only [e.1,e.2,wnaf_zero,ne_eq,not_true_eq_false,or_self] at h
  have r := (strauss_correct va vb vg vh valid 129 le_rfl (Rep.zero hz)).restore
  rw [zsmul_zero,zero_add,scalar_action _ ea,scalar_action _ eb,scalar_action _ eg,
    scalar_action _ eh,add_assoc (_ + _),gen_split g] at r
  exact r

private theorem split_action {k a b : Nat} (P : EC)
    (he : (a : Scalar) + b * (secpLambda : Scalar) = k) :
    a • P + b • (secpLambda • P) = k • P := by
  rw [← mul_smul,← add_smul,← natCast_zsmul]
  exact scalar_action P (by push_cast; exact he)

theorem ecmult_correct (k g : Nat) {a : Gej} (ha : Rep 1 a P) :
    Rep 1 (ecmult k a g) (k • P + g • generator) := by
  rw [← action_norm k P,← action_norm g generator,ecmult]
  split
  · rename_i he
    have hz : scNorm k • P = 0 := by
      simp only [Bool.or_eq_true,beq_iff_eq,gejIsInfinity,ha.z_iff] at he
      rcases he with h|h
      · rw [h,zero_nsmul]
      · rw [h,nsmul_zero]
    have h : Short 0 := ⟨secpN_prime.pos,.inl (by decide)⟩
    have r := run_correct (P := P) (t := List.replicate 8 (0,0)) (z := 1) h h
      (by simp) (by simp) _ (sc_bound g)
    rw [zero_nsmul,zero_nsmul,add_zero] at r
    rw [hz]
    exact r
  · rename_i hn
    have hp : P ≠ 0 := ha.z_iff.not.mp (fun e => hn (by simp [gejIsInfinity,e]))
    have ht := table_correct ha hp
    obtain ⟨h₁,h₂,he⟩ := split_correct (sc_bound k)
    have r := run_correct h₁ h₂ (fun _ => ht) (ht 0 (by decide)).nz _ (sc_bound g)
    rw [split_action P he] at r
    exact r

/-- At infinity the wire may carry arbitrary X and Y. Strauss skips the
variable point before looking at either coordinate. -/
theorem ecmult_on_curve {a : Gej} (red : Reduced a.1) (bound : a.2 < secpP)
    (h : gejIsOnCurve a) (k g : Nat) : gejIsOnCurve (ecmult k a g) := by
  by_cases hz : a.2 = 0
  · have he : ecmult k a g = ecmult k gejInfinity g := by
      simp only [ecmult,gejIsInfinity,hz,gejInfinity,beq_self_eq_true,Bool.or_true,if_true]
    rw [he]
    exact (ecmult_correct k g (Rep.zero one_ne_zero)).on_curve
  · let p := scaleXY a.1 (feInv a.2)
    have hn : gejNormalize a = some p := by
      simp only [gejNormalize,gejIsInfinity,beq_iff_eq,if_neg hz,p]
    have hp := (gejNormalize_on_curve h bound hn).1
    have r : Rep 1 a (point p hp) := by
      refine ⟨one_ne_zero,red,bound,fun e => (hz e).elim,?_⟩
      rw [← gejNormalize_correct bound,hn]
      simp [transform,point,coords]
    exact (ecmult_correct k g r).on_curve

theorem linearVerify1_sound {k g : Nat} {p q : Ge} (hp : Reduced p) (hq : Reduced q)
    (h : linearVerify1 k p g q) :
    ∃ (a : geIsOnCurve p) (b : geIsOnCurve q), k • point p a + g • generator = point q b := by
  simp only [linearVerify1,Bool.and_eq_true,gejGeEquiv,gejEquiv,gejIsInfinity,beq_iff_eq] at h
  obtain ⟨⟨a,b⟩,he⟩ := h
  have r := (ecmult_correct k g (Rep.affine hp a)).neg.mixed (Rep.affine hq b)
  refine ⟨a,b,?_⟩
  exact (neg_add_eq_zero.mp (r.z_iff.mp he))

theorem decompress_reduced {p : Simplicity.Point} {q : Ge} (h : decompress p = some q) :
    Reduced q := liftX_reduced (reduced_norm p.2) h

theorem pointVerify1_sound {k g : Nat} {p q : Simplicity.Point} (h : pointVerify1 k p g q) :
    ∃ (u v : Ge) (_ : decompress p = some u) (_ : decompress q = some v)
      (a : geIsOnCurve u) (b : geIsOnCurve v), k • point u a + g • generator = point v b := by
  simp only [pointVerify1,Option.any_eq_true] at h
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨u,v,hu,hv,linearVerify1_sound (decompress_reduced hu) (decompress_reduced hv) e⟩

/-- Acceptance implies the BIP-340 equation in the actual secp256k1 group.
The public key and nonce are the even lifts of their canonical x-coordinates. -/
def SchnorrEquation (pk msg r s : Nat) : Prop :=
  pk < secpP ∧ r < secpP ∧ s < secpN ∧
  ∃ (py ry : Nat) (P R : EC),
    py < secpP ∧ py % 2 = 0 ∧ coords P = some ((pk : F),(py : F)) ∧
    ry < secpP ∧ ry % 2 = 0 ∧ coords R = some ((r : F),(ry : F)) ∧
    s • generator + (secpN - challenge r pk msg % secpN) • P = R

theorem bip0340Verify_sound {pk msg r s : Nat} (h : bip0340Verify pk msg r s) :
    SchnorrEquation pk msg r s := by
  simp only [bip0340Verify,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hpk,hr⟩,hs⟩,⟨x,y⟩,hp,⟨u,v⟩,hq,hx,hy⟩ := h
  have hd : decompress (false,pk) = some (x,y) := by rw [decompress,hpk]; exact hp
  obtain ⟨ex,hp',ey⟩ := decompress_on_curve hd
  have red := decompress_reduced hd
  let P := point (x,y) hp'
  let R := scNeg (challenge r pk msg) • P + s • generator
  have rep := ecmult_correct (scNeg (challenge r pk msg)) s (Rep.affine red hp')
  have norm := rep.normalized
  rw [hq,Option.map_some] at norm
  have redq : Reduced (u,v) := by
    unfold gejNormalize at hq
    split at hq
    · contradiction
    · rw [← Option.some.inj hq]
      exact rep.red.scaleXY _
  have hv : v < secpP := redq.2
  change u = r at hx
  have ev : v % 2 = 0 := by
    change feIsOdd v = false at hy
    simp only [feIsOdd,feNorm,Nat.mod_eq_of_lt hv,beq_eq_false_iff_ne] at hy
    omega
  refine ⟨hpk ▸ reduced_norm pk,hr ▸ reduced_norm r,hs ▸ sc_bound s,
    y,v,P,R,red.2,ey,?_,hv,ev,?_,?_⟩
  · have e : x = pk := ex.trans hpk
    exact congrArg (fun t : Nat => some ((t : F),(y : F))) e
  · rw [← hx]; exact norm.symm
  · unfold R scNeg
    rw [action_norm,add_comm]
    rfl

theorem checkSigVerify_sound {pk r s : Nat} {msg : List (BitVec 8)}
    (h : checkSigVerify pk msg r s) : SchnorrEquation pk (signatureHash msg) r s :=
  bip0340Verify_sound h

end SimplicityCore.Verification.Jets.Secp
