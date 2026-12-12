/- Correctness of the Strauss odd-multiple table and its common denominator. -/
import SimplicityCore.Verification.Secp256k1Group
import SimplicityCore.Verification.Secp256k1Recode

open Simplicity Simplicity.Secp
namespace SimplicityCore.Verification.Jets.Secp
local instance : Fact secpP.Prime := ⟨secpP_prime⟩
local instance : Fact secpN.Prime := ⟨secpN_prime⟩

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

end SimplicityCore.Verification.Jets.Secp
