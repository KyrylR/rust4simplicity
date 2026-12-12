/- Arithmetic correctness of the GLV split and the two signed window sizes. -/
import SimplicityCore.Verification.Secp256k1CurveMath

open Simplicity Simplicity.Secp
namespace SimplicityCore.Verification.Jets.Secp
local instance : Fact secpP.Prime := ⟨secpP_prime⟩
local instance : Fact secpN.Prime := ⟨secpN_prime⟩

abbrev Scalar := ZMod secpN

def Short (k : Nat) := k < secpN ∧ (k < 2^128 ∨ secpN - k < 2^128)

set_option exponentiation.threshold 512

private theorem rounded_error {k g : Nat} (hk : k < secpN) (hg : g < 2^256) :
    -(2^383 : ℤ) ≤ (roundedProduct k g : ℤ) * 2^384 - k * (g : ℤ) ∧
    (roundedProduct k g : ℤ) * 2^384 - k * (g : ℤ) ≤ 2^383 := by
  have hx : k*g < 2^512 := by
    rw [show 512 = 256+256 from rfl,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (lt_trans hk (show secpN < 2^256 by decide)) hg
  rw [← Nat.cast_mul]
  unfold roundedProduct scAdd scNorm secpN
  generalize k*g = x at *
  have he : x / 2^383 % 2 = x / 2^383 - 2 * (x / 2^384) := by
    rw [Nat.mod_eq_sub_div_mul,Nat.div_div_eq_div_mul,mul_comm]
    rfl
  rw [he]
  norm_num at hx ⊢
  omega

private theorem short_of_cast {k : Nat} (hk : k < secpN) (x : ℤ)
    (he : (k : Scalar) = x) (lo : -(2^128 : ℤ) < x) (hi : x < 2^128) : Short k := by
  have h : (k : ℤ) ≡ x [ZMOD (secpN : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using he)
  rw [Int.ModEq,Int.emod_eq_of_lt (by omega) (by omega)] at h
  refine ⟨hk,?_⟩
  unfold secpN at *
  by_cases hn : 0 ≤ x
  · rw [Int.emod_eq_of_lt hn (by omega)] at h
    omega
  · rw [← Int.add_mul_emod_self_left x _ 1, mul_one,Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega

private abbrev a₁ := 0x3086d221a7d46bcde86c90e49284eb15
private abbrev a₂ := 0x114ca50f7a8e2f3f657c1108d9d44cfd8
private abbrev b₁ := 0xe4437ed6010e88286f547fa90abfe4c3
private abbrev g₁ := 0x3086d221a7d46bcde86c90e49284eb153daa8a1471e8ca7fe893209a45dbb031
private abbrev g₂ := 0xe4437ed6010e88286f547fa90abfe4c4221208ac9df506c61571b4ae8ac47f71

private theorem close_lattice {k : Nat} (hk : k < secpN) :
    let c := (roundedProduct k g₁ : ℤ)
    let d := (roundedProduct k g₂ : ℤ);
    -(2^128 : ℤ) < k - c*a₁ - d*a₂ ∧ k - c*a₁ - d*a₂ < 2^128 ∧
    -(2^128 : ℤ) < c*b₁ - d*a₁ ∧ c*b₁ - d*a₁ < 2^128 := by
  have h₁ := rounded_error hk (show g₁ < 2^256 by decide)
  have h₂ := rounded_error hk (show g₂ < 2^256 by decide)
  generalize roundedProduct k g₁ = c at *
  generalize roundedProduct k g₂ = d at *
  norm_num [g₁,g₂,a₁,a₂,b₁,secpN] at *
  omega

theorem sc_cast (x : Nat) : (scNorm x : Scalar) = x := ZMod.natCast_mod _ _

theorem sc_bound (x : Nat) : scNorm x < secpN := Nat.mod_lt _ secpN_prime.pos

theorem split_correct {k : Nat} (hk : k < secpN) :
    let p := splitLambda k
    Short p.1 ∧ Short p.2 ∧ (p.1 : Scalar) + p.2 * (secpLambda : Scalar) = k := by
  let c := roundedProduct k g₁
  let d := roundedProduct k g₂
  let w := scAdd (scMul c b₁) (scMul d (secpN - a₁))
  let v := scNorm (k + secpN - scMulLambda w)
  change Short v ∧ Short w ∧ (v : Scalar) + w * (secpLambda : Scalar) = k
  have hv : (v : Scalar) = (k : Scalar) - w * (secpLambda : Scalar) := by
    have h : scMulLambda w ≤ k + secpN := (sc_bound _).le.trans (Nat.le_add_left _ _)
    unfold v
    rw [sc_cast,
      Nat.cast_sub h,Nat.cast_add,ZMod.natCast_self,add_zero]
    unfold scMulLambda scMul
    rw [sc_cast,Nat.cast_mul]
  have hw : (w : Scalar) = (c : Scalar)*b₁ - (d : Scalar)*a₁ := by
    unfold w scAdd scMul
    rw [sc_cast,Nat.cast_add,sc_cast,sc_cast,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (show a₁ ≤ secpN by decide),ZMod.natCast_self]
    ring
  obtain ⟨al,au,bl,bu⟩ := close_lattice hk
  refine ⟨short_of_cast (sc_bound _) _ ?_ al au,short_of_cast (sc_bound _) _ ?_ bl bu,
    by rw [hv,sub_add_cancel]⟩
  · rw [hv,hw,sub_mul,mul_assoc,mul_assoc,
      show (b₁ : Scalar)*secpLambda = a₁ by decide +kernel,
      show (a₁ : Scalar)*secpLambda = -a₂ by decide +kernel]
    push_cast
    dsimp [c,d]
    ring
  · rw [hw]
    push_cast
    rfl

def digitVal (d : Digit) : ℤ := if d.2 then -(d.1 : ℤ) else d.1

def digitsVal (out : List Digit) (n : Nat) : ℤ :=
  ∑ i ∈ Finset.range n, (2:ℤ)^i * digitVal (out.getD i (0,false))

def Fits (gen : Bool) (d : Digit) :=
  d.1 < (if gen then 16384 else 16) ∧ (d.1 = 0 ∨ d.1 % 2 = 1)

def ValidDigits (gen : Bool) (out : List Digit) :=
  ∀ j < 129, Fits gen (out.getD j (0,false))

private def Blank (out : List Digit) (i : Nat) :=
  out.length = 129 ∧ ∀ j, i ≤ j → (out.getD j (0,false)).1 = 0

theorem read_set {α : Type} (l : List α) (a b : α) {i : Nat} (hi : i < l.length) (j : Nat) :
    (l.set i a).getD j b = if i = j then a else l.getD j b := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_set,if_pos hi]
  split <;> rfl

private theorem digits_set {out : List Digit} {i : Nat} (hi : i < 129)
    (h : Blank out i) (d : Digit) :
    digitsVal (out.set i d) 129 = digitsVal out 129 + 2^i * digitVal d := by
  have hl : i < out.length := h.1 ▸ hi
  rw [add_comm,← sub_eq_iff_eq_add,digitsVal,digitsVal,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [read_set _ _ _ hl,if_pos rfl]
    have he : digitVal (out.getD i (0,false)) = 0 := by rw [digitVal,h.2 i le_rfl]; simp
    rw [he,mul_zero,sub_zero]
  · intro j _ hj
    rw [read_set _ _ _ hl,if_neg hj.symm,sub_self]

private def sign (neg : Bool) : ℤ := if neg then -1 else 1

private theorem window (gen neg : Bool) (bits carry : Nat) (hc : carry ≤ 1)
    (hne : bits % 2 ≠ carry) :
    let radix := 2 ^ width gen
    let word := bits % radix + carry
    let high := decide (word ≥ radix / 2)
    let d : Digit := (if high then radix - word else word, neg != high)
    Fits gen d ∧ digitVal d = sign neg * ((bits : ℤ) + carry -
      radix * ((bits / radix : Nat) + (high.toNat : ℤ))) ∧
      (bits < radix / 2 → high.toNat = 0) := by
  have hd : decide (bits % 2 ^ width gen + carry ≥ 2 ^ width gen / 2) = true ∨
      decide (bits % 2 ^ width gen + carry ≥ 2 ^ width gen / 2) = false := by
    cases decide (bits % 2 ^ width gen + carry ≥ 2 ^ width gen / 2) <;> simp
  rcases hd with hd|hd <;> simp only [hd] <;> cases gen <;> cases neg <;>
    norm_num [width,Fits,digitVal,sign] at hd ⊢ <;> omega

private theorem recode_correct (gen neg : Bool) {s : Nat} (hs : s < 2^128)
    (out : List Digit) (carry i : Nat) (hc : carry ≤ 1) (last : 129 ≤ i → carry = 0)
    (ho : Blank out i) (hv : ValidDigits gen out) :
    let ds := recode gen neg s out carry i
    ValidDigits gen ds ∧ digitsVal ds 129 = digitsVal out 129 +
      sign neg * 2^i * ((s / 2^i : Nat) + (carry : ℤ)) := by
  rw [recode]
  split
  · rename_i hi
    dsimp only
    split
    · rename_i h
      have he : 129 ≤ i+1 → carry = 0 := by
        intro hi'
        rw [show i = 128 by omega,Nat.div_eq_of_lt hs] at h
        exact h.symm
      obtain ⟨v,e⟩ := recode_correct gen neg hs out carry (i+1) hc he
        ⟨ho.1,fun j hj => ho.2 j (by omega)⟩ hv
      refine ⟨v,e.trans ?_⟩
      rw [pow_succ,pow_succ,← Nat.div_div_eq_div_mul]
      have heq : ((s / 2^i : Nat) : ℤ) + carry =
          2 * (((s / 2^i / 2 : Nat) : ℤ) + carry) := by omega
      rw [heq]; ring
    · rename_i h
      let bits := s / 2^i
      let radix := 2 ^ width gen
      let word := bits % radix + carry
      let high := decide (word ≥ radix / 2)
      let d : Digit := (if high then radix - word else word, neg != high)
      obtain ⟨fit,eq,small⟩ := window gen neg bits carry hc h
      have hw : 0 < width gen := by cases gen <;> decide
      have hl : i < out.length := ho.1 ▸ hi
      have he : 129 ≤ i + width gen → high.toNat = 0 := by
        intro hi'
        apply small
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        apply hs.trans_le
        rw [show 2 ^ width gen / 2 = 2 ^ (width gen - 1) by cases gen <;> decide,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hb : Blank (out.set i d) (i + width gen) := by
        refine ⟨by rw [List.length_set,ho.1],fun j hj => ?_⟩
        rw [read_set _ _ _ hl,if_neg (by omega)]
        exact ho.2 _ (by omega)
      have ht : ValidDigits gen (out.set i d) := by
        intro j hj
        rw [read_set _ _ _ hl]
        split
        · exact fit
        · exact hv j hj
      obtain ⟨v,e⟩ := recode_correct gen neg hs _ high.toNat _ (by cases high <;> decide) he hb ht
      refine ⟨v,e.trans ?_⟩
      rw [digits_set hi ho,pow_add,pow_add,← Nat.div_div_eq_div_mul]
      change digitVal d = sign neg * ((bits : ℤ) + carry - radix *
        ((bits / radix : Nat) + (high.toNat : ℤ))) at eq
      rw [eq]
      dsimp only [radix,bits]
      push_cast
      ring
  · rename_i hi
    have h : s < 2^i := hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [last (by omega),Nat.div_eq_of_lt h,Nat.cast_zero,add_zero,mul_zero,and_true,
      hv]
termination_by 129 - i
decreasing_by all_goals omega

private theorem blank_get (i : Nat) :
    (List.replicate 129 ((0,false) : Digit)).getD i (0,false) = (0,false) := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> rfl

theorem wnaf_correct (gen : Bool) {k : Nat} (hk : Short k) :
    ValidDigits gen (wnaf k gen) ∧ (digitsVal (wnaf k gen) 129 : Scalar) = k := by
  let neg := decide (k ≥ 2^255)
  let s := if neg then scNeg k else k
  have h : s < 2^128 ∧ (sign neg * s : Scalar) = k := by
    dsimp only [s,neg,sign]
    simp only [decide_eq_true_eq]
    rcases hk with ⟨hn,hk⟩
    split
    · have hp : secpN - k < secpN := by omega
      simp only [scNeg,scNorm,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hp]
      refine ⟨by omega,?_⟩
      simp [Nat.cast_sub hn.le]
    · exact ⟨by unfold secpN at *; omega,by simp⟩
  have ho : Blank (List.replicate 129 (0,false)) 0 :=
    ⟨by simp,fun j _ => by rw [blank_get]⟩
  have hv : ValidDigits gen (List.replicate 129 (0,false)) := by
    intro j _
    rw [blank_get]
    unfold Fits; cases gen <;> decide
  obtain ⟨v,e⟩ := recode_correct gen neg h.1 _ 0 0 (by decide) (fun _ => rfl) ho hv
  refine ⟨v,?_⟩
  have ez : digitsVal (List.replicate 129 (0,false)) 129 = 0 := by
    unfold digitsVal
    exact Finset.sum_eq_zero (fun i _ => by rw [blank_get]; simp [digitVal])
  change digitsVal (wnaf k gen) 129 = _ at e
  rw [e,ez]
  simpa using h.2

set_option maxRecDepth 2048 in
theorem wnaf_zero (i : Nat) : (wnaf 0 false).getD i (0,false) = (0,false) := by
  rw [show wnaf 0 false = List.replicate 129 (0,false) by decide +kernel,blank_get]

end SimplicityCore.Verification.Jets.Secp
