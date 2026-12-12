/- Each scatter is a permutation. Stability puts equal suffixes in contiguous runs. -/
import SimplicityCore.Verification.Common

open Aeneas Aeneas.Std

namespace SimplicityCore.Verification.Radix

variable {n : Nat} (d : Fin n → Nat)

def freq (k r : Nat) := ∑ i, if i.val < r ∧ d i = k then 1 else 0
def base (k : Nat) := ∑ i, if d i < k then 1 else 0

theorem freq_next (k : Nat) (i : Fin n) :
    freq d k (i.val+1) = freq d k i.val + if d i = k then 1 else 0 := by
  have e : (∑ j, if j = i then (if d i = k then 1 else 0) else 0) =
      if d i = k then 1 else 0 := by simp
  unfold freq
  rw [← e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j; simp
  · rw [if_neg hj,add_zero]
    have h : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]

theorem freq_mono (k : Nat) {r s : Nat} (h : r ≤ s) : freq d k r ≤ freq d k s := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem base_next (k : Nat) : base d (k+1) = base d k + freq d k n := by
  unfold base freq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem base_le (k : Nat) : base d k ≤ n := by
  have h : base d k ≤ ∑ _ : Fin n, 1 := by
    apply Finset.sum_le_sum; intros; split <;> decide
  simpa using h

theorem full_perm (σ : Equiv.Perm (Fin n)) (k : Nat) :
    freq (d ∘ σ) k n = freq d k n := by
  simpa only [freq,Function.comp_def,Fin.isLt,true_and] using
    Equiv.sum_comp σ (fun i => if d i = k then 1 else 0)

theorem base_perm (σ : Equiv.Perm (Fin n)) (k : Nat) :
    base (d ∘ σ) k = base d k := Equiv.sum_comp σ (fun i => if d i < k then 1 else 0)

private theorem upper (i : Fin n) :
    base d (d i) + freq d (d i) i.val < base d (d i + 1) := by
  have h := freq_mono d (d i) (Nat.succ_le_of_lt i.isLt)
  rw [freq_next d _ i, if_pos rfl] at h
  rw [base_next]
  omega

def pos (i : Fin n) : Fin n :=
  ⟨_, (upper d i).trans_le (base_le d _)⟩

theorem stable {i j : Fin n} :
    pos d i < pos d j ↔ d i < d j ∨ (d i = d j ∧ i < j) := by
  have f : ∀ a b, d a < d b ∨ (d a = d b ∧ a < b) → pos d a < pos d b := by
    intro a b h
    change base d (d a) + freq d (d a) a.val < base d (d b) + freq d (d b) b.val
    rcases h with h | ⟨h,h'⟩
    · have h₁ : base d (d a+1) ≤ base d (d b) := by
        apply Finset.sum_le_sum; intros; split_ifs <;> omega
      exact (upper d a).trans_le (h₁.trans (Nat.le_add_right _ _))
    · have h₂ := freq_mono d (d a) (Nat.succ_le_of_lt (Fin.lt_def.mp h'))
      rw [freq_next d _ a, if_pos rfl] at h₂
      rw [← h]; omega
  refine ⟨fun h => ?_, f i j⟩
  by_contra hn
  have ne : i ≠ j := fun e => (ne_of_lt h) (congrArg (pos d) e)
  exact (not_lt_of_ge h.le) (f j i (by omega))

noncomputable def scatter : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (pos d) (Finite.injective_iff_bijective.mp (by
    intro i j h
    have h₁ := (stable d (i := i) (j := j)).not.mp (not_lt.mpr h.ge)
    have h₂ := (stable d (i := j) (j := i)).not.mp (not_lt.mpr h.le)
    omega))

abbrev Digest := Array Std.U8 32#usize
abbrev Digests := Slice Digest

def atIndex (xs : Digests) (i : Fin xs.length) : Digest := xs.val[i.val]
def digit (xs : Digests) (b : Fin 32) (i : Fin xs.length) : Nat :=
  ((atIndex xs i).val[b.val]'(by rw [Array.length_eq]; exact b.isLt)).val

def Grouped (xs : Digests) (σ : Equiv.Perm (Fin xs.length)) (k : Nat) :=
  ∀ i j l, i ≤ j → j ≤ l →
    (∀ b : Fin 32, k ≤ b.val → digit xs b (σ i) = digit xs b (σ l)) →
     ∀ b : Fin 32, k ≤ b.val → digit xs b (σ i) = digit xs b (σ j)

theorem group_step {xs : Digests} {σ : Equiv.Perm (Fin xs.length)} (b : Fin 32)
    (h : Grouped xs σ (b.val+1)) :
    Grouped xs ((scatter (digit xs b ∘ σ)).symm.trans σ) b.val := by
  let f := digit xs b ∘ σ
  let p := scatter f
  have step : ∀ i j, i ≤ j → f (p.symm i) ≤ f (p.symm j) ∧
      (f (p.symm i) = f (p.symm j) → p.symm i ≤ p.symm j) := by
    intro i j hij
    have q : ¬ pos f (p.symm j) < pos f (p.symm i) := by
      change ¬ p _ < p _
      simpa using not_lt.mpr hij
    rw [stable] at q
    omega
  intro i j l hij hjl eq c hc
  have e : f (p.symm i) = f (p.symm l) := eq b le_rfl
  obtain ⟨a,ab⟩ := step i j hij
  obtain ⟨z,bc⟩ := step j l hjl
  have m := le_antisymm a (z.trans e.ge)
  rcases eq_or_lt_of_le hc with r | r
  · cases Fin.ext r; exact m
  · exact h _ _ _ (ab m) (bc (m.symm.trans e)) (fun t ht => eq t (by omega)) c r

end SimplicityCore.Verification.Radix
