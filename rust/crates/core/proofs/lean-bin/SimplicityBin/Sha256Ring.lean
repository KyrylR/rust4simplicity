import SimplicityCore.Spec.SHA256

/-! # The 16-word schedule ring of `compress_into`

`simplicity_core::sha256::compress_into` keeps the message schedule in a ring
`w : [u32; 16]`: round `t` reads `Wₜ = w[t % 16]` and overwrites it with
`Wₜ₊₁₆ = σ₁(Wₜ₊₁₄) + Wₜ₊₉ + σ₀(Wₜ₊₁) + Wₜ`. Read from slot `t % 16` on, the ring is
the window `[Wₜ, …, Wₜ₊₁₅]` that `Spec`'s `SHA256.compressLoop` slides as a list,
so 64 ring rounds compute `SHA256.compress` (`compress_eq_ringLoop`). Nothing here
mentions the machine. -/

namespace SimplicityBin.SHA256

open Simplicity

/-- The word `Wₜ₊₁₆` that round `t` writes over `Wₜ` in the ring `R`. -/
def ringNext (t : Nat) (R : Nat → BitVec 32) : BitVec 32 :=
  SHA256.ssig1 (R ((t + 14) % 16)) + R ((t + 9) % 16) + SHA256.ssig0 (R ((t + 1) % 16)) +
    R (t % 16)

/-- The ring after round `t`: slot `t % 16` now holds `ringNext t R`. -/
def ringUpd (t : Nat) (R : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  if j = t % 16 then ringNext t R else R j

/-- The window `[Wₜ, …, Wₜ₊₁₅]` that the ring `R` holds at round `t`. -/
def ringWindow (t : Nat) (R : Nat → BitVec 32) : List (BitVec 32) :=
  [R (t % 16), R ((t + 1) % 16), R ((t + 2) % 16), R ((t + 3) % 16),
   R ((t + 4) % 16), R ((t + 5) % 16), R ((t + 6) % 16), R ((t + 7) % 16),
   R ((t + 8) % 16), R ((t + 9) % 16), R ((t + 10) % 16), R ((t + 11) % 16),
   R ((t + 12) % 16), R ((t + 13) % 16), R ((t + 14) % 16), R ((t + 15) % 16)]

/-- The working state and ring after the first `t` rounds from `S` and `R`. -/
def ringLoop : Nat → Hash256 → (Nat → BitVec 32) → Hash256 × (Nat → BitVec 32)
  | 0, S, R => (S, R)
  | t + 1, S, R =>
    let p := ringLoop t S R
    (SHA256.round p.1 (SHA256.k t) (p.2 (t % 16)), ringUpd t p.2)

theorem kList_drop (t : Nat) (h : t < 64) :
    SHA256.kList.drop t = SHA256.k t :: SHA256.kList.drop (t + 1) := by
  have h' : t < SHA256.kList.length := by rw [SHA256.kList_length]; exact h
  rw [List.drop_eq_getElem_cons h', SHA256.k, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h', Option.getD_some]

/-- One round of the ring is one step of `compressLoop`. -/
theorem compressLoop_ring_step (t : Nat) (ks : List (BitVec 32)) (S : Hash256)
    (R : Nat → BitVec 32) :
    SHA256.compressLoop (SHA256.k t :: ks) (ringWindow t R) S =
      SHA256.compressLoop ks (ringWindow (t + 1) (ringUpd t R))
        (SHA256.round S (SHA256.k t) (R (t % 16))) := by
  simp only [ringWindow, SHA256.compressLoop]
  congr 1
  simp only [ringUpd, ringNext, Nat.add_assoc, Nat.reduceAdd, Nat.add_mod_right,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    split <;> first | rfl | omega | exact absurd trivial ‹_›

/-- After `t ≤ 64` ring rounds, finishing with `compressLoop` gives the same result. -/
theorem compressLoop_ringLoop (S : Hash256) (R : Nat → BitVec 32) :
    ∀ t, t ≤ 64 →
      SHA256.compressLoop (SHA256.kList.drop t) (ringWindow t (ringLoop t S R).2)
          (ringLoop t S R).1 =
        SHA256.compressLoop SHA256.kList (ringWindow 0 R) S
  | 0, _ => rfl
  | t + 1, h => by
    rw [← compressLoop_ringLoop S R t (by omega), kList_drop t (by omega),
      compressLoop_ring_step]
    rfl

/-- 64 ring rounds and the final addition compute `Spec`'s `SHA256.compress`. -/
theorem compress_eq_ringLoop (H : Hash256) (R : Nat → BitVec 32) :
    SHA256.compress H (ringWindow 0 R) = SHA256.addState H (ringLoop 64 H R).1 := by
  have h := compressLoop_ringLoop H R 64 (Nat.le_refl 64)
  rw [show SHA256.kList.drop 64 = [] from rfl] at h
  rw [SHA256.compress, ← h]
  simp only [SHA256.compressLoop]

end SimplicityBin.SHA256
