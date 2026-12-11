import Arm.Memory.SeparateAutomation
import SimplicityBin.MemLemmas

/-! # Byte-granular memory reasoning for straight-line copies

Rewrite rules that resolve a one-byte `Memory.read` through a nest of
`Memory.write_bytes` without any side goal beyond literal arithmetic: against a
store at the same base register (`F + i` against `F + j`) the read either hits
byte `i - j` of the stored value or falls through, decided on numerals; against a
store into a region separate from the read's own region it falls through. -/

namespace SimplicityBin

open BitVec

/-- A one-byte read after an `n`-byte store at `b`: byte `a - b` of the value if `a` is
among the stored bytes, else the old byte. -/
theorem read_write_bytes (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (a b : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read a (Memory.write_bytes n b v m) =
      if (a - b).toNat < n then extractLsb' (8 * (a - b).toNat) 8 v else Memory.read a m := by
  induction n generalizing b m with
  | zero => simp [Memory.write_bytes]
  | succ n ih =>
    rw [Memory.write_bytes_succ]
    simp only
    rw [ih _ (by omega)]
    by_cases hab : a = b
    · subst hab
      have h1 : (a - (a + 1#64)).toNat = 2 ^ 64 - 1 := by
        rw [show a - (a + 1#64) = -1#64 by bv_omega]; rfl
      have h2 : ¬ 2 ^ 64 - 1 < n := by omega
      simp only [h1, h2, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_zero, ↓reduceIte,
        Nat.zero_lt_succ]
      simp only [Memory.read, read_store, Memory.write_of_eq']
    · have h1 : (a - b).toNat = (a - (b + 1#64)).toNat + 1 := by
        have : a - b ≠ 0#64 := fun h => hab (by bv_omega)
        bv_omega
      rw [h1]
      by_cases hlt : (a - (b + 1#64)).toNat < n
      · have h2 : (a - (b + 1#64)).toNat + 1 < n + 1 := by omega
        simp only [hlt, h2, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          hi, decide_true, Bool.true_and]
        have : 8 * (a - (b + 1#64)).toNat + i < n * 8 := by omega
        simp only [this, decide_true, Bool.true_and]
        congr 1
        omega
      · have h2 : ¬ (a - (b + 1#64)).toNat + 1 < n + 1 := by omega
        simp only [hlt, h2, ↓reduceIte]
        simp only [Memory.read, read_store, Memory.write_of_neq hab]

/-- Same base, both offset. -/
theorem read_write_off_off (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (F i j : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read (F + i) (Memory.write_bytes n (F + j) v m) =
      if (i - j).toNat < n then extractLsb' (8 * (i - j).toNat) 8 v
      else Memory.read (F + i) m := by
  rw [read_write_bytes m n hn, show F + i - (F + j) = i - j by bv_omega]

/-- Same base; the store has no offset. -/
theorem read_write_off_base (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (F i : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read (F + i) (Memory.write_bytes n F v m) =
      if i.toNat < n then extractLsb' (8 * i.toNat) 8 v else Memory.read (F + i) m := by
  rw [read_write_bytes m n hn, show F + i - F = i by bv_omega]

/-- Same base; the read has no offset. -/
theorem read_write_base_off (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (F j : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read F (Memory.write_bytes n (F + j) v m) =
      if (0#64 - j).toNat < n then extractLsb' (8 * (0#64 - j).toNat) 8 v
      else Memory.read F m := by
  rw [read_write_bytes m n hn, show F - (F + j) = 0#64 - j by bv_omega]

/-- Same base, neither offset. -/
theorem read_write_base_base (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (F : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read F (Memory.write_bytes n F v m) =
      if 0 < n then extractLsb' 0 8 v else Memory.read F m := by
  rw [read_write_bytes m n hn, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_zero]

/-- A byte of a region separate from `[B, B + nb)` survives a store inside it. -/
theorem read_write_sep {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (n : Nat) (i j : BitVec 64) (hi : i.toNat < na) (hj : j.toNat + n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read (A + i) (Memory.write_bytes n (B + j) v m) = Memory.read (A + i) m := by
  have := h.omega_def
  have h2 : ¬ (A + i - (B + j)).toNat < n := by bv_omega
  rw [read_write_bytes m n (by omega)]
  simp only [h2, ↓reduceIte]

theorem read_write_sep_a {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (n : Nat) (j : BitVec 64) (hj : j.toNat + n ≤ nb) (hna : 0 < na)
    (v : BitVec (n * 8)) :
    Memory.read A (Memory.write_bytes n (B + j) v m) = Memory.read A m := by
  have := read_write_sep h m n 0#64 j hna hj v
  simpa only [BitVec.add_zero] using this

theorem read_write_sep_b {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (n : Nat) (i : BitVec 64) (hi : i.toNat < na) (hn : n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read (A + i) (Memory.write_bytes n B v m) = Memory.read (A + i) m := by
  have := read_write_sep h m n i 0#64 hi (by simp; omega) v
  simpa only [BitVec.add_zero] using this

theorem read_write_sep_ab {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (n : Nat) (hna : 0 < na) (hn : n ≤ nb) (v : BitVec (n * 8)) :
    Memory.read A (Memory.write_bytes n B v m) = Memory.read A m := by
  have := read_write_sep h m n 0#64 0#64 hna (by simp; omega) v
  simpa only [BitVec.add_zero] using this

/-! ## Multi-byte reads -/

/-- An `n`-byte read of a region separate from `[B, B + nb)` survives a store inside it. -/
theorem rdn_wr_sep {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (k n : Nat) (i j : BitVec 64) (hi : i.toNat + k ≤ na) (hj : j.toNat + n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k (A + i) (Memory.write_bytes n (B + j) v m) = Memory.read_bytes k (A + i) m :=
  Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by
    have := h.omega_def
    constructor <;> (try simp only [mem_legal']) <;> bv_omega) v

theorem rdn_wr_sep_a {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (k n : Nat) (j : BitVec 64) (hi : k ≤ na) (hj : j.toNat + n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k A (Memory.write_bytes n (B + j) v m) = Memory.read_bytes k A m := by
  have := rdn_wr_sep h m k n 0#64 j (by simp; omega) hj v
  simpa only [BitVec.add_zero] using this

theorem rdn_wr_sep_b {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (k n : Nat) (i : BitVec 64) (hi : i.toNat + k ≤ na) (hj : n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k (A + i) (Memory.write_bytes n B v m) = Memory.read_bytes k (A + i) m := by
  have := rdn_wr_sep h m k n i 0#64 hi (by simp; omega) v
  simpa only [BitVec.add_zero] using this

theorem rdn_wr_sep_ab {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (k n : Nat) (hi : k ≤ na) (hj : n ≤ nb) (v : BitVec (n * 8)) :
    Memory.read_bytes k A (Memory.write_bytes n B v m) = Memory.read_bytes k A m := by
  have := rdn_wr_sep h m k n 0#64 0#64 (by simp; omega) (by simp; omega) v
  simpa only [BitVec.add_zero] using this

/-- An `n`-byte read at `F + i` survives a store at `F + j` that it does not overlap,
inside a non-wrapping region `[F, F + nf)`. -/
theorem rdn_wr_disj {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory) (k n : Nat)
    (i j : BitVec 64) (hi : i.toNat + k ≤ nf) (hj : j.toNat + n ≤ nf)
    (hd : i.toNat + k ≤ j.toNat ∨ j.toNat + n ≤ i.toNat) (v : BitVec (n * 8)) :
    Memory.read_bytes k (F + i) (Memory.write_bytes n (F + j) v m) = Memory.read_bytes k (F + i) m :=
  Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by
    have := hF.omega_def
    constructor <;> (try simp only [mem_legal']) <;> bv_omega) v

theorem rdn_wr_disj_a {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory) (k n : Nat)
    (j : BitVec 64) (hi : k ≤ nf) (hj : j.toNat + n ≤ nf) (hd : k ≤ j.toNat)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k F (Memory.write_bytes n (F + j) v m) = Memory.read_bytes k F m := by
  have := rdn_wr_disj hF m k n 0#64 j (by simp; omega) hj (by simp; omega) v
  simpa only [BitVec.add_zero] using this

theorem rdn_wr_disj_b {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory) (k n : Nat)
    (i : BitVec 64) (hi : i.toNat + k ≤ nf) (hj : n ≤ nf) (hd : n ≤ i.toNat)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k (F + i) (Memory.write_bytes n F v m) = Memory.read_bytes k (F + i) m := by
  have := rdn_wr_disj hF m k n i 0#64 hi (by simp; omega) (by simp; omega) v
  simpa only [BitVec.add_zero] using this

/-- The low word of an `stp wLo, wHi` read back at the same base and offset. -/
theorem rd4_wr8_lo {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory)
    (j : BitVec 64) (hj : j.toNat + 8 ≤ nf) (hi lo : BitVec 32) :
    Memory.read_bytes 4 (F + j) (Memory.write_bytes 8 (F + j) (hi ++ lo) m) = lo :=
  read4_write8_lo m (F + j) (by have := hF.omega_def; simp only [mem_legal']; bv_omega) hi lo

theorem rd4_wr8_lo_a {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory)
    (hj : 8 ≤ nf) (hi lo : BitVec 32) :
    Memory.read_bytes 4 F (Memory.write_bytes 8 F (hi ++ lo) m) = lo :=
  read4_write8_lo m F (by have := hF.omega_def; simp only [mem_legal']; omega) hi lo

/-- The high word of an `stp wLo, wHi` at `F + j`, read back at `F + i`, `i = j + 4`. -/
theorem rd4_wr8_hi {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory)
    (i j : BitVec 64) (hij : i = j + 4#64) (hj : j.toNat + 8 ≤ nf) (hi lo : BitVec 32) :
    Memory.read_bytes 4 (F + i) (Memory.write_bytes 8 (F + j) (hi ++ lo) m) = hi := by
  rw [hij, ← BitVec.add_assoc]
  exact read4_write8_hi m (F + j) (by have := hF.omega_def; simp only [mem_legal']; bv_omega) hi lo

theorem rd4_wr8_hi_a {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory)
    (i : BitVec 64) (hij : i = 4#64) (hj : 8 ≤ nf) (hi lo : BitVec 32) :
    Memory.read_bytes 4 (F + i) (Memory.write_bytes 8 F (hi ++ lo) m) = hi := by
  rw [hij]
  exact read4_write8_hi m F (by have := hF.omega_def; simp only [mem_legal']; omega) hi lo

/-- The low word an `ldp wLo, wHi, [A + i]` loads. -/
theorem ldp_lo {A : BitVec 64} {na : Nat} (hA : mem_legal' A na) (m : Memory) (i : BitVec 64)
    (hi : i.toNat + 8 ≤ na) :
    extractLsb' 0 32 (Memory.read_bytes 8 (A + i) m) = Memory.read_bytes 4 (A + i) m :=
  read8_lo m (A + i) (by have := hA.omega_def; simp only [mem_legal']; bv_omega)

theorem ldp_lo_a {A : BitVec 64} {na : Nat} (hA : mem_legal' A na) (m : Memory) (hi : 8 ≤ na) :
    extractLsb' 0 32 (Memory.read_bytes 8 A m) = Memory.read_bytes 4 A m :=
  read8_lo m A (by have := hA.omega_def; simp only [mem_legal']; omega)

/-- The high word an `ldp wLo, wHi, [A + i]` loads. -/
theorem ldp_hi {A : BitVec 64} {na : Nat} (hA : mem_legal' A na) (m : Memory) (i : BitVec 64)
    (hi : i.toNat + 8 ≤ na) :
    extractLsb' 32 32 (Memory.read_bytes 8 (A + i) m) = Memory.read_bytes 4 (A + (i + 4#64)) m := by
  rw [← BitVec.add_assoc]
  exact read8_hi m (A + i) (by have := hA.omega_def; simp only [mem_legal']; bv_omega)

theorem ldp_hi_a {A : BitVec 64} {na : Nat} (hA : mem_legal' A na) (m : Memory) (hi : 8 ≤ na) :
    extractLsb' 32 32 (Memory.read_bytes 8 A m) = Memory.read_bytes 4 (A + 4#64) m :=
  read8_hi m A (by have := hA.omega_def; simp only [mem_legal']; omega)


/-! ## Read-back of a store, without `bv_decide`

LNSym's `Memory.read_bytes_write_bytes_same` and its `ArmState` form
`read_mem_bytes_of_write_mem_bytes_same` (both `state_simp_rules`) rest on
`mem_separate_contiguous_regions`, which LNSym proves with `bv_decide`. These restate
them, with the same side condition, over `read_write_bytes` instead. -/

/-- `Memory.read_bytes_write_bytes_same`, kernel-checked. -/
theorem read_bytes_write_bytes_self {n : Nat} {addr : BitVec 64} {v : BitVec (n * 8)}
    {mem : Memory} (hn1 : n ≤ 2 ^ 64) :
    Memory.read_bytes n addr (Memory.write_bytes n addr v mem) = v := by
  induction n generalizing addr mem with
  | zero => apply BitVec.eq_of_getLsbD_eq; intro i hi; omega
  | succ n ih =>
    simp only [Memory.read_bytes, Memory.write_bytes]
    rw [ih (by omega), read_write_bytes _ n (by omega)]
    have h1 : (addr - (addr + 1#64)).toNat = 2 ^ 64 - 1 := by
      rw [show addr - (addr + 1#64) = -1#64 by bv_omega]; rfl
    have h2 : ¬ 2 ^ 64 - 1 < n := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [Memory.read_write_same]
    apply BitVec.eq_of_getLsbD_eq
    intro i hbound
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hi : i < 8
    · simp [hi]
    · have h₁ : i - 8 < n * 8 := by omega
      have h₂ : 8 + (i - 8) = i := by omega
      simp [hi, h₁, h₂]

/-- `read_mem_bytes_of_write_mem_bytes_same`, kernel-checked. -/
theorem read_mem_bytes_write_mem_bytes_self {n : Nat} {addr : BitVec 64} {v : BitVec (n * 8)}
    {s : ArmState} (hn1 : n ≤ 2 ^ 64) :
    read_mem_bytes n addr (write_mem_bytes n addr v s) = v := by
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.write_mem_bytes_eq_mem_write_bytes,
    read_bytes_write_bytes_self hn1]

end SimplicityBin
