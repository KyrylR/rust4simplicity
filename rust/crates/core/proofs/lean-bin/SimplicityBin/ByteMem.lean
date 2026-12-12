import SimplicityBin.Abi
import SimplicityBin.Program.Sha256
import SimplicityCore.Spec.Digest

/-! # Memory read/write, separation, and `ldp`/`stp` lemmas

Little-endian 4- and 8-byte read/write facts, byte-granular read-over-write rules,
kernel-checked read-back of stores, and 32-byte `stp` read-back/frame lemmas. -/

namespace SimplicityBin

open BitVec

/-! ## Little-endian 4- and 8-byte helpers -/

abbrev extractLsb'_append_lo32 (hi lo : BitVec 32) := extractLsb'_append_lo hi lo
abbrev extractLsb'_append_hi32 (hi lo : BitVec 32) := extractLsb'_append_hi hi lo

private theorem getLsbD_mem_congr (m : Memory) {x y : BitVec 64} {i j : Nat} (hxy : x = y)
    (hij : i = j) : (m x).getLsbD i = (m y).getLsbD j := by
  subst hxy hij; rfl

theorem read_bytes_4 (m : Memory) (a : BitVec 64) :
    Memory.read_bytes 4 a m =
      Memory.read (a + 3#64) m ++ Memory.read (a + 2#64) m ++ Memory.read (a + 1#64) m ++
        Memory.read a m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, Memory.getLsbD_read_bytes (show 4 ≤ 2 ^ 64 by decide),
    Memory.getLsbD_read, Nat.reduceMul]
  repeat' split
  all_goals try simp (disch := omega) only [decide_eq_true, Bool.true_and]
  all_goals exact getLsbD_mem_congr m (by bv_omega) (by omega)

theorem read_bytes_32 (m : Memory) (a : BitVec 64) (h : mem_legal' a 32) :
    Memory.read_bytes 32 a m =
      Memory.read_bytes 4 (a + 28#64) m ++ Memory.read_bytes 4 (a + 24#64) m ++
        Memory.read_bytes 4 (a + 20#64) m ++ Memory.read_bytes 4 (a + 16#64) m ++
        Memory.read_bytes 4 (a + 12#64) m ++ Memory.read_bytes 4 (a + 8#64) m ++
        Memory.read_bytes 4 (a + 4#64) m ++ Memory.read_bytes 4 a m := by
  have ha := h.omega_def
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, Memory.getLsbD_read_bytes (show 32 ≤ 2 ^ 64 by decide),
    Memory.getLsbD_read_bytes (show 4 ≤ 2 ^ 64 by decide), Nat.reduceMul]
  repeat' split
  all_goals try simp (disch := omega) only [decide_eq_true, Bool.true_and]
  all_goals exact getLsbD_mem_congr m (by bv_omega) (by omega)

private theorem toNat_add4_sub (a : BitVec 64) (h : mem_legal' a 8) :
    (a + 4#64).toNat - a.toNat = 4 := by
  have := mem_legal'_def h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem read4_write8_lo (mem : Memory) (a : BitVec 64) (h : mem_legal' a 8) (hi lo : BitVec 32) :
    Memory.read_bytes 4 a (Memory.write_bytes 8 a (hi ++ lo) mem) = lo := by
  simp_mem
  simp only [Nat.sub_self, BitVec.extractLsBytes]
  exact extractLsb'_append_lo hi lo

theorem read4_write8_hi (mem : Memory) (a : BitVec 64) (h : mem_legal' a 8) (hi lo : BitVec 32) :
    Memory.read_bytes 4 (a + 4#64) (Memory.write_bytes 8 a (hi ++ lo) mem) = hi := by
  simp_mem
  simp only [toNat_add4_sub a h, BitVec.extractLsBytes]
  exact extractLsb'_append_hi hi lo

theorem read8_lo (mem : Memory) (a : BitVec 64) (h : mem_legal' a 8) :
    extractLsb' 0 32 (Memory.read_bytes 8 a mem) = Memory.read_bytes 4 a mem := by
  generalize hv : Memory.read_bytes 8 a mem = v
  simp_mem
  simp only [Nat.sub_self, BitVec.extractLsBytes]

theorem read8_hi (mem : Memory) (a : BitVec 64) (h : mem_legal' a 8) :
    extractLsb' 32 32 (Memory.read_bytes 8 a mem) = Memory.read_bytes 4 (a + 4#64) mem := by
  generalize hv : Memory.read_bytes 8 a mem = v
  simp_mem
  simp only [toNat_add4_sub a h, BitVec.extractLsBytes]

/-! ## Byte-granular read-over-write rules -/

/-- A one-byte read after an `n`-byte store at `b`. -/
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
      simp only [h1, show ¬ 2 ^ 64 - 1 < n by omega, BitVec.sub_self, BitVec.toNat_zero,
        Nat.mul_zero, ↓reduceIte, Nat.zero_lt_succ, Memory.read, read_store, Memory.write_of_eq']
    · have h1 : (a - b).toNat = (a - (b + 1#64)).toNat + 1 := by
        have : a - b ≠ 0#64 := fun h => hab (by bv_omega); bv_omega
      rw [h1]
      by_cases hlt : (a - (b + 1#64)).toNat < n
      · simp only [hlt, show (a - (b + 1#64)).toNat + 1 < n + 1 by omega, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          hi, show 8 * (a - (b + 1#64)).toNat + i < n * 8 by omega, decide_true, Bool.true_and]
        congr 1; omega
      · simp only [hlt, show ¬ (a - (b + 1#64)).toNat + 1 < n + 1 by omega, ↓reduceIte,
          Memory.read, read_store, Memory.write_of_neq hab]

theorem read_write_off_off (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (F i j : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read (F + i) (Memory.write_bytes n (F + j) v m) =
      if (i - j).toNat < n then extractLsb' (8 * (i - j).toNat) 8 v else Memory.read (F + i) m := by
  rw [read_write_bytes m n hn, show F + i - (F + j) = i - j by bv_omega]

theorem read_write_off_base (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (F i : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read (F + i) (Memory.write_bytes n F v m) =
      if i.toNat < n then extractLsb' (8 * i.toNat) 8 v else Memory.read (F + i) m := by
  rw [read_write_bytes m n hn, show F + i - F = i by bv_omega]

theorem read_write_base_off (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (F j : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read F (Memory.write_bytes n (F + j) v m) =
      if (0#64 - j).toNat < n then extractLsb' (8 * (0#64 - j).toNat) 8 v else Memory.read F m := by
  rw [read_write_bytes m n hn, show F - (F + j) = 0#64 - j by bv_omega]

theorem read_write_base_base (m : Memory) (n : Nat) (hn : n < 2 ^ 64) (F : BitVec 64)
    (v : BitVec (n * 8)) :
    Memory.read F (Memory.write_bytes n F v m) =
      if 0 < n then extractLsb' 0 8 v else Memory.read F m := by
  rw [read_write_bytes m n hn, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_zero]

theorem read_write_sep {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (n : Nat) (i j : BitVec 64) (hi : i.toNat < na) (hj : j.toNat + n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read (A + i) (Memory.write_bytes n (B + j) v m) = Memory.read (A + i) m := by
  have := h.omega_def
  rw [read_write_bytes m n (by omega), ite_eq_right (by bv_omega)]

theorem read_write_sep_a {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (n : Nat) (j : BitVec 64) (hj : j.toNat + n ≤ nb) (hna : 0 < na)
    (v : BitVec (n * 8)) :
    Memory.read A (Memory.write_bytes n (B + j) v m) = Memory.read A m := by
  simpa only [BitVec.add_zero] using read_write_sep h m n 0#64 j hna hj v

private theorem legal_sub {A : BitVec 64} {na : Nat} (hA : mem_legal' A na)
    (i : BitVec 64) {k : Nat} (hi : i.toNat + k ≤ na) : mem_legal' (A + i) k :=
  mem_legal'.of_omega (by have := hA.omega_def; bv_omega)

private theorem legal_prefix {A : BitVec 64} {na k : Nat} (hA : mem_legal' A na) (hk : k ≤ na) :
    mem_legal' A k :=
  mem_legal'.of_omega (by have := hA.omega_def; omega)

private theorem zero_off_le {k n : Nat} (h : k ≤ n) : (0#64).toNat + k ≤ n := by
  simpa only [BitVec.toNat_zero, Nat.zero_add] using h

theorem read_write_sep_b {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (n : Nat) (i : BitVec 64) (hi : i.toNat < na) (hn : n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read (A + i) (Memory.write_bytes n B v m) = Memory.read (A + i) m := by
  simpa only [BitVec.add_zero] using read_write_sep h m n i 0#64 hi (zero_off_le hn) v

theorem read_write_sep_ab {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (n : Nat) (hna : 0 < na) (hn : n ≤ nb) (v : BitVec (n * 8)) :
    Memory.read A (Memory.write_bytes n B v m) = Memory.read A m := by
  simpa only [BitVec.add_zero] using read_write_sep h m n 0#64 0#64 hna (zero_off_le hn) v

/-! ## Multi-byte reads -/

theorem rd_wr_sep {a b : BitVec 64} {n m : Nat} (h : mem_separate' a n b m)
    (v : BitVec (m * 8)) (s : ArmState) :
    read_mem_bytes n a (write_mem_bytes m b v s) = read_mem_bytes n a s := by
  simp only [memory_rules]
  exact Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' h v

theorem rdn_wr_sep {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (k n : Nat) (i j : BitVec 64) (hi : i.toNat + k ≤ na) (hj : j.toNat + n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k (A + i) (Memory.write_bytes n (B + j) v m) = Memory.read_bytes k (A + i) m :=
  Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate'
    (mem_separate'.of_omega (by have := h.omega_def; bv_omega)) v

theorem rdn_wr_sep_a {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (k n : Nat) (j : BitVec 64) (hi : k ≤ na) (hj : j.toNat + n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k A (Memory.write_bytes n (B + j) v m) = Memory.read_bytes k A m := by
  simpa only [BitVec.add_zero] using rdn_wr_sep h m k n 0#64 j (zero_off_le hi) hj v

theorem rdn_wr_sep_b {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (k n : Nat) (i : BitVec 64) (hi : i.toNat + k ≤ na) (hj : n ≤ nb)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k (A + i) (Memory.write_bytes n B v m) = Memory.read_bytes k (A + i) m := by
  simpa only [BitVec.add_zero] using rdn_wr_sep h m k n i 0#64 hi (zero_off_le hj) v

theorem rdn_wr_sep_ab {A B : BitVec 64} {na nb : Nat} (h : mem_separate' A na B nb)
    (m : Memory) (k n : Nat) (hi : k ≤ na) (hj : n ≤ nb) (v : BitVec (n * 8)) :
    Memory.read_bytes k A (Memory.write_bytes n B v m) = Memory.read_bytes k A m := by
  simpa only [BitVec.add_zero] using
    rdn_wr_sep h m k n 0#64 0#64 (zero_off_le hi) (zero_off_le hj) v

theorem rdn_wr_disj {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory) (k n : Nat)
    (i j : BitVec 64) (hi : i.toNat + k ≤ nf) (hj : j.toNat + n ≤ nf)
    (hd : i.toNat + k ≤ j.toNat ∨ j.toNat + n ≤ i.toNat) (v : BitVec (n * 8)) :
    Memory.read_bytes k (F + i) (Memory.write_bytes n (F + j) v m) = Memory.read_bytes k (F + i) m :=
  Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate'
    (mem_separate'.of_omega (by have := hF.omega_def; bv_omega)) v

theorem rdn_wr_disj_a {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory) (k n : Nat)
    (j : BitVec 64) (hi : k ≤ nf) (hj : j.toNat + n ≤ nf) (hd : k ≤ j.toNat)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k F (Memory.write_bytes n (F + j) v m) = Memory.read_bytes k F m := by
  simpa only [BitVec.add_zero] using
    rdn_wr_disj hF m k n 0#64 j (zero_off_le hi) hj (Or.inl (zero_off_le hd)) v

theorem rdn_wr_disj_b {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory) (k n : Nat)
    (i : BitVec 64) (hi : i.toNat + k ≤ nf) (hj : n ≤ nf) (hd : n ≤ i.toNat)
    (v : BitVec (n * 8)) :
    Memory.read_bytes k (F + i) (Memory.write_bytes n F v m) = Memory.read_bytes k (F + i) m := by
  simpa only [BitVec.add_zero] using
    rdn_wr_disj hF m k n i 0#64 hi (zero_off_le hj) (Or.inr (zero_off_le hd)) v

theorem rd4_wr8_lo {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory)
    (j : BitVec 64) (hj : j.toNat + 8 ≤ nf) (hi lo : BitVec 32) :
    Memory.read_bytes 4 (F + j) (Memory.write_bytes 8 (F + j) (hi ++ lo) m) = lo :=
  read4_write8_lo m (F + j) (legal_sub hF j hj) hi lo

theorem rd4_wr8_lo_a {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory)
    (hj : 8 ≤ nf) (hi lo : BitVec 32) :
    Memory.read_bytes 4 F (Memory.write_bytes 8 F (hi ++ lo) m) = lo :=
  read4_write8_lo m F (legal_prefix hF hj) hi lo

theorem rd4_wr8_hi {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory)
    (i j : BitVec 64) (hij : i = j + 4#64) (hj : j.toNat + 8 ≤ nf) (hi lo : BitVec 32) :
    Memory.read_bytes 4 (F + i) (Memory.write_bytes 8 (F + j) (hi ++ lo) m) = hi := by
  rw [hij, ← BitVec.add_assoc]
  exact read4_write8_hi m (F + j) (legal_sub hF j hj) hi lo

theorem rd4_wr8_hi_a {F : BitVec 64} {nf : Nat} (hF : mem_legal' F nf) (m : Memory)
    (i : BitVec 64) (hij : i = 4#64) (hj : 8 ≤ nf) (hi lo : BitVec 32) :
    Memory.read_bytes 4 (F + i) (Memory.write_bytes 8 F (hi ++ lo) m) = hi := by
  rw [hij]
  exact read4_write8_hi m F (legal_prefix hF hj) hi lo

theorem ldp_lo {A : BitVec 64} {na : Nat} (hA : mem_legal' A na) (m : Memory) (i : BitVec 64)
    (hi : i.toNat + 8 ≤ na) :
    extractLsb' 0 32 (Memory.read_bytes 8 (A + i) m) = Memory.read_bytes 4 (A + i) m :=
  read8_lo m (A + i) (legal_sub hA i hi)

theorem ldp_lo_a {A : BitVec 64} {na : Nat} (hA : mem_legal' A na) (m : Memory) (hi : 8 ≤ na) :
    extractLsb' 0 32 (Memory.read_bytes 8 A m) = Memory.read_bytes 4 A m :=
  read8_lo m A (legal_prefix hA hi)

theorem ldp_hi {A : BitVec 64} {na : Nat} (hA : mem_legal' A na) (m : Memory) (i : BitVec 64)
    (hi : i.toNat + 8 ≤ na) :
    extractLsb' 32 32 (Memory.read_bytes 8 (A + i) m) = Memory.read_bytes 4 (A + (i + 4#64)) m := by
  rw [← BitVec.add_assoc]
  exact read8_hi m (A + i) (legal_sub hA i hi)

theorem ldp_hi_a {A : BitVec 64} {na : Nat} (hA : mem_legal' A na) (m : Memory) (hi : 8 ≤ na) :
    extractLsb' 32 32 (Memory.read_bytes 8 A m) = Memory.read_bytes 4 (A + 4#64) m :=
  read8_hi m A (legal_prefix hA hi)

/-! ## Kernel-checked read-back of a store -/

/-- `Memory.read_bytes_write_bytes_same`, kernel-checked. -/
theorem read_bytes_write_bytes_self {n : Nat} {addr : BitVec 64} {v : BitVec (n * 8)}
    {mem : Memory} (hn1 : n ≤ 2 ^ 64) :
    Memory.read_bytes n addr (Memory.write_bytes n addr v mem) = v := by
  induction n generalizing addr mem with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    omega
  | succ n ih =>
    simp only [Memory.read_bytes, Memory.write_bytes]
    rw [ih (by omega), read_write_bytes _ n (by omega)]
    have h1 : (addr - (addr + 1#64)).toNat = 2 ^ 64 - 1 := by
      rw [show addr - (addr + 1#64) = -1#64 by bv_omega]; rfl
    simp only [h1, show ¬ 2 ^ 64 - 1 < n by omega, ↓reduceIte, Memory.read_write_same]
    apply BitVec.eq_of_getLsbD_eq; intro i hbound
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hi : i < 8
    · simp [hi]
    · simp [hi, show i - 8 < n * 8 by omega, show 8 + (i - 8) = i by omega]

/-- `read_mem_bytes_of_write_mem_bytes_same`, kernel-checked. -/
theorem read_mem_bytes_write_mem_bytes_self {n : Nat} {addr : BitVec 64} {v : BitVec (n * 8)}
    {s : ArmState} (hn1 : n ≤ 2 ^ 64) :
    read_mem_bytes n addr (write_mem_bytes n addr v s) = v := by
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.write_mem_bytes_eq_mem_write_bytes,
    read_bytes_write_bytes_self hn1]

/-! ## Four-`stp` `[u32; 8]` read-back and frame lemmas -/

macro "close_stp4_readback" h:ident : tactic =>
  `(tactic| mem_simp [rdn_wr_disj $h, rdn_wr_disj_a $h, rdn_wr_disj_b $h,
    rd4_wr8_lo $h, rd4_wr8_lo_a $h, rd4_wr8_hi $h, rd4_wr8_hi_a $h, _root_.and_self])

macro "close_stp4_frame" h:ident : tactic =>
  `(tactic| mem_simp [rdn_wr_sep_a $h, rdn_wr_sep_ab $h, Nat.le_refl])

theorem stp4_readback (mem : Memory) (a : BitVec 64) (h : mem_legal' a 32)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    let m := Memory.write_bytes 8 (a + 16#64) (a5 ++ a4) (Memory.write_bytes 8 a (a1 ++ a0)
      (Memory.write_bytes 8 (a + 24#64) (a7 ++ a6) (Memory.write_bytes 8 (a + 8#64) (a3 ++ a2) mem)))
    Memory.read_bytes 4 a m = a0 ∧ Memory.read_bytes 4 (a + 4#64) m = a1 ∧
    Memory.read_bytes 4 (a + 8#64) m = a2 ∧ Memory.read_bytes 4 (a + 12#64) m = a3 ∧
    Memory.read_bytes 4 (a + 16#64) m = a4 ∧ Memory.read_bytes 4 (a + 20#64) m = a5 ∧
    Memory.read_bytes 4 (a + 24#64) m = a6 ∧ Memory.read_bytes 4 (a + 28#64) m = a7 := by
  close_stp4_readback h

theorem stp4_frame (mem : Memory) (a : BitVec 64)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n a 32) (v0 v1 v2 v3 : BitVec 64) :
    Memory.read_bytes n addr (Memory.write_bytes 8 (a + 16#64) v2 (Memory.write_bytes 8 a v0
      (Memory.write_bytes 8 (a + 24#64) v3 (Memory.write_bytes 8 (a + 8#64) v1 mem)))) =
    Memory.read_bytes n addr mem := by
  close_stp4_frame hsep

theorem stp4_seq_readback (mem : Memory) (a : BitVec 64) (h : mem_legal' a 32)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    let m := Memory.write_bytes 8 (a + 24#64) (a7 ++ a6) (Memory.write_bytes 8 (a + 16#64)
      (a5 ++ a4) (Memory.write_bytes 8 (a + 8#64) (a3 ++ a2) (Memory.write_bytes 8 a (a1 ++ a0) mem)))
    Memory.read_bytes 4 a m = a0 ∧ Memory.read_bytes 4 (a + 4#64) m = a1 ∧
    Memory.read_bytes 4 (a + 8#64) m = a2 ∧ Memory.read_bytes 4 (a + 12#64) m = a3 ∧
    Memory.read_bytes 4 (a + 16#64) m = a4 ∧ Memory.read_bytes 4 (a + 20#64) m = a5 ∧
    Memory.read_bytes 4 (a + 24#64) m = a6 ∧ Memory.read_bytes 4 (a + 28#64) m = a7 := by
  close_stp4_readback h

theorem stp4_seq_frame (mem : Memory) (a : BitVec 64)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n a 32) (v0 v1 v2 v3 : BitVec 64) :
    Memory.read_bytes n addr (Memory.write_bytes 8 (a + 24#64) v3 (Memory.write_bytes 8
      (a + 16#64) v2 (Memory.write_bytes 8 (a + 8#64) v1 (Memory.write_bytes 8 a v0 mem)))) =
    Memory.read_bytes n addr mem := by
  close_stp4_frame hsep

/-! ## Eight-word views of the linked read-only data shared by hashes and field arithmetic -/

namespace SHA256

open Simplicity SimplicityBin.Program.Sha256

/-- The `[u32; 8]` at `addr` (little-endian words, as `rustc` lays it out) as a `Hash256`. -/
def state_at (addr : BitVec 64) (s : ArmState) : Hash256 :=
  ⟨read_mem_bytes 4 addr s, read_mem_bytes 4 (addr + 4#64) s,
   read_mem_bytes 4 (addr + 8#64) s, read_mem_bytes 4 (addr + 12#64) s,
   read_mem_bytes 4 (addr + 16#64) s, read_mem_bytes 4 (addr + 20#64) s,
   read_mem_bytes 4 (addr + 24#64) s, read_mem_bytes 4 (addr + 28#64) s⟩

theorem state_at_of_mem_eq {s1 s0 : ArmState} (h : s1.mem = s0.mem) (a : BitVec 64) :
    state_at a s1 = state_at a s0 := by
  simp only [state_at, read_mem_bytes_of_mem_eq h]

def RodataLoaded (s : ArmState) : Prop :=
  ∀ i < rodata_size, read_mem_bytes 1 (rodata_base + BitVec.ofNat 64 i) s = rodata.getD i 0#8

def rodataMem : Memory := fun a =>
  if (a - rodata_base).toNat < rodata_size then rodata.getD (a - rodata_base).toNat 0#8 else 0#8

theorem rodataMem_at (i : Nat) (hi : i < rodata_size) :
    rodataMem (rodata_base + BitVec.ofNat 64 i) = rodata.getD i 0#8 := by
  have hsub : rodata_base + BitVec.ofNat 64 i - rodata_base = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hnat : (BitVec.ofNat 64 i).toNat = i := by
    simp only [BitVec.toNat_ofNat, rodata_size] at hi ⊢; omega
  simp only [rodataMem, hsub, hnat, hi, ↓reduceIte]

theorem rodataLoaded_of_mem {s : ArmState}
    (h : ∀ i < rodata_size, read_mem_bytes 1 (rodata_base + BitVec.ofNat 64 i) s =
      Memory.read_bytes 1 (rodata_base + BitVec.ofNat 64 i) rodataMem) :
    RodataLoaded s := fun i hi => by
  rw [h i hi, Memory.read_bytes_one_eq]; exact rodataMem_at i hi

def rodataWord (o : Nat) : BitVec 32 :=
  rodata.getD (o + 3) 0#8 ++ rodata.getD (o + 2) 0#8 ++ rodata.getD (o + 1) 0#8 ++ rodata.getD o 0#8

def rodataHash (o : Nat) : Hash256 :=
  ⟨rodataWord o, rodataWord (o + 4), rodataWord (o + 8), rodataWord (o + 12),
   rodataWord (o + 16), rodataWord (o + 20), rodataWord (o + 24), rodataWord (o + 28)⟩

theorem rodata_word_at (s : ArmState) (h : RodataLoaded s) (o : Nat) (ho : o + 4 ≤ rodata_size) :
    read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 o) s = rodataWord o := by
  have hb : ∀ c < 4, Memory.read (rodata_base + BitVec.ofNat 64 (o + c)) s.mem =
      rodata.getD (o + c) 0#8 := fun c hc => by simpa only [memory_rules] using h (o + c) (by omega)
  simp only [memory_rules]
  rw [read_bytes_4]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hb 3 (by omega), hb 2 (by omega), hb 1 (by omega),
    show o = o + 0 from rfl, hb 0 (by omega)]
  rfl

theorem rodata_state_at (s : ArmState) (h : RodataLoaded s) (o : Nat)
    (ho : o + 32 ≤ rodata_size) : state_at (rodata_base + BitVec.ofNat 64 o) s = rodataHash o := by
  simp only [state_at, rodataHash, BitVec.add_assoc, ← BitVec.ofNat_add,
    rodata_word_at s h o (by omega), rodata_word_at s h (o + 4) (by omega),
    rodata_word_at s h (o + 8) (by omega), rodata_word_at s h (o + 12) (by omega),
    rodata_word_at s h (o + 16) (by omega), rodata_word_at s h (o + 20) (by omega),
    rodata_word_at s h (o + 24) (by omega), rodata_word_at s h (o + 28) (by omega)]

end SHA256
end SimplicityBin
