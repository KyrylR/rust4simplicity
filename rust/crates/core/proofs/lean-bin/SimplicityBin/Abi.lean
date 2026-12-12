import Arm.Syntax
import Arm.Exec
import Arm.Insts.Common
import Arm.Memory.SeparateAutomation
import Tactics.Sym
import Tactics.Aggregate

/-! # AAPCS64 entry conditions and shared proof helpers

What a caller of a `bin-abi` forwarder establishes before `bl`: the program is
loaded, `pc` is at the symbol's linked address, the model has no pending error,
and `sp` is 16-byte aligned. Also holds shared register/flag/alignment/witness
lemmas and compact tactic macros used across Track B. -/

namespace SimplicityBin

open BitVec

/-- The 32-bit view `wN` of general-purpose register `xN`, as AAPCS64 passes `u32`. -/
abbrev w32 (i : BitVec 5) (s : ArmState) : BitVec 32 := setWidth 32 (r (.GPR i) s)

/-- State `s` is about to execute the function at `entry` of `program`. -/
structure Entry (program : Program) (entry : BitVec 64) (s : ArmState) : Prop where
  pc : read_pc s = entry
  program : s.program = program
  sp_aligned : CheckSPAlignment s
  err : read_err s = .None

/-- The all-zero state with `program` loaded and `pc := entry`. -/
def entryState (program : Program) (entry : BitVec 64) : ArmState :=
  write_pc entry (set_program ArmState.default program)

theorem entryState_entry (program : Program) (entry : BitVec 64) :
    Entry program entry (entryState program entry) := by
  refine ⟨by simp [entryState, state_simp_rules], by simp [entryState, state_simp_rules, set_program], ?_, ?_⟩
  · simp only [entryState, CheckSPAlignment, Aligned, state_simp_rules, minimal_theory]; with_unfolding_all rfl
  · simp only [entryState, state_simp_rules, minimal_theory]; with_unfolding_all rfl

theorem Entry.satisfiable (program : Program) (entry : BitVec 64) :
    ∃ s, Entry program entry s :=
  ⟨_, entryState_entry program entry⟩

/-! ## Shared bitvector, flag, alignment, and register helpers -/

theorem extractLsb'_append_lo {n : Nat} (hi lo : BitVec n) : extractLsb' 0 n (hi ++ lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi']

theorem extractLsb'_append_hi {n : Nat} (hi lo : BitVec n) : extractLsb' n n (hi ++ lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi']

theorem extractLsb'_append_lo64 (hi lo : BitVec 64) : extractLsb' 0 64 (hi ++ lo) = lo := extractLsb'_append_lo hi lo
theorem extractLsb'_append_hi64 (hi lo : BitVec 64) : extractLsb' 64 64 (hi ++ lo) = hi := extractLsb'_append_hi hi lo

private theorem awc_sum {n : Nat} (x z : BitVec n) (c : BitVec 1) :
    (setWidth (n + 1) x + setWidth (n + 1) z + setWidth (n + 1) c).toNat =
      x.toNat + z.toNat + c.toNat := by
  have hx := x.isLt
  have hz := z.isLt
  have hc := c.isLt
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, hp]
  rw [Nat.mod_eq_of_lt (show x.toNat < _ by omega), Nat.mod_eq_of_lt (show z.toNat < _ by omega),
    Nat.mod_eq_of_lt (show c.toNat < _ by omega),
    Nat.mod_eq_of_lt (show x.toNat + z.toNat < _ by omega),
    Nat.mod_eq_of_lt (show x.toNat + z.toNat + c.toNat < _ by omega)]

theorem awc_c {n : Nat} (x z : BitVec n) (c : BitVec 1) :
    (AddWithCarry x z c).snd.c = if 2 ^ n ≤ x.toNat + z.toNat + c.toNat then 1#1 else 0#1 := by
  have hx := x.isLt
  have hz := z.isLt
  have hc := c.isLt
  have h1 := awc_sum x z c
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : (setWidth (n + 1) (setWidth n (setWidth (n + 1) x + setWidth (n + 1) z +
      setWidth (n + 1) c))).toNat = (x.toNat + z.toNat + c.toNat) % 2 ^ n := by
    simp only [BitVec.toNat_setWidth, h1, hp]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))
  simp only [AddWithCarry, make_pstate, ← BitVec.toNat_inj, h1, h2]
  by_cases h : 2 ^ n ≤ x.toNat + z.toNat + c.toNat
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp only [h, show ¬ x.toNat + z.toNat + c.toNat - 2 ^ n =
      x.toNat + z.toNat + c.toNat by omega, ↓reduceIte]
  · rw [Nat.mod_eq_of_lt (by omega)]; simp only [h, ↓reduceIte]

theorem awc_z {n : Nat} (x z : BitVec n) (c : BitVec 1) :
    (AddWithCarry x z c).snd.z = if (x.toNat + z.toNat + c.toNat) % 2 ^ n = 0 then 1#1 else 0#1 := by
  have h1 : (setWidth n (setWidth (n + 1) x + setWidth (n + 1) z + setWidth (n + 1) c)).toNat =
      (x.toNat + z.toNat + c.toNat) % 2 ^ n := by
    rw [BitVec.toNat_setWidth, awc_sum]
  simp only [AddWithCarry, make_pstate, BitVec.zero_eq, ← BitVec.toNat_inj, h1, BitVec.toNat_ofNat,
    Nat.zero_mod]

/-! ## Flags of `cmp` and `subs` -/

theorem awc64_c (x z : BitVec 64) :
    (AddWithCarry x z 1#1).snd.c = if 2 ^ 64 ≤ x.toNat + z.toNat + 1 then 1#1 else 0#1 := awc_c x z 1#1

theorem awc64_z (x z : BitVec 64) :
    (AddWithCarry x z 1#1).snd.z = if (x.toNat + z.toNat + 1) % 2 ^ 64 = 0 then 1#1 else 0#1 := awc_z x z 1#1

theorem awc32_c (x z : BitVec 32) :
    (AddWithCarry x z 1#1).snd.c = if 2 ^ 32 ≤ x.toNat + z.toNat + 1 then 1#1 else 0#1 := awc_c x z 1#1

theorem awc32_z (x z : BitVec 32) :
    (AddWithCarry x z 1#1).snd.z = if (x.toNat + z.toNat + 1) % 2 ^ 32 = 0 then 1#1 else 0#1 := awc_z x z 1#1

private theorem awc_mod_zero {n : Nat} (x z : BitVec n) (c : Nat) (hz : z.toNat + c + 1 = 2 ^ n) :
    (x.toNat + z.toNat + 1) % 2 ^ n = 0 ↔ x.toNat = c := by
  have hx := x.isLt
  by_cases hM : 2 ^ n ≤ x.toNat + z.toNat + 1
  · rw [Nat.mod_eq_sub_mod hM, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem cmp_z (n c : Nat) (y : BitVec 64) (hy : y.toNat + c + 1 = 2 ^ 64) (hn : n ≤ c) :
    (AddWithCarry (BitVec.ofNat 64 n) y 1#1).snd.z = if n = c then 1#1 else 0#1 := by
  have hy' := y.isLt
  have hn' : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  simp only [awc_z, show (1#1).toNat = 1 by rfl, awc_mod_zero (BitVec.ofNat 64 n) y c hy]
  simp only [hn']

theorem awc_z_eq {n : Nat} (x z : BitVec n) (c : Nat) (hz : z.toNat + c + 1 = 2 ^ n) :
    (AddWithCarry x z 1#1).snd.z = 1#1 ↔ x.toNat = c := by
  simp only [awc_z, show (1#1).toNat = 1 by rfl, awc_mod_zero x z c hz]
  by_cases h : x.toNat = c <;> simp [h]

private theorem awc_hi {n : Nat} (x z : BitVec n) (c : Nat) (hz : z.toNat + c + 1 = 2 ^ n) :
    ((AddWithCarry x z 1#1).snd.c = 1#1 ∧ (AddWithCarry x z 1#1).snd.z = 0#1) ↔ c < x.toNat := by
  have hx := x.isLt
  simp only [awc_c, awc_z, show (1#1).toNat = 1 by rfl, awc_mod_zero x z c hz]
  by_cases hlt : c < x.toNat
  · simp [hlt, show 2 ^ n ≤ x.toNat + z.toNat + 1 by omega, show x.toNat ≠ c by omega]
  · by_cases hxc : x.toNat = c
    · simp [hxc]
    · simp [hlt, show ¬ 2 ^ n ≤ x.toNat + z.toNat + 1 by omega]

theorem cmp_hi (x y : BitVec 64) :
    ((AddWithCarry x (~~~y) 1#1).snd.c = 1#1 ∧ (AddWithCarry x (~~~y) 1#1).snd.z = 0#1) ↔
      y.toNat < x.toNat := by
  apply awc_hi x (~~~y) y.toNat
  have := y.isLt
  rw [BitVec.toNat_not]
  omega

theorem cmp_imm_hi (v z : BitVec 32) (c : Nat) (hz : z.toNat + c + 1 = 2 ^ 32) :
    ((AddWithCarry v z 1#1).snd.c = 1#1 ∧ (AddWithCarry v z 1#1).snd.z = 0#1) ↔ c < v.toNat :=
  awc_hi v z c hz

theorem cmp_imm_eq (v z : BitVec 32) (c : Nat) (hz : z.toNat + c + 1 = 2 ^ 32) :
    (AddWithCarry v z 1#1).snd.z = 1#1 ↔ v.toNat = c :=
  awc_z_eq v z c hz

theorem subs_c (a b : BitVec 32) : (AddWithCarry a (~~~b) 1#1).snd.c = 1#1 ↔ b.toNat ≤ a.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [awc32_c, BitVec.toNat_not]
  simp only [Nat.reducePow] at ha hb ⊢
  by_cases h : b.toNat ≤ a.toNat
  · simp [h, show 4294967296 ≤ a.toNat + (4294967296 - 1 - b.toNat) + 1 by omega]
  · simp [h, show ¬ 4294967296 ≤ a.toNat + (4294967296 - 1 - b.toNat) + 1 by omega]

theorem awc32_c0 (x z : BitVec 32) :
    (AddWithCarry x z 0#1).snd.c = if 2 ^ 32 ≤ x.toNat + z.toNat then 1#1 else 0#1 := by
  simpa using awc_c x z 0#1

theorem adds_c (x y : BitVec 32) :
    (AddWithCarry x y 0#1).snd.c = 1#1 ↔ 2 ^ 32 ≤ x.toNat + y.toNat := by
  rw [awc32_c0]
  by_cases h : 2 ^ 32 ≤ x.toNat + y.toNat <;> simp [h]

theorem cmp_zero (v : BitVec 32) : (AddWithCarry v 4294967295#32 1#1).snd.z = 1#1 ↔ v = 0#32 := by
  rw [cmp_imm_eq v 4294967295#32 0 (by decide), ← BitVec.toNat_inj, BitVec.toNat_ofNat]

/-! ## Moves, shifts and masks -/

theorem sw32_sw64 (v : BitVec 32) : setWidth 32 (setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Nat.reducePow]
  omega

theorem toNat_sw64 (v : BitVec 32) : (setWidth 64 v).toNat = v.toNat := by
  have := v.isLt
  simp only [BitVec.toNat_setWidth, Nat.reducePow] at this ⊢
  omega

theorem sw64_lsl4 (v : BitVec 32) : setWidth 64 v <<< 4 = BitVec.ofNat 64 (16 * v.toNat) := by
  have := v.isLt; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reducePow] at this ⊢; omega

theorem mask_hi32 : (18446744069414584320#64) = allOnes 64 <<< 32 := by decide +kernel
theorem mask_all : (18446744073709551615#64) = allOnes 64 := by decide +kernel
theorem mask_lo32 : (4294967295#64) = allOnes 64 >>> 32 := by decide +kernel

theorem sub16 (x : BitVec 64) : x - 16#64 = x + 18446744073709551600#64 := by rw [BitVec.sub_eq_add_neg]; rfl
theorem sp_restore (x : BitVec 64) : x + 18446744073709551600#64 + 16#64 = x := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]

theorem aligned_add_const (x c : BitVec 64) (hx : Aligned x 4) (hc : c.toNat % 16 = 0) :
    Aligned (x + c) 4 := by
  simp only [Aligned, BitVec.zero_eq] at *
  have hx' := congrArg BitVec.toNat hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega

theorem aligned_sub_const (x c : BitVec 64) (hx : Aligned x 4) (hc : c.toNat % 16 = 0) :
    Aligned (x - c) 4 := by
  rw [BitVec.sub_eq_add_neg]
  exact aligned_add_const x (-c) hx (by rw [BitVec.toNat_neg]; omega)

theorem sp_aligned_sub {s : ArmState} (h : CheckSPAlignment s) (c : BitVec 64)
    (hc : c.toNat % 16 = 0) : Aligned (r (.GPR 31#5) s - c) 4 := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] at h
  exact aligned_sub_const _ _ h hc

theorem sp_aligned_add {s : ArmState} (h : CheckSPAlignment s) (c : BitVec 64)
    (hc : c.toNat % 16 = 0) : Aligned (r (.GPR 31#5) s + c) 4 := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] at h
  exact aligned_add_const _ _ h hc

theorem sp_aligned_of_sp {s s' : ArmState} (h : r (.GPR 31#5) s = r (.GPR 31#5) s')
    (h' : CheckSPAlignment s') : CheckSPAlignment s := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq, h] at h' ⊢; exact h'

theorem not_mem_of_subset {l₁ l₂ : List StateField} (h : ∀ x ∈ l₁, x ∈ l₂) {f : StateField}
    (hf : f ∉ l₂) : f ∉ l₁ :=
  fun hm => hf (h f hm)

theorem read_mem_bytes_of_mem_eq {s1 s0 : ArmState} (h : s1.mem = s0.mem) (n : Nat)
    (a : BitVec 64) : read_mem_bytes n a s1 = read_mem_bytes n a s0 := by
  simp only [memory_rules, h]

theorem pairwiseSeparate_three {a b c : Memory.Region} (hab : mem_separate' a.1 a.2 b.1 b.2)
    (hac : mem_separate' a.1 a.2 c.1 c.2) (hbc : mem_separate' b.1 b.2 c.1 c.2) :
    Memory.Region.pairwiseSeparate [a, b, c] := by
  simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, hab, hac, hbc]

theorem pairwiseSeparate_four {a b c d : Memory.Region}
    (hab : mem_separate' a.1 a.2 b.1 b.2) (hac : mem_separate' a.1 a.2 c.1 c.2)
    (had : mem_separate' a.1 a.2 d.1 d.2) (hbc : mem_separate' b.1 b.2 c.1 c.2)
    (hbd : mem_separate' b.1 b.2 d.1 d.2) (hcd : mem_separate' c.1 c.2 d.1 d.2) :
    Memory.Region.pairwiseSeparate [a, b, c, d] := by
  simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, hab, hac, had, hbc, hbd, hcd]

theorem pairwiseSeparate_five {a b c d e : Memory.Region}
    (hab : mem_separate' a.1 a.2 b.1 b.2) (hac : mem_separate' a.1 a.2 c.1 c.2)
    (had : mem_separate' a.1 a.2 d.1 d.2) (hae : mem_separate' a.1 a.2 e.1 e.2)
    (hbc : mem_separate' b.1 b.2 c.1 c.2) (hbd : mem_separate' b.1 b.2 d.1 d.2)
    (hbe : mem_separate' b.1 b.2 e.1 e.2) (hcd : mem_separate' c.1 c.2 d.1 d.2)
    (hce : mem_separate' c.1 c.2 e.1 e.2) (hde : mem_separate' d.1 d.2 e.1 e.2) :
    Memory.Region.pairwiseSeparate [a, b, c, d, e] := by
  simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, hab, hac, had, hae, hbc, hbd,
    hbe, hcd, hce, hde]

/-! ## Generic register/memory entry witness -/

/-- Witness registers with `x0`–`x5`, `sp`, `x30 = 0x100000`, `pc = entry`. -/
def argsRegs6 (program : Program) (entry a0 a1 a2 a3 a4 a5 sp : BitVec 64) : ArmState :=
  w (.GPR 30#5) 0x100000#64 <| w (.GPR 31#5) sp <| w (.GPR 5#5) a5 <| w (.GPR 4#5) a4 <|
    w (.GPR 3#5) a3 <| w (.GPR 2#5) a2 <| w (.GPR 1#5) a1 <| w (.GPR 0#5) a0 <|
      entryState program entry

/-- An entry state with arbitrary `x0`–`x5`, aligned `sp`, `x30 = 0x100000`, and memory `m`. -/
theorem args6_witness (program : Program) (entry a0 a1 a2 a3 a4 a5 sp : BitVec 64)
    (hsp : Aligned sp 4) (m : Memory) :
    ∃ s0 : ArmState, Entry program entry s0 ∧
      r (.GPR 0) s0 = a0 ∧ r (.GPR 1) s0 = a1 ∧ r (.GPR 2) s0 = a2 ∧ r (.GPR 3) s0 = a3 ∧
      r (.GPR 4) s0 = a4 ∧ r (.GPR 5) s0 = a5 ∧ r (.GPR 31) s0 = sp ∧ r (.GPR 30) s0 = 0x100000#64 ∧
      ∀ n a, read_mem_bytes n a s0 = Memory.read_bytes n a m := by
  let s0 : ArmState := { argsRegs6 program entry a0 a1 a2 a3 a4 a5 sp with mem := m }
  have hr : ∀ f, r f s0 = r f (argsRegs6 program entry a0 a1 a2 a3 a4 a5 sp) := fun f => by
    cases f <;> with_unfolding_all rfl
  refine ⟨s0, ⟨(hr .PC).trans (by with_unfolding_all rfl),
      by simp [s0, argsRegs6, entryState, state_simp_rules, set_program], ?_,
      (hr .ERR).trans (by with_unfolding_all rfl)⟩,
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    fun n a => by simp only [s0, memory_rules]⟩
  have sp' : r (.GPR 31#5) s0 = sp := (hr _).trans (by with_unfolding_all rfl)
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq, sp']; exact hsp

/-- An entry state with arbitrary `x0`–`x4`, aligned `sp`, `x30 = 0x100000`, and memory `m`. -/
theorem args5_witness (program : Program) (entry a0 a1 a2 a3 a4 sp : BitVec 64)
    (hsp : Aligned sp 4) (m : Memory) :
    ∃ s0 : ArmState, Entry program entry s0 ∧
      r (.GPR 0) s0 = a0 ∧ r (.GPR 1) s0 = a1 ∧ r (.GPR 2) s0 = a2 ∧ r (.GPR 3) s0 = a3 ∧
      r (.GPR 4) s0 = a4 ∧ r (.GPR 31) s0 = sp ∧ r (.GPR 30) s0 = 0x100000#64 ∧
      ∀ n a, read_mem_bytes n a s0 = Memory.read_bytes n a m := by
  obtain ⟨s0, he, h0, h1, h2, h3, h4, -, hsp, h30, hm⟩ :=
    args6_witness program entry a0 a1 a2 a3 a4 0#64 sp hsp m
  exact ⟨s0, he, h0, h1, h2, h3, h4, hsp, h30, hm⟩

/-- An entry state with `x0`–`x3`, `sp = 0x300000000`, and memory `m`. -/
theorem args_witness (program : Program) (entry a0 a1 a2 a3 : BitVec 64) (m : Memory) :
    ∃ s0 : ArmState, Entry program entry s0 ∧
      r (.GPR 0) s0 = a0 ∧ r (.GPR 1) s0 = a1 ∧ r (.GPR 2) s0 = a2 ∧ r (.GPR 3) s0 = a3 ∧
      r (.GPR 31) s0 = 0x300000000#64 ∧ ∀ n a, read_mem_bytes n a s0 = Memory.read_bytes n a m := by
  obtain ⟨s0, he, h0, h1, h2, h3, -, hsp, -, hm⟩ :=
    args5_witness program entry a0 a1 a2 a3 0#64 0x300000000#64 (by decide) m
  exact ⟨s0, he, h0, h1, h2, h3, hsp, hm⟩

theorem words_witness (program : Program) (entry : BitVec 64) (x y z : BitVec 32) :
    ∃ s0 : ArmState, Entry program entry s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧ w32 2 s0 = z := by
  obtain ⟨s0, he, h0, h1, h2, -, -, -⟩ :=
    args_witness program entry (setWidth 64 x) (setWidth 64 y) (setWidth 64 z) 0#64 fun _ => 0#8
  exact ⟨s0, he, by rw [w32, h0, sw32_sw64], by rw [w32, h1, sw32_sw64], by rw [w32, h2, sw32_sw64]⟩

/-! ## Loop induction and register-preservation combinators -/

/-- Run a fixed-step loop body `count` times, advancing an invariant `inv s i`. -/
theorem run_loop {s : ArmState} {steps count : Nat} (inv : ArmState → Nat → Prop)
    (start : inv s 0) (next : ∀ {i t}, i < count → inv t i → inv (run steps t) (i + 1)) :
    ∀ i ≤ count, inv (run (steps * i) s) i
  | 0, _ => start
  | i + 1, hi => by
    rw [Nat.mul_succ, run_plus]
    exact next hi (run_loop inv start next i (by omega))

/-- Combine restoration of callee-saved registers with preservation of all remaining
non-clobbered registers. -/
theorem regs_preserved_of_saved {clob saved : List StateField} {s0 sf : ArmState}
    (hsaved : ∀ f ∈ saved, r f sf = r f s0)
    (hrest : ∀ f, f ∉ clob ++ saved → r f sf = r f s0) :
    ∀ f, f ∉ clob → r f sf = r f s0 := by
  intro f hf
  by_cases h : f ∈ saved
  · exact hsaved f h
  · exact hrest f fun hm => (List.mem_append.1 hm).elim hf h

/-! ## Shared tactic macros -/

/-- Export a specialization with exactly the remaining binders of its proof. -/
macro "specialize_theorem " name:ident " := " proof:term : command =>
  `(theorem $name : type_of% ($proof) := $proof)

/-- Close a `REGS_UNCHANGED_EXCEPT` / `∀ f, f ∉ L → r f sf = r f s0` goal via `sym_aggregate`. -/
macro "sym_regs" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [$ls,*, List.cons_append, List.nil_append, List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate))

macro "sym_regs" : tactic =>
  `(tactic| (
    simp only [List.cons_append, List.nil_append, List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate))

syntax "rw_preserved " ident " [" term,* "]" : tactic
macro_rules
  | `(tactic| rw_preserved $_ []) => `(tactic| skip)
  | `(tactic| rw_preserved $hf [$h]) => `(tactic| rw [$h _ (not_mem_of_subset (by decide) $hf)])
  | `(tactic| rw_preserved $hf [$h, $hs,*]) =>
    `(tactic| (rw [$h _ (not_mem_of_subset (by decide) $hf)]; rw_preserved $hf [$hs,*]))

/-- Close `∀ f, f ∉ clob → r f sf = r f s0` when saved registers are restored by hypotheses
and all remaining registers are preserved through the segment hypotheses `hs`. -/
macro "close_saved_regs " clob:term:max "[" sv:term,* "]" "via" "[" hs:term,* "]" : tactic =>
  `(tactic| (
    refine regs_preserved_of_saved (clob := $clob) (saved := [$sv,*])
      (fun f hsv => ?_) (fun f hf' => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsv
      repeat' (rcases hsv with h | hsv)
      all_goals
        try subst h
        try subst hsv
        assumption
    · rw_preserved hf' [$hs,*]))

/-- Close a `REGS_UNCHANGED_EXCEPT` goal on a `w`/`write_mem_bytes` chain. -/
macro "close_w_regs" : tactic =>
  `(tactic| (
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    repeat (rcases hf with ⟨_, hf⟩)
    simp only [state_simp_rules, ne_eq, not_false_eq_true, *]))

/-- Run `simp` with `decide := true` and numeral/BitVec arithmetic reductions for memory rules. -/
macro "mem_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {maxSteps := 10000000, decide := true}) only
    [$ls,*, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff])

/-- Closes a separation or legality goal by `omega` over the named hypotheses only. -/
syntax "sep_omega" (ppSpace colGt ident)* : tactic
macro_rules
  | `(tactic| sep_omega $hs*) =>
    `(tactic| (simp only [mem_separate'.iff_omega, mem_legal'.iff_omega, BitVec.toNat_add,
      BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at $hs* ⊢; omega))

/-- Step a register-only leaf from its supplied entry and run equation. -/
macro "step_leaf " he:ident hr:ident e:ident n:num : tactic => `(tactic| (
  obtain ⟨hpc, hprog, hsp, herr⟩ := $he
  simp_all only [state_simp_rules, $e:ident, -$hr:ident]
  sym_n $n:num))

/-- Expand an inclusive instruction range. Resolve the program once so every
step uses its fully qualified equation, even inside a local tactic macro. -/
elab "step_range " prog:ident "[" lo:num "-" hi:num "]"
    "using" pc:ident pg:ident err:ident "at" hr:ident
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let program ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo prog
  let mut steps := #[]
  for addr in [lo.getNat:hi.getNat+1:4] do
    let hex := (BitVec.ofNat 64 addr).toHexWithoutLeadingZeroes
    let id := Lean.mkCIdent (Lean.Name.str program ("stepi_eq_0x" ++ hex))
    steps := steps.push (← `(Lean.Parser.Tactic.simpLemma| $id:ident))
  Lean.Elab.Tactic.evalTactic (← `(tactic| simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, $pg:ident, $pc:ident, $err:ident]) only
    [run_opener_general, run_opener_zero, $steps,*, state_simp_rules, decide_false, decide_true,
      ↓reduceIte, $ls,*] at $hr:ident))

end SimplicityBin
