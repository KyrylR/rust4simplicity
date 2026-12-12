import SimplicityBin.Merkle
import SimplicityBin.Types
import SimplicityCore.Spec.Jets.Core

/-! # The initial core jets

`bin-abi` exports one `extern "C"` forwarder per jet of `simplicity_core::jets::core`. Each of
the theorems below runs the linked machine code from an AAPCS64 entry state and relates its
result to the unmodified `Spec`'s `Simplicity.CoreJet.eval`, the jets' denotational semantics: `u32`
arguments arrive in `w0`–`w2` and are the `Spec` words `ofU32 wN`; a bit argument is
`ofBit (wN ≠ 0)`; a `bool` result is `ofBit (w0 ≠ 0)`; a `CarryWord { carry, word }` comes
back in `x0` (`carry` in the low half) and is `carryWordSem x0 = (ofBit (carry ≠ 0), ofU32 word)`;
and the 256-bit midstates are the `[u32; 8]` buffers `state_at` reads (`h[0]` most
significant). Every theorem also gives the exact result register, the full register frame
and the memory frame, and every precondition has a `_pre_satisfiable` witness for all inputs.

* `r4s_jet_verify`: `w0 = 0` returns `0` (`eval` fails), otherwise `1` (`eval` is `some ()`).
* `r4s_jet_add_32`, `r4s_jet_full_add_32`: carry and sum, via `adds` and `cset`/`csinc`.
* `r4s_jet_eq_32`, `r4s_jet_and_32`, `r4s_jet_or_32`, `r4s_jet_xor_32`, `r4s_jet_ch_32`,
  `r4s_jet_maj_32`: one to four ALU instructions each.
* `r4s_jet_sha_256_iv`: eight `mov`/`movk` pairs and four `stp` write `SHA256.iv` to `*out`.
* `r4s_jet_sha_256_block`: copies `*h` to `*out` and calls (`bl`) `r4s_sha256_compress`.
  The theorem steps only its own 14 instructions and composes
  `compress_machine_code_correct`, without stepping the 64 rounds again. -/

namespace SimplicityBin.CoreJets

open BitVec Simplicity Simplicity.CoreJet SimplicityBin.Program.Sha256 SimplicityBin.Types
  SimplicityBin.SHA256

/-! ## `Spec` values -/

theorem read32_ofU32 (x : BitVec 32) : BitWidth.w32.read (ofU32 x) = x :=
  (Ty.wordEquiv 5).right_inv x

theorem toHash256_ofHash256 (H : Hash256) : toHash256 (ofHash256 H) = H := by
  rw [toHash256, ofHash256, (Ty.wordEquiv 8).right_inv, Hash256.ofBitVec_toBitVec]

theorem toBit_ofBit (b : Bool) : toBit (ofBit b) = b := by cases b <;> rfl

/-- A `CarryWord { carry, word }` as `rustc` returns it in `x0`: `carry` (`0` or `1`) in the
low half, `word` in the high half. -/
def carryWord (c : Bool) (v : BitVec 32) : BitVec 64 := v ++ (if c then 1#32 else 0#32)

/-- The `Spec` value `(carry, word) : 2 × 2^32` of a `CarryWord` returned in `x0`. -/
def carryWordSem (x : BitVec 64) : (Ty.prod (.word 0) (.word 5)).Sem :=
  (ofBit (extractLsb' 0 32 x != 0#32), ofU32 (extractLsb' 32 32 x))

theorem carryWordSem_carryWord (c : Bool) (v : BitVec 32) :
    carryWordSem (carryWord c v) = (ofBit c, ofU32 v) := by
  cases c <;> simp only [carryWordSem, carryWord, extractLsb'_append_lo32,
    extractLsb'_append_hi32] <;> rfl

/-! ## The instructions `rustc` selected -/

theorem awc32_c0 (x z : BitVec 32) :
    (AddWithCarry x z 0#1).snd.c = if 2 ^ 32 ≤ x.toNat + z.toNat then 1#1 else 0#1 := by
  have hx := x.isLt
  have hz := z.isLt
  simp only [AddWithCarry, make_pstate]
  split <;> split <;> rename_i h1 h2
  · exfalso
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceAdd] at this hx hz h2
    omega
  · rfl
  · rfl
  · exfalso; apply h1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceAdd] at hx hz h2 ⊢
    omega

/-- `adds wD, wN, wM` sets `C` exactly when the `u32` sum overflows. -/
theorem adds_c (x y : BitVec 32) :
    (AddWithCarry x y 0#1).snd.c = 1#1 ↔ 2 ^ 32 ≤ x.toNat + y.toNat := by
  rw [awc32_c0]
  split <;> rename_i h
  · simp only [h]
  · simp only [h, iff_false]; decide

/-- `cmp wN, #0` sets `Z` exactly when `wN = 0`. -/
theorem cmp_zero (v : BitVec 32) : (AddWithCarry v 4294967295#32 1#1).snd.z = 1#1 ↔ v = 0#32 := by
  rw [cmp_imm_eq v 4294967295#32 0 (by decide), ← BitVec.toNat_inj, BitVec.toNat_ofNat]

/-- `cmp wN, wM` sets `Z` exactly when the words are equal. -/
theorem cmp_reg_eq (x y : BitVec 32) : (AddWithCarry x (~~~y) 1#1).snd.z = 1#1 ↔ x = y := by
  have hx := x.isLt
  have hy := y.isLt
  rw [awc32_z, BitVec.toNat_not]
  simp only [Nat.reducePow] at hx hy ⊢
  constructor
  · intro h
    split at h
    · apply BitVec.eq_of_toNat_eq; omega
    · exact absurd h (by decide)
  · intro h
    subst h
    split
    · rfl
    · omega

theorem append_toNat (v b : BitVec 32) : (v ++ b).toNat = v.toNat * 2 ^ 32 + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem append_zero_add_one (v : BitVec 32) : v ++ 0#32 + 1#64 = v ++ 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, append_toNat, append_toNat]
  have := v.isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this ⊢
  omega

/-- `lsl x8, x8, #32` of a zero-extended word. -/
theorem lsl32 (v : BitVec 32) :
    (setWidth 64 v).rotateRight 32 &&& 18446744069414584320#64 &&& 18446744073709551615#64 =
      v ++ 0#32 := by
  rw [mask_hi32, mask_all]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_and, getLsbD_rotateRight, getLsbD_shiftLeft, getLsbD_allOnes,
    getLsbD_append, getLsbD_setWidth, getLsbD_zero]
  by_cases h : i < 32
  · simp only [Nat.reduceMod, Nat.reduceSub, h, hi, decide_true, ite_true,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.not_true,
      getLsbD_of_ge v (32 + i) (by omega)]
  · have h2 : i - 32 < 64 := by omega
    simp only [Nat.reduceMod, Nat.reduceSub, h, h2, hi, decide_true, decide_false, ite_false,
      Bool.true_and, Bool.and_true, Bool.not_false]

/-- `orr x0, x9, x8, lsl #32` of two zero-extended words. -/
theorem orr_lsl32 (lo hi : BitVec 32) : setWidth 64 lo ||| setWidth 64 hi <<< 32 = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [getLsbD_or, getLsbD_shiftLeft, getLsbD_append, getLsbD_setWidth]
  by_cases h : i < 32
  · simp only [h, hi', decide_true, ite_true, Bool.true_and, Bool.not_true,
      Bool.false_and, Bool.and_false, Bool.or_false]
  · have h2 : i - 32 < 64 := by omega
    simp only [h, h2, hi', decide_true, decide_false, ite_false, Bool.true_and, Bool.not_false,
      getLsbD_of_ge lo i (by omega), Bool.false_or]

theorem and_bits (x y : BitVec 32) : setWidth 64 y &&& setWidth 64 x = setWidth 64 (x &&& y) := by
  rw [BitVec.and_comm]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [getLsbD_and, getLsbD_setWidth]
  cases x.getLsbD i <;> cases y.getLsbD i <;> simp


theorem add32_bits (x y : BitVec 32) :
    (if ¬(AddWithCarry y x 0#1).snd.c = 1#1 then
      (setWidth 64 (y + x)).rotateRight 32 &&& 18446744069414584320#64 &&& 18446744073709551615#64
    else ((setWidth 64 (y + x)).rotateRight 32 &&& 18446744069414584320#64 &&&
      18446744073709551615#64) + 1#64) =
    carryWord (decide (2 ^ 32 ≤ x.toNat + y.toNat)) (x + y) := by
  simp only [lsl32, adds_c, BitVec.add_comm y x, Nat.add_comm y.toNat, carryWord]
  by_cases h : 2 ^ 32 ≤ x.toNat + y.toNat
  · simp only [h, not_true_eq_false, ite_false, decide_true, ite_true, append_zero_add_one]
  · simp only [h, not_false_eq_true, ite_true, decide_false, Bool.false_eq_true, ite_false]

theorem full_add_parts (b : Bool) (x y : BitVec 32) :
    (if b then 1#32 else 0#32) + (y + x) ++
      (if ¬2 ^ 32 ≤ (if b then 1#32 else 0#32).toNat + (y + x).toNat then
        (if ¬2 ^ 32 ≤ y.toNat + x.toNat then 0#32 else 1#32) else 1#32) =
    x + y + (if b then 1#32 else 0#32) ++
      (if decide (2 ^ 32 ≤ x.toNat + y.toNat + if b then 1 else 0) = true then 1#32 else 0#32) := by
  have := x.isLt
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [append_toNat, append_toNat]
  cases b <;>
  · simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.toNat_add, BitVec.toNat_ofNat] at *
    repeat' split
    all_goals
      simp only [BitVec.toNat_ofNat, decide_eq_true_eq, Nat.reducePow, Nat.reduceMod] at *
      omega

theorem cset_ne (c : BitVec 32) :
    (if (AddWithCarry c 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) =
      if (c != 0#32) = true then 1#32 else 0#32 := by
  simp only [cmp_zero]
  by_cases h : c = 0#32 <;> simp [h]

theorem full_add32_bits (c x y : BitVec 32) :
    setWidth 64 (if ¬(AddWithCarry (if (AddWithCarry c 4294967295#32 1#1).snd.z = 1#1 then 0#32
          else 1#32) (y + x) 0#1).snd.c = 1#1 then
        (if ¬(AddWithCarry y x 0#1).snd.c = 1#1 then 0#32 else 1#32) else 1#32) |||
      setWidth 64 ((if (AddWithCarry c 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) +
        (y + x)) <<< 32 =
    carryWord (decide (2 ^ 32 ≤ x.toNat + y.toNat + if c != 0#32 then 1 else 0))
      (x + y + if c != 0#32 then 1#32 else 0#32) := by
  rw [cset_ne]
  simp only [adds_c, orr_lsl32, carryWord]
  exact full_add_parts _ x y

theorem eq32_bits (x y : BitVec 32) :
    setWidth 64 (if ¬(AddWithCarry x (~~~y) 1#1).snd.z = 1#1 then 0#32 else 1#32) =
      if x = y then 1#64 else 0#64 := by
  simp only [cmp_reg_eq]
  by_cases h : x = y <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> rfl

theorem verify_bits (x : BitVec 32) :
    setWidth 64 (if (AddWithCarry x 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) =
      if x = 0#32 then 0#64 else 1#64 := by
  simp only [cmp_zero]
  by_cases h : x = 0#32 <;> simp only [h, ite_true, ite_false] <;> rfl

theorem or_bits (x y : BitVec 32) : setWidth 64 y ||| setWidth 64 x = setWidth 64 (x ||| y) := by
  rw [BitVec.or_comm]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [getLsbD_or, getLsbD_setWidth]
  cases x.getLsbD i <;> cases y.getLsbD i <;> simp

theorem xor_bits (x y : BitVec 32) : setWidth 64 y ^^^ setWidth 64 x = setWidth 64 (x ^^^ y) := by
  rw [BitVec.xor_comm]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [getLsbD_xor, getLsbD_setWidth]
  cases x.getLsbD i <;> cases y.getLsbD i <;> simp

theorem ch32_bits (x y z : BitVec 32) : z &&& ~~~x ||| y &&& x = SHA256.ch x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [SHA256.ch, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_not]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> simp

theorem maj32_bits (x y z : BitVec 32) : (z ^^^ y) &&& x ^^^ z &&& y = SHA256.maj x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [SHA256.maj, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> simp

/-! ## `CoreJet.eval` of the selected instructions -/

theorem eq32_eval (x y : BitVec 32) :
    CoreJet.eval .eq32 (ofU32 x, ofU32 y) =
      some (ofBit ((if ¬(AddWithCarry x (~~~y) 1#1).snd.z = 1#1 then 0#32 else 1#32) != 0#32)) := by
  simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, cmp_reg_eq]
  change some (ofBit (x == y)) = some (ofBit ((if ¬x = y then 0#32 else 1#32) != 0#32))
  by_cases h : x = y
  · simp [h]
  · have hb : (x == y) = false := by simpa using h
    simp [h, hb]

theorem verify_eval (x : BitVec 32) :
    CoreJet.eval .verify (ofBit (x != 0#32)) =
      if (if (AddWithCarry x 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) = 0#32 then none
      else some () := by
  simp only [cmp_zero]
  by_cases h : x = 0#32
  · simp [h]; rfl
  · have hb : (x != 0#32) = true := by simpa using h
    simp [h, hb]; rfl

theorem add32_eval (x y : BitVec 32) :
    CoreJet.eval .add32 (ofU32 x, ofU32 y) =
      some (carryWordSem (carryWord (decide (2 ^ 32 ≤ x.toNat + y.toNat)) (x + y))) := by
  rw [carryWordSem_carryWord]
  simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, WordJet.sum, WordWidth.bit,
    read32_ofU32, Bool.toNat_false, Nat.add_zero]
  exact congrArg (fun v => some (ofBit (decide (2 ^ 32 ≤ x.toNat + y.toNat)), ofU32 v))
    (BitVec.add_zero (x + y))

theorem full_add32_eval (c x y : BitVec 32) :
    CoreJet.eval .fullAdd32 (ofBit (c != 0#32), (ofU32 x, ofU32 y)) =
      some (carryWordSem (carryWord (decide (2 ^ 32 ≤ x.toNat + y.toNat + if c != 0#32 then 1 else 0))
        (x + y + if c != 0#32 then 1#32 else 0#32))) := by
  rw [carryWordSem_carryWord]
  simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, WordJet.sum, WordWidth.bit,
    read32_ofU32, toBit_ofBit]
  cases (c != 0#32) <;> rfl

/-! ## The jets -/

/-- `r4s_jet_and_32` computes the bitwise AND of `w0` and `w1` (`and32`): 2 instructions. -/
theorem r4s_jet_and_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_and_32_program entry_r4s_jet_and_32 s0) (h_run : sf = run 2 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (w32 0 s0 &&& w32 1 s0) ∧
    CoreJet.eval .and32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_and_32, -h_run]
  sym_n 2
  repeat' apply And.intro
  · exact and_bits _ _
  · simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, BitVec.and_comm]
    rfl
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

/-- `r4s_jet_or_32` computes the bitwise OR of `w0` and `w1` (`or32`): 2 instructions. -/
theorem r4s_jet_or_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_or_32_program entry_r4s_jet_or_32 s0) (h_run : sf = run 2 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (w32 0 s0 ||| w32 1 s0) ∧
    CoreJet.eval .or32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_or_32, -h_run]
  sym_n 2
  repeat' apply And.intro
  · exact or_bits _ _
  · simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, BitVec.or_comm]
    rfl
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

/-- `r4s_jet_xor_32` computes the bitwise XOR of `w0` and `w1` (`xor32`): 2 instructions. -/
theorem r4s_jet_xor_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_xor_32_program entry_r4s_jet_xor_32 s0) (h_run : sf = run 2 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (w32 0 s0 ^^^ w32 1 s0) ∧
    CoreJet.eval .xor32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_xor_32, -h_run]
  sym_n 2
  repeat' apply And.intro
  · exact xor_bits _ _
  · simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, BitVec.xor_comm]
    rfl
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

/-- `r4s_jet_ch_32` computes `SHA256.ch` of `w0`–`w2` (`ch32`): 4 instructions. -/
theorem r4s_jet_ch_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_ch_32_program entry_r4s_jet_ch_32 s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.ch (w32 0 s0) (w32 1 s0) (w32 2 s0)) ∧
    CoreJet.eval .ch32 (ofU32 (w32 0 s0), (ofU32 (w32 1 s0), ofU32 (w32 2 s0))) =
      some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_ch_32, -h_run]
  sym_n 4
  repeat' apply And.intro
  · exact ch_bits _ _ _
  · simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, ch32_bits]
    rfl
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

/-- `r4s_jet_maj_32` computes `SHA256.maj` of `w0`–`w2` (`maj32`): 5 instructions. -/
theorem r4s_jet_maj_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_maj_32_program entry_r4s_jet_maj_32 s0) (h_run : sf = run 5 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.maj (w32 0 s0) (w32 1 s0) (w32 2 s0)) ∧
    CoreJet.eval .maj32 (ofU32 (w32 0 s0), (ofU32 (w32 1 s0), ofU32 (w32 2 s0))) =
      some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_maj_32, -h_run]
  sym_n 5
  repeat' apply And.intro
  · exact maj_bits _ _ _
  · simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, maj32_bits]
    rfl
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

/-- `r4s_jet_eq_32` returns `1` exactly when `w0 = w1` (`eq32`): 3 instructions. -/
theorem r4s_jet_eq_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_eq_32_program entry_r4s_jet_eq_32 s0) (h_run : sf = run 3 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = (if w32 0 s0 = w32 1 s0 then 1#64 else 0#64) ∧
    CoreJet.eval .eq32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (ofBit (w32 0 sf != 0#32)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_eq_32, -h_run]
  sym_n 3
  repeat' apply And.intro
  · exact eq32_bits _ _
  · exact eq32_eval _ _
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

/-- `r4s_jet_verify` returns `0` (the jet fails) on the bit `0` and `1` (it succeeds) otherwise (`verify`): 3 instructions. -/
theorem r4s_jet_verify_correct (s0 sf : ArmState)
    (h_entry : Entry jet_verify_program entry_r4s_jet_verify s0) (h_run : sf = run 3 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = (if w32 0 s0 = 0#32 then 0#64 else 1#64) ∧
    CoreJet.eval .verify (ofBit (w32 0 s0 != 0#32)) = (if w32 0 sf = 0#32 then none else some ()) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_verify, -h_run]
  sym_n 3
  repeat' apply And.intro
  · exact verify_bits _
  · exact verify_eval _
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

/-- `r4s_jet_add_32` returns `CarryWord { carry, word }` of `w0 + w1` (`add32`): 4 instructions. -/
theorem r4s_jet_add_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_add_32_program entry_r4s_jet_add_32 s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = carryWord (decide (2 ^ 32 ≤ (w32 0 s0).toNat + (w32 1 s0).toNat))
      (w32 0 s0 + w32 1 s0) ∧
    CoreJet.eval .add32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (carryWordSem (r (.GPR 0) sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_add_32, -h_run]
  sym_n 4
  repeat' apply And.intro
  · exact add32_bits _ _
  · rw [add32_bits]; exact add32_eval _ _
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

/-- `r4s_jet_full_add_32` returns `CarryWord { carry, word }` of `w1 + w2 + (w0 ≠ 0)` (`fullAdd32`): 8 instructions. -/
theorem r4s_jet_full_add_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_full_add_32_program entry_r4s_jet_full_add_32 s0) (h_run : sf = run 8 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = carryWord
      (decide (2 ^ 32 ≤ (w32 1 s0).toNat + (w32 2 s0).toNat + if w32 0 s0 != 0#32 then 1 else 0))
      (w32 1 s0 + w32 2 s0 + if w32 0 s0 != 0#32 then 1#32 else 0#32) ∧
    CoreJet.eval .fullAdd32 (ofBit (w32 0 s0 != 0#32), (ofU32 (w32 1 s0), ofU32 (w32 2 s0))) =
      some (carryWordSem (r (.GPR 0) sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .GPR 10, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_full_add_32, -h_run]
  sym_n 8
  repeat' apply And.intro
  · rw [full_add32_bits]
    simp only [bne_iff_ne, ne_eq, Nat.reducePow]
  · rw [full_add32_bits]; exact full_add32_eval _ _ _
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate


/-! ## `r4s_jet_sha_256_iv` -/

/-- Read-back of a `[u32; 8]` written by four `stp wN, wM` in address order (`+0`, `+8`,
`+16`, `+24`), as `r4s_jet_sha_256_iv` and `r4s_jet_sha_256_block` store `*out`. -/
theorem stp4_seq_readback (mem : Memory) (a : BitVec 64) (h : mem_legal' a 32)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    let m := Memory.write_bytes 8 (a + 24#64) (a7 ++ a6) (Memory.write_bytes 8 (a + 16#64)
      (a5 ++ a4) (Memory.write_bytes 8 (a + 8#64) (a3 ++ a2) (Memory.write_bytes 8 a (a1 ++ a0) mem)))
    Memory.read_bytes 4 a m = a0 ∧ Memory.read_bytes 4 (a + 4#64) m = a1 ∧
    Memory.read_bytes 4 (a + 8#64) m = a2 ∧ Memory.read_bytes 4 (a + 12#64) m = a3 ∧
    Memory.read_bytes 4 (a + 16#64) m = a4 ∧ Memory.read_bytes 4 (a + 20#64) m = a5 ∧
    Memory.read_bytes 4 (a + 24#64) m = a6 ∧ Memory.read_bytes 4 (a + 28#64) m = a7 := by
  intro m
  have e12 : a + 12#64 = a + 8#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
  have e20 : a + 20#64 = a + 16#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
  have e28 : a + 28#64 = a + 24#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_lo _ a (by mem_omega) a1 a0
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_hi _ a (by mem_omega) a1 a0
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_lo _ (a + 8#64) (by mem_omega) a3 a2
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega), e12]
    exact read4_write8_hi _ (a + 8#64) (by mem_omega) a3 a2
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_lo _ (a + 16#64) (by mem_omega) a5 a4
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega), e20]
    exact read4_write8_hi _ (a + 16#64) (by mem_omega) a5 a4
  · simp only [m]
    exact read4_write8_lo _ (a + 24#64) (by mem_omega) a7 a6
  · simp only [m]
    rw [e28]
    exact read4_write8_hi _ (a + 24#64) (by mem_omega) a7 a6

/-- The same four `stp` change no byte outside `[a, a + 32)`. -/
theorem stp4_seq_frame (mem : Memory) (a : BitVec 64)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n a 32) (v0 v1 v2 v3 : BitVec 64) :
    Memory.read_bytes n addr (Memory.write_bytes 8 (a + 24#64) v3 (Memory.write_bytes 8
      (a + 16#64) v2 (Memory.write_bytes 8 (a + 8#64) v1 (Memory.write_bytes 8 a v0 mem)))) =
    Memory.read_bytes n addr mem := by
  rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]

set_option maxHeartbeats 0 in
/-- `r4s_jet_sha_256_iv` writes `Spec`'s `SHA256.iv` to the `[u32; 8]` at `x0`
(`sha256Iv`): 21 instructions. -/
theorem r4s_jet_sha_256_iv_correct (s0 sf : ArmState)
    (h_entry : Entry jet_sha_256_iv_program entry_r4s_jet_sha_256_iv s0)
    (h_out : mem_legal' (r (.GPR 0) s0) 32) (h_run : sf = run 21 s0) :
    read_err sf = .None ∧
    state_at (r (.GPR 0) s0) sf = SHA256.iv ∧
    CoreJet.eval .sha256Iv () = some (ofHash256 (state_at (r (.GPR 0) s0) sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 0) s0, 32)] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_sha_256_iv, -h_run]
  sym_n 21
  have hiv : state_at (r (.GPR 0#5) s0) s21 = SHA256.iv := by
    simp only [state_at, SHA256.iv, Hash256.mk.injEq]
    simp only [memory_rules] at *
    simp only [h_s21_memory_effects, h_s20_memory_effects, h_s19_memory_effects,
      h_s18_memory_effects, h_s17_memory_effects, h_s16_memory_effects, h_s15_memory_effects,
      h_s14_memory_effects, h_s13_memory_effects, h_s12_memory_effects, h_s11_memory_effects,
      h_s10_memory_effects, h_s9_memory_effects, h_s8_memory_effects, h_s7_memory_effects,
      h_s6_memory_effects, h_s5_memory_effects, h_s4_memory_effects, h_s3_memory_effects,
      h_s2_memory_effects, h_s1_memory_effects]
    sym_aggregate
    have rb := stp4_seq_readback s0.mem (r (.GPR 0#5) s0) h_out 1779033703#32 3144134277#32
      1013904242#32 2773480762#32 1359893119#32 2600822924#32 528734635#32 1541459225#32
    simp only [BitVec.reduceAppend] at rb
    exact rb
  refine ⟨hiv, by simp only [hiv, CoreJet.eval], ?_, ?_⟩
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate
  · intro n addr h_sep
    exact stp4_seq_frame s0.mem _ n addr
      (Memory.Region.separate'_of_pairwiseSeprate_of_mem_of_mem h_sep 0 1 (by decide) _ _ rfl rfl)
      _ _ _ _


/-! ## `r4s_jet_sha_256_block` -/

theorem block_at_eq (a : BitVec 64) (s : ArmState) :
    block_at a s = blockWords (hash_at a s) (hash_at (a + 32#64) s) := by
  simp only [block_at, hash_at, blockWords, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc,
    BitVec.reduceAdd]

/- Use the kernel-checked read-over-write rules for the saved return address. -/
attribute [-state_simp_rules] read_mem_bytes_of_write_mem_bytes_same
  Memory.read_bytes_write_bytes_same
attribute [-memory_rules] read_mem_bytes_of_write_mem_bytes_same
attribute [local state_simp_rules] read_mem_bytes_write_mem_bytes_self read_bytes_write_bytes_self

abbrev blockReturn := entry_r4s_jet_sha_256_block + 44#64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Save the link register, copy the midstate to the output and branch with link to the
proved compressor. The caller's 16-byte frame holds the saved return address. -/
theorem block_prologue (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_jet_sha_256_block)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hH : mem_separate' (r (.GPR 0#5) s0) 32 (r (.GPR 2#5) s0) 32)
    (hB : mem_separate' (r (.GPR 1#5) s0) 64 (r (.GPR 2#5) s0) 32)
    (hHF : mem_separate' (r (.GPR 0#5) s0) 32 (r (.GPR 31#5) s0 - 16#64) 16)
    (hBF : mem_separate' (r (.GPR 1#5) s0) 64 (r (.GPR 31#5) s0 - 16#64) 16)
    (hFO : mem_separate' (r (.GPR 31#5) s0 - 16#64) 16 (r (.GPR 2#5) s0) 32)
    (h_run : sf = run 11 s0) :
    r .PC sf = entry_r4s_sha256_compress ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    CheckSPAlignment sf ∧ r (.GPR 0#5) sf = r (.GPR 2#5) s0 ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 - 16#64 ∧ r (.GPR 30#5) sf = blockReturn ∧
    (∀ f, f ∉ [.GPR 0#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 30#5, .GPR 31#5, .PC] →
      r f sf = r f s0) ∧
    state_at (r (.GPR 2#5) s0) sf = state_at (r (.GPR 0#5) s0) s0 ∧
    hash_at (r (.GPR 1#5) s0) sf = hash_at (r (.GPR 1#5) s0) s0 ∧
    hash_at (r (.GPR 1#5) s0 + 32#64) sf = hash_at (r (.GPR 1#5) s0 + 32#64) s0 ∧
    read_mem_bytes 8 (r (.GPR 31#5) s0 - 16#64) sf = r (.GPR 30#5) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 2#5) s0) 32 →
      mem_separate' a n (r (.GPR 31#5) s0 - 16#64) 16 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_r4s_jet_sha_256_block] at h_s0_pc
  simp only [state_at, hash_at, be32_at, Hash256.mk.injEq, BitVec.add_assoc, BitVec.reduceAdd,
    blockReturn, entry_r4s_jet_sha_256_block, entry_r4s_sha256_compress]
  simp only [sub16] at hHF hBF hFO ⊢
  sym_n 11
  case h_s1_sp_aligned => exact sp_aligned_add h_s0_sp_aligned _ (by decide)
  refine ⟨?regs, ?state, ?left, ?right, ?saved, ?mem⟩
  case regs =>
    simp only [List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
      true_implies] at *
    sym_aggregate
  case mem =>
    intro n a hsep hframe
    simp only [memory_rules] at *
    simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, rdn_wr_sep_ab hframe, Nat.le_refl,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  all_goals simp only [memory_rules] at *
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [
    rdn_wr_sep hH, rdn_wr_sep_b hH, rdn_wr_disj hH.hb, rdn_wr_disj_a hH.hb,
    rdn_wr_sep_b hHF, rdn_wr_sep_ab hHF, rdn_wr_sep_a hFO, rdn_wr_sep_ab hFO,
    read_write_sep hB, read_write_sep_a hB, read_write_sep_b hB, read_write_sep_ab hB,
    read_write_sep_b hBF, read_write_sep_ab hBF, read_bytes_write_bytes_self,
    rd4_wr8_lo hH.hb, rd4_wr8_lo_a hH.hb, rd4_wr8_hi hH.hb, rd4_wr8_hi_a hH.hb,
    ldp_lo hH.ha, ldp_lo_a hH.ha, ldp_hi hH.ha, ldp_hi_a hH.ha,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLeDiff]

set_option maxHeartbeats 0 in
/-- Return status zero, pop the saved address and return to the original caller. -/
theorem block_epilogue (s0 sf : ArmState) (lr : BitVec 64) (h_s0_pc : r .PC s0 = blockReturn)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hsaved : read_mem_bytes 8 (r (.GPR 31#5) s0) s0 = lr)
    (h_run : sf = run 3 s0) :
    r .PC sf = lr ∧ r .ERR sf = .None ∧ r (.GPR 0#5) sf = 0#64 ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 16#64 ∧ r (.GPR 30#5) sf = lr ∧
    (∀ f, f ∉ [.GPR 0#5, .GPR 30#5, .GPR 31#5, .PC] → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [blockReturn, entry_r4s_jet_sha_256_block, BitVec.reduceAdd] at h_s0_pc
  simp only [memory_rules] at hsaved
  sym_n 3
  case h_s2_sp_aligned => exact sp_aligned_add h_s1_sp_aligned 16#64 (by decide)
  simp only [memory_rules, hsaved, true_and]
  simp only [List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
    true_implies] at *
  sym_aggregate

/-- The 176 bytes below the caller's stack pointer contain the 16-byte wrapper frame and
the compressor's 160-byte frame. Both inputs must survive the link-register spill. -/
structure BlockPre (s : ArmState) : Prop extends
    Entry text_program entry_r4s_jet_sha_256_block s where
  rodata_loaded : RodataLoaded s
  separate : Memory.Region.pairwiseSeparate
    [(r (.GPR 2) s, 32), (r (.GPR 1) s, 64), (r (.GPR 31) s - 176#64, 176),
     (text_base, text_size), (rodata_base, rodata_size)]
  h_out : mem_separate' (r (.GPR 0) s) 32 (r (.GPR 2) s) 32
  h_frame : mem_separate' (r (.GPR 0) s) 32 (r (.GPR 31) s - 176#64) 176

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `r4s_jet_sha_256_block` writes `Spec`'s `compress2x32` of the midstate and the block's
two big-endian halves to `*out`. The 3600 steps comprise 11 through the `bl`, 3586 from
`compress_machine_code_correct`, and 3 to return. -/
theorem r4s_jet_sha_256_block_correct (s0 sf : ArmState) (h_pre : BlockPre s0)
    (h_run : sf = run 3600 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = 0#64 ∧
    state_at (r (.GPR 2) s0) sf = SHA256.compress2x32 (state_at (r (.GPR 0) s0) s0)
      (hash_at (r (.GPR 1) s0) s0) (hash_at (r (.GPR 1) s0 + 32#64) s0) ∧
    CoreJet.eval .sha256Block (ofHash256 (state_at (r (.GPR 0) s0) s0),
        (ofHash256 (hash_at (r (.GPR 1) s0) s0), ofHash256 (hash_at (r (.GPR 1) s0 + 32#64) s0))) =
      some (ofHash256 (state_at (r (.GPR 2) s0) sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ (∀ f, f ∉ hash_clobbers → r f sf = r f s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 2) s0, 32), (r (.GPR 31) s0 - 176#64, 176)] (sf, s0) := by
  have hsplit : run 3600 s0 = run 3 (run 3586 (run 11 s0)) := by rw [← run_plus, ← run_plus]
  rw [hsplit] at h_run
  subst h_run
  obtain ⟨⟨hpc, hprog, hspa, herr⟩, hrod, hsep, hHO, hHF⟩ := h_pre
  simp only [BitVec.ofNat_eq_ofNat] at hsep hHO hHF ⊢
  have hOB : mem_separate' (r (.GPR 2#5) s0) 32 (r (.GPR 1#5) s0) 64 := hsep.get 0 1
  have hOS : mem_separate' (r (.GPR 2#5) s0) 32 (r (.GPR 31#5) s0 - 176#64) 176 := hsep.get 0 2
  have hBS : mem_separate' (r (.GPR 1#5) s0) 64 (r (.GPR 31#5) s0 - 176#64) 176 := hsep.get 1 2
  have hOR : mem_separate' (r (.GPR 2#5) s0) 32 rodata_base rodata_size := hsep.get 0 4
  have hSt : mem_separate' (r (.GPR 31#5) s0 - 176#64) 176 text_base text_size := hsep.get 2 3
  have hSr : mem_separate' (r (.GPR 31#5) s0 - 176#64) 176 rodata_base rodata_size := hsep.get 2 4
  simp only [text_base, text_size, rodata_base, rodata_size] at hOR hSt hSr
  obtain ⟨h1pc, h1err, h1prog, h1spa, h1x0, h1sp, h1lr, h1regs, h1state, h1left, h1right,
      h1saved, h1mem⟩ :=
    block_prologue s0 (run 11 s0) hpc hprog herr hspa hHO (by mem_omega with [hOB])
      (by mem_omega with [hHF]) (by mem_omega with [hBS]) (by mem_omega with [hOS]) rfl
  generalize run 11 s0 = s1 at *
  have h1x1 : r (.GPR 1#5) s1 = r (.GPR 1#5) s0 := h1regs _ (by decide)
  have hcpre : CompressPre s1 := by
    refine ⟨⟨h1pc, h1prog, h1spa, h1err⟩, ?_, ?_⟩
    · intro i hi
      simp only [rodata_size, rodata_base] at hi ⊢
      rw [h1mem 1 _ (by mem_omega with [hOR]) (by mem_omega with [hSr])]
      exact hrod i hi
    · simp only [BitVec.ofNat_eq_ofNat, h1x0, h1x1, h1sp]
      apply pairwiseSeparate_five
      · exact hOB
      · dsimp only; mem_omega with [hOS]
      · exact hsep.get 0 3
      · exact hOR
      · dsimp only; mem_omega with [hBS]
      · exact hsep.get 1 3
      · exact hsep.get 1 4
      · simp only [text_base, text_size]; mem_omega with [hSt]
      · simp only [rodata_base, rodata_size]; mem_omega with [hSr]
      · exact hsep.get 3 4
  have hc := compress_machine_code_correct s1 (run 3586 s1) hcpre rfl
  have hcprog := compress_program_preserved s1 hcpre
  simp only [BitVec.ofNat_eq_ofNat, h1x0, h1x1, h1sp, h1state, block_at_eq, h1left, h1right] at hc
  obtain ⟨hc_err, hc_state, -, hc_pc, hc_regs, hc_mem⟩ := hc
  generalize run 3586 s1 = s2 at hc_err hc_state hc_pc hc_regs hc_mem hcprog ⊢
  have h2sp : r (.GPR 31#5) s2 = r (.GPR 31#5) s0 - 16#64 := (hc_regs _ (by decide)).trans h1sp
  have h2saved : read_mem_bytes 8 (r (.GPR 31#5) s2) s2 = r (.GPR 30#5) s0 := by
    rw [h2sp, hc_mem _ _ (by
      apply pairwiseSeparate_three <;> dsimp only <;> mem_omega with [hOS])]
    exact h1saved
  obtain ⟨hpc3, herr3, hret, hsp3, hlr3, hregs3, hmem3⟩ :=
    block_epilogue s2 _ _ (hc_pc.trans h1lr) hcprog hc_err
      (sp_aligned_of_sp (hc_regs _ (by decide)) h1spa) h2saved rfl
  rw [← compress2x32_eq] at hc_state
  rw [h2sp, BitVec.sub_add_cancel] at hsp3
  rw [state_at_of_mem_eq hmem3, hc_state]
  refine ⟨herr3, hret, rfl, ?_, hpc3, ?_, ?_⟩
  · simp only [CoreJet.eval, toHash256_ofHash256]
  · intro f hf
    by_cases hs : f ∈ [StateField.GPR 30#5, .GPR 31#5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hlr3
      · exact hsp3
    have hf' : f ∉ hash_clobbers ++ [.GPR 30#5, .GPR 31#5] :=
      fun h => (List.mem_append.1 h).elim hf hs
    rw [hregs3 f (not_mem_of_subset (by decide) hf'), hc_regs f (not_mem_of_subset (by decide) hf'),
      h1regs f (not_mem_of_subset (by decide) hf')]
  · intro n a hs
    have ha0 : mem_separate' a n (r (.GPR 2#5) s0) 32 := hs.get 0 1
    have ha1 : mem_separate' a n (r (.GPR 31#5) s0 - 176#64) 176 := hs.get 0 2
    rw [read_mem_bytes_of_mem_eq hmem3, hc_mem n a (by
      apply pairwiseSeparate_three <;> dsimp only <;> mem_omega with [hOS, ha0, ha1]),
      h1mem n a ha0 (by mem_omega with [ha1])]

/-! ## Non-vacuity -/

/-- The witness registers: `x0`–`x3` as given, `sp = 0x300000000` (the stack below it),
return address `x30 = 0x100000`, `pc = entry`. -/
def argsRegs (program : Program) (entry a0 a1 a2 a3 : BitVec 64) : ArmState :=
  w (.GPR 30#5) 0x100000#64 <| w (.GPR 31#5) 0x300000000#64 <| w (.GPR 3#5) a3 <|
    w (.GPR 2#5) a2 <| w (.GPR 1#5) a1 <| w (.GPR 0#5) a0 <| entryState program entry

/-- An entry state of `program` at `entry` with any arguments `x0`–`x3` and any memory. -/
theorem args_witness (program : Program) (entry a0 a1 a2 a3 : BitVec 64) (m : Memory) :
    ∃ s0 : ArmState, Entry program entry s0 ∧
      r (.GPR 0) s0 = a0 ∧ r (.GPR 1) s0 = a1 ∧ r (.GPR 2) s0 = a2 ∧ r (.GPR 3) s0 = a3 ∧
      r (.GPR 31) s0 = 0x300000000#64 ∧ ∀ n a, read_mem_bytes n a s0 = Memory.read_bytes n a m := by
  obtain ⟨s0, hs0⟩ : ∃ s : ArmState, s = { argsRegs program entry a0 a1 a2 a3 with mem := m } :=
    ⟨_, rfl⟩
  have hr : ∀ f, r f s0 = r f (argsRegs program entry a0 a1 a2 a3) := by
    intro f; subst hs0; cases f <;> with_unfolding_all rfl
  refine ⟨s0, ⟨?pc, ?program, ?sp, ?err⟩, (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    fun n a => by subst hs0; simp only [memory_rules]⟩
  case pc => exact (hr .PC).trans (by with_unfolding_all rfl)
  case program => subst hs0; simp [argsRegs, entryState, state_simp_rules, set_program]
  case sp =>
    have sp' : r (.GPR 31#5) s0 = 0x300000000#64 := (hr _).trans (by with_unfolding_all rfl)
    simp only [CheckSPAlignment, Aligned, read_gpr, sp']
    decide
  case err => exact (hr .ERR).trans (by with_unfolding_all rfl)

/-- The jets' preconditions hold for all arguments `w0`, `w1`, `w2`. -/
theorem words_witness (program : Program) (entry : BitVec 64) (x y z : BitVec 32) :
    ∃ s0 : ArmState, Entry program entry s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧ w32 2 s0 = z := by
  obtain ⟨s0, he, h0, h1, h2, -, -, -⟩ :=
    args_witness program entry (setWidth 64 x) (setWidth 64 y) (setWidth 64 z) 0#64 fun _ => 0#8
  exact ⟨s0, he, by rw [w32, h0, sw32_sw64], by rw [w32, h1, sw32_sw64],
    by rw [w32, h2, sw32_sw64]⟩

theorem r4s_jet_verify_pre_satisfiable (x : BitVec 32) :
    ∃ s0, Entry jet_verify_program entry_r4s_jet_verify s0 ∧ w32 0 s0 = x := by
  obtain ⟨s0, he, h0, -, -⟩ := words_witness jet_verify_program entry_r4s_jet_verify x 0#32 0#32
  exact ⟨s0, he, h0⟩

theorem r4s_jet_add_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_add_32_program entry_r4s_jet_add_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y := by
  obtain ⟨s0, he, h0, h1, -⟩ := words_witness jet_add_32_program entry_r4s_jet_add_32 x y 0#32
  exact ⟨s0, he, h0, h1⟩

theorem r4s_jet_eq_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_eq_32_program entry_r4s_jet_eq_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y := by
  obtain ⟨s0, he, h0, h1, -⟩ := words_witness jet_eq_32_program entry_r4s_jet_eq_32 x y 0#32
  exact ⟨s0, he, h0, h1⟩

theorem r4s_jet_and_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_and_32_program entry_r4s_jet_and_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y := by
  obtain ⟨s0, he, h0, h1, -⟩ := words_witness jet_and_32_program entry_r4s_jet_and_32 x y 0#32
  exact ⟨s0, he, h0, h1⟩

theorem r4s_jet_or_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_or_32_program entry_r4s_jet_or_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y := by
  obtain ⟨s0, he, h0, h1, -⟩ := words_witness jet_or_32_program entry_r4s_jet_or_32 x y 0#32
  exact ⟨s0, he, h0, h1⟩

theorem r4s_jet_xor_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_xor_32_program entry_r4s_jet_xor_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y := by
  obtain ⟨s0, he, h0, h1, -⟩ := words_witness jet_xor_32_program entry_r4s_jet_xor_32 x y 0#32
  exact ⟨s0, he, h0, h1⟩

theorem r4s_jet_full_add_32_pre_satisfiable (x y z : BitVec 32) :
    ∃ s0, Entry jet_full_add_32_program entry_r4s_jet_full_add_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧
      w32 2 s0 = z :=
  words_witness jet_full_add_32_program entry_r4s_jet_full_add_32 x y z

theorem r4s_jet_ch_32_pre_satisfiable (x y z : BitVec 32) :
    ∃ s0, Entry jet_ch_32_program entry_r4s_jet_ch_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧
      w32 2 s0 = z :=
  words_witness jet_ch_32_program entry_r4s_jet_ch_32 x y z

theorem r4s_jet_maj_32_pre_satisfiable (x y z : BitVec 32) :
    ∃ s0, Entry jet_maj_32_program entry_r4s_jet_maj_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧
      w32 2 s0 = z :=
  words_witness jet_maj_32_program entry_r4s_jet_maj_32 x y z

theorem r4s_jet_sha_256_iv_pre_satisfiable (out : BitVec 64) (h : out.toNat + 32 ≤ 2 ^ 64) :
    ∃ s0, Entry jet_sha_256_iv_program entry_r4s_jet_sha_256_iv s0 ∧ r (.GPR 0) s0 = out ∧
      mem_legal' (r (.GPR 0) s0) 32 := by
  obtain ⟨s0, he, h0, -⟩ :=
    args_witness jet_sha_256_iv_program entry_r4s_jet_sha_256_iv out 0#64 0#64 0#64 fun _ => 0#8
  exact ⟨s0, he, h0, by rw [h0]; exact h⟩

/-- `r4s_jet_sha_256_block`'s precondition holds for every midstate and block: `*h` at
`0x30000`, the block's halves at `0x30020` and `0x30040`, `*out` at `0x30060`, `sp = 0x50000`. -/
theorem r4s_jet_sha_256_block_pre_satisfiable (H L R : Hash256) : ∃ s0 : ArmState,
    BlockPre s0 ∧ state_at (r (.GPR 0) s0) s0 = H ∧ hash_at (r (.GPR 1) s0) s0 = L ∧
      hash_at (r (.GPR 1) s0 + 32#64) s0 = R := by
  obtain ⟨s0, ⟨hpc, hprog, hspa, herr⟩, hrod, x0, x1, -, -, -, -, sp, -, -, s0h, h1, h2, -, -⟩ :=
    hashes_witness entry_r4s_jet_sha_256_block true fun k => [H, L, R].getD k Hash256.zero
  let s1 := w (.GPR 2#5) 0x30060#64 s0
  have hmem : ∀ n a, read_mem_bytes n a s1 = read_mem_bytes n a s0 := fun n a => by
    simp only [s1, read_mem_bytes_of_w]
  have hr : ∀ i : BitVec 5, i ≠ 2#5 → r (.GPR i) s1 = r (.GPR i) s0 := fun i hi =>
    r_of_w_different fun h => hi (StateField.GPR.inj h)
  have y0 : r (.GPR 0#5) s1 = 0x30000#64 := (hr _ (by decide)).trans x0
  have y1 : r (.GPR 1#5) s1 = 0x30020#64 := (hr _ (by decide)).trans x1
  have y2 : r (.GPR 2#5) s1 = 0x30060#64 := by simp only [s1, r_of_w_same]
  have ysp : r (.GPR 31#5) s1 = 0x50000#64 := (hr _ (by decide)).trans sp
  refine ⟨s1, ⟨⟨?_, ?_, ?_, ?_⟩, fun i hi => (hmem 1 _).trans (hrod i hi), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (r_of_w_different (by simp)).trans hpc
  · simp only [s1, w_program, hprog]
  · simp only [CheckSPAlignment, Aligned, read_gpr, ysp]
    decide
  · exact (r_of_w_different (by simp)).trans herr
  · simp only [BitVec.ofNat_eq_ofNat, y1, y2, ysp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [BitVec.ofNat_eq_ofNat, y0, y2]
    simp [mem_separate'.iff_omega]
  · simp only [BitVec.ofNat_eq_ofNat, y0, ysp]
    simp [mem_separate'.iff_omega]
  · simp only [BitVec.ofNat_eq_ofNat, y0, state_at, hmem]
    exact s0h rfl
  · simp only [BitVec.ofNat_eq_ofNat, y1, hash_at, be32_at, hmem]
    exact h1
  · simp only [BitVec.ofNat_eq_ofNat, y1, hash_at, be32_at, hmem, BitVec.reduceAdd]
    exact h2

end SimplicityBin.CoreJets
