import SimplicityBin.Merkle
import SimplicityBin.Types
import SimplicityCore.Spec.Jets.Core

/-! # The initial core jets

`bin-abi` exports one `extern "C"` forwarder per jet of `simplicity_core::jets::core`. Each
theorem runs the linked machine code from an AAPCS64 entry state and relates its result to
`Simplicity.CoreJet.eval`, with exact result register, full register/memory frame, and a
`_pre_satisfiable` witness for every precondition. -/

namespace SimplicityBin.CoreJets

open BitVec Simplicity Simplicity.CoreJet SimplicityBin.Program.Sha256 SimplicityBin.Types
  SimplicityBin.SHA256

/-! ## `Spec` values and instruction bridges -/

theorem read32_ofU32 (x : BitVec 32) : BitWidth.w32.read (ofU32 x) = x := (Ty.wordEquiv 5).right_inv x

theorem toHash256_ofHash256 (H : Hash256) : toHash256 (ofHash256 H) = H := by
  rw [toHash256, ofHash256, (Ty.wordEquiv 8).right_inv, Hash256.ofBitVec_toBitVec]

theorem toBit_ofBit (b : Bool) : toBit (ofBit b) = b := by cases b <;> rfl

def carryWord (c : Bool) (v : BitVec 32) : BitVec 64 := v ++ (if c then 1#32 else 0#32)

def carryWordSem (x : BitVec 64) : (Ty.prod (.word 0) (.word 5)).Sem :=
  (ofBit (extractLsb' 0 32 x != 0#32), ofU32 (extractLsb' 32 32 x))

private theorem carryWordSem_carryWord (c : Bool) (v : BitVec 32) :
    carryWordSem (carryWord c v) = (ofBit c, ofU32 v) := by
  cases c <;> simp only [carryWordSem, carryWord, extractLsb'_append_lo, extractLsb'_append_hi] <;> rfl

theorem awc32_c0 (x z : BitVec 32) :
    (AddWithCarry x z 0#1).snd.c = if 2 ^ 32 ≤ x.toNat + z.toNat then 1#1 else 0#1 := by
  simpa using awc_c x z 0#1

theorem adds_c (x y : BitVec 32) :
    (AddWithCarry x y 0#1).snd.c = 1#1 ↔ 2 ^ 32 ≤ x.toNat + y.toNat := by
  rw [awc32_c0]; split <;> rename_i h
  · simp only [h]
  · simp only [h, iff_false]; decide

theorem cmp_zero (v : BitVec 32) : (AddWithCarry v 4294967295#32 1#1).snd.z = 1#1 ↔ v = 0#32 := by
  rw [cmp_imm_eq v 4294967295#32 0 (by decide), ← BitVec.toNat_inj, BitVec.toNat_ofNat]

private theorem cmp_reg_eq (x y : BitVec 32) : (AddWithCarry x (~~~y) 1#1).snd.z = 1#1 ↔ x = y := by
  have hx := x.isLt; have hy := y.isLt
  rw [awc32_z, BitVec.toNat_not]; simp only [Nat.reducePow] at hx hy ⊢
  constructor
  · intro h; split at h
    · exact BitVec.eq_of_toNat_eq (by omega)
    · exact absurd h (by decide)
  · rintro rfl; split
    · rfl
    · omega

private theorem append_toNat (v b : BitVec 32) : (v ++ b).toNat = v.toNat * 2 ^ 32 + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem append_zero_add_one (v : BitVec 32) : v ++ 0#32 + 1#64 = v ++ 1#32 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, append_toNat, append_toNat]
  have := v.isLt; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this ⊢; omega

private theorem lsl32 (v : BitVec 32) :
    (setWidth 64 v).rotateRight 32 &&& 18446744069414584320#64 &&& 18446744073709551615#64 =
      v ++ 0#32 := by
  rw [mask_hi32, mask_all]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_and, getLsbD_rotateRight, getLsbD_shiftLeft, getLsbD_allOnes,
    getLsbD_append, getLsbD_setWidth, getLsbD_zero]
  by_cases h : i < 32
  · simp only [Nat.reduceMod, Nat.reduceSub, h, hi, decide_true, ite_true,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.not_true, getLsbD_of_ge v (32 + i) (by omega)]
  · simp only [Nat.reduceMod, Nat.reduceSub, h, show i - 32 < 64 by omega, hi, decide_true,
      decide_false, ite_false, Bool.true_and, Bool.and_true, Bool.not_false]

private theorem orr_lsl32 (lo hi : BitVec 32) : setWidth 64 lo ||| setWidth 64 hi <<< 32 = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [getLsbD_or, getLsbD_shiftLeft, getLsbD_append, getLsbD_setWidth]
  by_cases h : i < 32
  · simp only [h, hi', decide_true, ite_true, Bool.true_and, Bool.not_true,
      Bool.false_and, Bool.and_false, Bool.or_false]
  · simp only [h, show i - 32 < 64 by omega, hi', decide_true, decide_false, ite_false,
      Bool.true_and, Bool.not_false, getLsbD_of_ge lo i (by omega), Bool.false_or]

private theorem add32_bits (x y : BitVec 32) :
    (if ¬(AddWithCarry y x 0#1).snd.c = 1#1 then
      (setWidth 64 (y + x)).rotateRight 32 &&& 18446744069414584320#64 &&& 18446744073709551615#64
    else ((setWidth 64 (y + x)).rotateRight 32 &&& 18446744069414584320#64 &&&
      18446744073709551615#64) + 1#64) =
    carryWord (decide (2 ^ 32 ≤ x.toNat + y.toNat)) (x + y) := by
  simp only [lsl32, adds_c, BitVec.add_comm y x, Nat.add_comm y.toNat, carryWord]
  by_cases h : 2 ^ 32 ≤ x.toNat + y.toNat
  · simp only [h, not_true_eq_false, ite_false, decide_true, ite_true, append_zero_add_one]
  · simp only [h, not_false_eq_true, ite_true, decide_false, Bool.false_eq_true, ite_false]

private theorem full_add_parts (b : Bool) (x y : BitVec 32) :
    (if b then 1#32 else 0#32) + (y + x) ++
      (if ¬2 ^ 32 ≤ (if b then 1#32 else 0#32).toNat + (y + x).toNat then
        (if ¬2 ^ 32 ≤ y.toNat + x.toNat then 0#32 else 1#32) else 1#32) =
    x + y + (if b then 1#32 else 0#32) ++
      (if decide (2 ^ 32 ≤ x.toNat + y.toNat + if b then 1 else 0) = true then 1#32 else 0#32) := by
  have := x.isLt; have := y.isLt
  apply BitVec.eq_of_toNat_eq; rw [append_toNat, append_toNat]
  cases b <;>
  · simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.toNat_add, BitVec.toNat_ofNat] at *
    repeat' split
    all_goals simp only [BitVec.toNat_ofNat, decide_eq_true_eq, Nat.reducePow, Nat.reduceMod] at *; omega

private theorem cset_ne (c : BitVec 32) :
    (if (AddWithCarry c 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) =
      if (c != 0#32) = true then 1#32 else 0#32 := by
  simp only [cmp_zero]; by_cases h : c = 0#32 <;> simp [h]

private theorem full_add32_bits (c x y : BitVec 32) :
    setWidth 64 (if ¬(AddWithCarry (if (AddWithCarry c 4294967295#32 1#1).snd.z = 1#1 then 0#32
          else 1#32) (y + x) 0#1).snd.c = 1#1 then
        (if ¬(AddWithCarry y x 0#1).snd.c = 1#1 then 0#32 else 1#32) else 1#32) |||
      setWidth 64 ((if (AddWithCarry c 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) +
        (y + x)) <<< 32 =
    carryWord (decide (2 ^ 32 ≤ x.toNat + y.toNat + if c != 0#32 then 1 else 0))
      (x + y + if c != 0#32 then 1#32 else 0#32) := by
  rw [cset_ne]; simp only [adds_c, orr_lsl32, carryWord]; exact full_add_parts _ x y

private theorem eq32_bits (x y : BitVec 32) :
    setWidth 64 (if ¬(AddWithCarry x (~~~y) 1#1).snd.z = 1#1 then 0#32 else 1#32) =
      if x = y then 1#64 else 0#64 := by
  simp only [cmp_reg_eq]; by_cases h : x = y <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> rfl

private theorem verify_bits (x : BitVec 32) :
    setWidth 64 (if (AddWithCarry x 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) =
      if x = 0#32 then 0#64 else 1#64 := by
  simp only [cmp_zero]; by_cases h : x = 0#32 <;> simp only [h, ite_true, ite_false] <;> rfl

private theorem eq32_eval (x y : BitVec 32) :
    CoreJet.eval .eq32 (ofU32 x, ofU32 y) =
      some (ofBit ((if ¬(AddWithCarry x (~~~y) 1#1).snd.z = 1#1 then 0#32 else 1#32) != 0#32)) := by
  simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, cmp_reg_eq]
  change some (ofBit (x == y)) = some (ofBit ((if ¬x = y then 0#32 else 1#32) != 0#32))
  by_cases h : x = y
  · simp [h]
  · simp [h, show (x == y) = false by simpa using h]

private theorem verify_eval (x : BitVec 32) :
    CoreJet.eval .verify (ofBit (x != 0#32)) =
      if (if (AddWithCarry x 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) = 0#32 then none
      else some () := by
  simp only [cmp_zero]
  by_cases h : x = 0#32
  · simp [h]; rfl
  · simp [h, show (x != 0#32) = true by simpa using h]; rfl

private theorem add32_eval (x y : BitVec 32) :
    CoreJet.eval .add32 (ofU32 x, ofU32 y) =
      some (carryWordSem (carryWord (decide (2 ^ 32 ≤ x.toNat + y.toNat)) (x + y))) := by
  rw [carryWordSem_carryWord]
  simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, WordJet.sum, WordWidth.bit,
    read32_ofU32, Bool.toNat_false, Nat.add_zero]
  exact congrArg (fun v => some (ofBit (decide (2 ^ 32 ≤ x.toNat + y.toNat)), ofU32 v))
    (BitVec.add_zero (x + y))

private theorem full_add32_eval (c x y : BitVec 32) :
    CoreJet.eval .fullAdd32 (ofBit (c != 0#32), (ofU32 x, ofU32 y)) =
      some (carryWordSem (carryWord (decide (2 ^ 32 ≤ x.toNat + y.toNat + if c != 0#32 then 1 else 0))
        (x + y + if c != 0#32 then 1#32 else 0#32))) := by
  rw [carryWordSem_carryWord]
  simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, WordJet.sum, WordWidth.bit,
    read32_ofU32, toBit_ofBit]
  cases (c != 0#32) <;> rfl

/-! ## The word jets -/

set_option hygiene false in
local macro "prove_word_jet " e:ident n:num t1:tactic "|" t2:tactic : tactic => `(tactic| (
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  unfold $e at h_s0_pc
  simp_all only [state_simp_rules, -h_run]
  sym_n $n:num
  repeat' apply And.intro
  · skip; $t1
  · skip; $t2
  · sym_regs))

theorem r4s_jet_and_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_and_32_program entry_r4s_jet_and_32 s0) (h_run : sf = run 2 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (w32 0 s0 &&& w32 1 s0) ∧
    CoreJet.eval .and32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_word_jet entry_r4s_jet_and_32 2 (exact BitVec.and_comm _ _) |
    (simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, BitVec.and_comm]; rfl)

theorem r4s_jet_or_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_or_32_program entry_r4s_jet_or_32 s0) (h_run : sf = run 2 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (w32 0 s0 ||| w32 1 s0) ∧
    CoreJet.eval .or32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_word_jet entry_r4s_jet_or_32 2 (exact BitVec.or_comm _ _) |
    (simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, BitVec.or_comm]; rfl)

theorem r4s_jet_xor_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_xor_32_program entry_r4s_jet_xor_32 s0) (h_run : sf = run 2 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (w32 0 s0 ^^^ w32 1 s0) ∧
    CoreJet.eval .xor32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_word_jet entry_r4s_jet_xor_32 2 (exact BitVec.xor_comm _ _) |
    (simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, BitVec.xor_comm]; rfl)

theorem r4s_jet_ch_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_ch_32_program entry_r4s_jet_ch_32 s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (SHA256.ch (w32 0 s0) (w32 1 s0) (w32 2 s0)) ∧
    CoreJet.eval .ch32 (ofU32 (w32 0 s0), (ofU32 (w32 1 s0), ofU32 (w32 2 s0))) = some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_word_jet entry_r4s_jet_ch_32 4
    (exact ch_bits _ _ _) |
    (simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, ch_orr]; rfl)

theorem r4s_jet_maj_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_maj_32_program entry_r4s_jet_maj_32 s0) (h_run : sf = run 5 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (SHA256.maj (w32 0 s0) (w32 1 s0) (w32 2 s0)) ∧
    CoreJet.eval .maj32 (ofU32 (w32 0 s0), (ofU32 (w32 1 s0), ofU32 (w32 2 s0))) = some (ofU32 (w32 0 sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_word_jet entry_r4s_jet_maj_32 5
    (exact maj_bits _ _ _) |
    (simp only [CoreJet.eval, Inputs.unpack, WordJet.eval, read32_ofU32, SimplicityBin.SHA256.maj32]; rfl)

theorem r4s_jet_eq_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_eq_32_program entry_r4s_jet_eq_32 s0) (h_run : sf = run 3 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = (if w32 0 s0 = w32 1 s0 then 1#64 else 0#64) ∧
    CoreJet.eval .eq32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (ofBit (w32 0 sf != 0#32)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_word_jet entry_r4s_jet_eq_32 3 (exact eq32_bits _ _) | (exact eq32_eval _ _)

theorem r4s_jet_verify_correct (s0 sf : ArmState)
    (h_entry : Entry jet_verify_program entry_r4s_jet_verify s0) (h_run : sf = run 3 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = (if w32 0 s0 = 0#32 then 0#64 else 1#64) ∧
    CoreJet.eval .verify (ofBit (w32 0 s0 != 0#32)) = (if w32 0 sf = 0#32 then none else some ()) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_word_jet entry_r4s_jet_verify 3 (exact verify_bits _) | (exact verify_eval _)

theorem r4s_jet_add_32_correct (s0 sf : ArmState)
    (h_entry : Entry jet_add_32_program entry_r4s_jet_add_32 s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = carryWord (decide (2 ^ 32 ≤ (w32 0 s0).toNat + (w32 1 s0).toNat)) (w32 0 s0 + w32 1 s0) ∧
    CoreJet.eval .add32 (ofU32 (w32 0 s0), ofU32 (w32 1 s0)) = some (carryWordSem (r (.GPR 0) sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_word_jet entry_r4s_jet_add_32 4 (exact add32_bits _ _) | (rw [add32_bits]; exact add32_eval _ _)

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
  prove_word_jet entry_r4s_jet_full_add_32 8
    (rw [full_add32_bits]; simp only [bne_iff_ne, ne_eq, Nat.reducePow]) |
    (rw [full_add32_bits]; exact full_add32_eval _ _ _)

/-! ## `r4s_jet_sha_256_iv` and `r4s_jet_sha_256_block` -/

abbrev stp4_seq_frame := @SimplicityBin.stp4_seq_frame
abbrev args_witness := @SimplicityBin.args_witness

set_option maxHeartbeats 0 in
theorem r4s_jet_sha_256_iv_correct (s0 sf : ArmState)
    (h_entry : Entry jet_sha_256_iv_program entry_r4s_jet_sha_256_iv s0)
    (h_out : mem_legal' (r (.GPR 0) s0) 32) (h_run : sf = run 21 s0) :
    read_err sf = .None ∧ state_at (r (.GPR 0) s0) sf = SHA256.iv ∧
    CoreJet.eval .sha256Iv () = some (ofHash256 (state_at (r (.GPR 0) s0) sf)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 0) s0, 32)] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_jet_sha_256_iv, -h_run]
  suffices h : read_err sf = .None ∧ state_at (r (.GPR 0#5) s0) sf = SHA256.iv ∧
      read_pc sf = r (.GPR 30#5) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 8#5, .GPR 9#5, .PC] (sf, s0) ∧
      MEM_UNCHANGED_EXCEPT [(r (.GPR 0#5) s0, 32)] (sf, s0) by
    obtain ⟨he, hiv, hp, hr, hm⟩ := h
    exact ⟨he, hiv, by simp only [BitVec.ofNat_eq_ofNat, hiv, CoreJet.eval], hp, hr, hm⟩
  simp only [state_at, SHA256.iv, Hash256.mk.injEq, BitVec.ofNat_eq_ofNat] at h_out ⊢
  sym_n 21
  refine ⟨?iv, ?regs, ?mem⟩
  case regs => sym_regs
  case mem =>
    intro n addr h_sep
    have hs : mem_separate' addr n (r (.GPR 0#5) s0) 32 := h_sep.get 0 1
    exact stp4_seq_frame s0.mem _ n addr hs _ _ _ _
  case iv =>
    have rb := stp4_seq_readback s0.mem (r (.GPR 0#5) s0) h_out 1779033703#32 3144134277#32
      1013904242#32 2773480762#32 1359893119#32 2600822924#32 528734635#32 1541459225#32
    simp only [BitVec.reduceAppend] at rb; exact rb

private theorem block_at_eq (a : BitVec 64) (s : ArmState) :
    block_at a s = blockWords (hash_at a s) (hash_at (a + 32#64) s) := by
  simp only [block_at, hash_at, blockWords, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc,
    BitVec.reduceAdd]

attribute [-state_simp_rules] read_mem_bytes_of_write_mem_bytes_same Memory.read_bytes_write_bytes_same
attribute [-memory_rules] read_mem_bytes_of_write_mem_bytes_same
attribute [local state_simp_rules] read_mem_bytes_write_mem_bytes_self read_bytes_write_bytes_self

private abbrev blockReturn := entry_r4s_jet_sha_256_block + 44#64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_prologue (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_jet_sha_256_block)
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
    (∀ f, f ∉ [.GPR 0#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 30#5, .GPR 31#5, .PC] → r f sf = r f s0) ∧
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
  have hHa := hH.ha; have hHb := hH.hb
  sym_n 11
  case h_s1_sp_aligned => exact sp_aligned_add h_s0_sp_aligned _ (by decide)
  refine ⟨?regs, ?state, ?left, ?right, ?saved, ?mem⟩
  case regs => sym_regs
  case mem =>
    intro n a hsep hframe
    mem_simp [rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, rdn_wr_sep_ab hframe, Nat.le_refl]
  all_goals
    mem_simp [rdn_wr_sep hH, rdn_wr_sep_b hH, rdn_wr_disj hHb, rdn_wr_disj_a hHb,
      rdn_wr_sep_b hHF, rdn_wr_sep_ab hHF, rdn_wr_sep_a hFO, rdn_wr_sep_ab hFO,
      read_write_sep hB, read_write_sep_a hB, read_write_sep_b hB, read_write_sep_ab hB,
      read_write_sep_b hBF, read_write_sep_ab hBF, read_bytes_write_bytes_self,
      rd4_wr8_lo hHb, rd4_wr8_lo_a hHb, rd4_wr8_hi hHb, rd4_wr8_hi_a hHb,
      ldp_lo hHa, ldp_lo_a hHa, ldp_hi hHa, ldp_hi_a hHa, BitVec.reduceAdd]

set_option maxHeartbeats 0 in
private theorem block_epilogue (s0 sf : ArmState) (lr : BitVec 64) (h_s0_pc : r .PC s0 = blockReturn)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0) (hsaved : read_mem_bytes 8 (r (.GPR 31#5) s0) s0 = lr)
    (h_run : sf = run 3 s0) :
    r .PC sf = lr ∧ r .ERR sf = .None ∧ r (.GPR 0#5) sf = 0#64 ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 16#64 ∧ r (.GPR 30#5) sf = lr ∧
    (∀ f, f ∉ [.GPR 0#5, .GPR 30#5, .GPR 31#5, .PC] → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [blockReturn, entry_r4s_jet_sha_256_block, BitVec.reduceAdd] at h_s0_pc
  simp only [memory_rules] at hsaved
  sym_n 3
  case h_s2_sp_aligned => exact sp_aligned_add h_s1_sp_aligned 16#64 (by decide)
  simp only [hsaved, true_and]; sym_regs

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
  rw [hsplit] at h_run; subst h_run
  obtain ⟨⟨hpc, hprog, hspa, herr⟩, hrod, hsep, hHO, hHF⟩ := h_pre
  simp only [BitVec.ofNat_eq_ofNat] at hsep hHO hHF ⊢
  have hOB : mem_separate' (r (.GPR 2#5) s0) 32 (r (.GPR 1#5) s0) 64 := hsep.get 0 1
  have hOS : mem_separate' (r (.GPR 2#5) s0) 32 (r (.GPR 31#5) s0 - 176#64) 176 := hsep.get 0 2
  have hBS : mem_separate' (r (.GPR 1#5) s0) 64 (r (.GPR 31#5) s0 - 176#64) 176 := hsep.get 1 2
  have hOR : mem_separate' (r (.GPR 2#5) s0) 32 rodata_base rodata_size := hsep.get 0 4
  have hSt : mem_separate' (r (.GPR 31#5) s0 - 176#64) 176 text_base text_size := hsep.get 2 3
  have hSr : mem_separate' (r (.GPR 31#5) s0 - 176#64) 176 rodata_base rodata_size := hsep.get 2 4
  simp only [text_base, text_size, rodata_base, rodata_size] at hOR hSt hSr
  obtain ⟨h1pc, h1err, h1prog, h1spa, h1x0, h1sp, h1lr, h1regs, h1state, h1left, h1right, h1saved, h1mem⟩ :=
    block_prologue s0 (run 11 s0) hpc hprog herr hspa hHO (by mem_omega with [hOB])
      (by mem_omega with [hHF]) (by mem_omega with [hBS]) (by mem_omega with [hOS]) rfl
  generalize run 11 s0 = s1 at *
  have h1x1 : r (.GPR 1#5) s1 = r (.GPR 1#5) s0 := h1regs _ (by decide)
  have hcpre : CompressPre s1 := by
    refine ⟨⟨h1pc, h1prog, h1spa, h1err⟩, fun i hi => ?_, ?_⟩
    · simp only [rodata_size, rodata_base] at hi ⊢
      rw [h1mem 1 _ (by mem_omega with [hOR]) (by mem_omega with [hSr])]; exact hrod i hi
    · simp only [BitVec.ofNat_eq_ofNat, h1x0, h1x1, h1sp]
      apply pairwiseSeparate_five <;> dsimp only
      all_goals
        first
        | exact hOB | exact hOR | exact hsep.get 0 3 | exact hsep.get 1 3
        | exact hsep.get 1 4 | exact hsep.get 3 4
        | ((try simp only [text_base, text_size, rodata_base, rodata_size]); mem_omega with [hOS, hBS, hSt, hSr])
  have hc := compress_machine_code_correct s1 (run 3586 s1) hcpre rfl
  have hcprog := compress_program_preserved s1 hcpre
  simp only [BitVec.ofNat_eq_ofNat, h1x0, h1x1, h1sp, h1state, block_at_eq, h1left, h1right] at hc
  obtain ⟨hc_err, hc_state, -, hc_pc, hc_regs, hc_mem⟩ := hc
  generalize run 3586 s1 = s2 at hc_err hc_state hc_pc hc_regs hc_mem hcprog ⊢
  have h2sp : r (.GPR 31#5) s2 = r (.GPR 31#5) s0 - 16#64 := (hc_regs _ (by decide)).trans h1sp
  have h2saved : read_mem_bytes 8 (r (.GPR 31#5) s2) s2 = r (.GPR 30#5) s0 := by
    rw [h2sp, hc_mem _ _ (by apply pairwiseSeparate_three <;> dsimp only <;> mem_omega with [hOS])]
    exact h1saved
  obtain ⟨hpc3, herr3, hret, hsp3, hlr3, hregs3, hmem3⟩ :=
    block_epilogue s2 _ _ (hc_pc.trans h1lr) hcprog hc_err
      (sp_aligned_of_sp (hc_regs _ (by decide)) h1spa) h2saved rfl
  rw [← compress2x32_eq] at hc_state
  rw [h2sp, BitVec.sub_add_cancel] at hsp3
  rw [state_at_of_mem_eq hmem3, hc_state]
  refine ⟨herr3, hret, rfl, by simp only [CoreJet.eval, toHash256_ofHash256], hpc3, ?_, ?_⟩
  · intro f hf
    by_cases hs : f ∈ [StateField.GPR 30#5, .GPR 31#5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> assumption
    · have hf' : f ∉ hash_clobbers ++ [.GPR 30#5, .GPR 31#5] := fun h => (List.mem_append.1 h).elim hf hs
      rw [hregs3 f (not_mem_of_subset (by decide) hf'), hc_regs f (not_mem_of_subset (by decide) hf'),
        h1regs f (not_mem_of_subset (by decide) hf')]
  · intro n a hs
    have ha0 : mem_separate' a n (r (.GPR 2#5) s0) 32 := hs.get 0 1
    have ha1 : mem_separate' a n (r (.GPR 31#5) s0 - 176#64) 176 := hs.get 0 2
    rw [read_mem_bytes_of_mem_eq hmem3,
      hc_mem n a (by apply pairwiseSeparate_three <;> dsimp only <;> mem_omega with [hOS, ha0, ha1]),
      h1mem n a ha0 (by mem_omega with [ha1])]

/-! ## Non-vacuity -/

theorem words_witness (program : Program) (entry : BitVec 64) (x y z : BitVec 32) :
    ∃ s0 : ArmState, Entry program entry s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧ w32 2 s0 = z := by
  obtain ⟨s0, he, h0, h1, h2, -, -, -⟩ :=
    args_witness program entry (setWidth 64 x) (setWidth 64 y) (setWidth 64 z) 0#64 fun _ => 0#8
  exact ⟨s0, he, by rw [w32, h0, sw32_sw64], by rw [w32, h1, sw32_sw64], by rw [w32, h2, sw32_sw64]⟩

private theorem words2_witness (program : Program) (entry : BitVec 64) (x y : BitVec 32) :
    ∃ s0, Entry program entry s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y := by
  obtain ⟨s0, he, h0, h1, -⟩ := words_witness program entry x y 0#32; exact ⟨s0, he, h0, h1⟩

theorem r4s_jet_verify_pre_satisfiable (x : BitVec 32) :
    ∃ s0, Entry jet_verify_program entry_r4s_jet_verify s0 ∧ w32 0 s0 = x := by
  obtain ⟨s0, he, h0, -, -⟩ := words_witness jet_verify_program entry_r4s_jet_verify x 0#32 0#32
  exact ⟨s0, he, h0⟩

theorem r4s_jet_add_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_add_32_program entry_r4s_jet_add_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y :=
  words2_witness jet_add_32_program entry_r4s_jet_add_32 x y

theorem r4s_jet_eq_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_eq_32_program entry_r4s_jet_eq_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y :=
  words2_witness jet_eq_32_program entry_r4s_jet_eq_32 x y

theorem r4s_jet_and_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_and_32_program entry_r4s_jet_and_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y :=
  words2_witness jet_and_32_program entry_r4s_jet_and_32 x y

theorem r4s_jet_or_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_or_32_program entry_r4s_jet_or_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y :=
  words2_witness jet_or_32_program entry_r4s_jet_or_32 x y

theorem r4s_jet_xor_32_pre_satisfiable (x y : BitVec 32) :
    ∃ s0, Entry jet_xor_32_program entry_r4s_jet_xor_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y :=
  words2_witness jet_xor_32_program entry_r4s_jet_xor_32 x y

theorem r4s_jet_full_add_32_pre_satisfiable (x y z : BitVec 32) :
    ∃ s0, Entry jet_full_add_32_program entry_r4s_jet_full_add_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧ w32 2 s0 = z :=
  words_witness jet_full_add_32_program entry_r4s_jet_full_add_32 x y z

theorem r4s_jet_ch_32_pre_satisfiable (x y z : BitVec 32) :
    ∃ s0, Entry jet_ch_32_program entry_r4s_jet_ch_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧ w32 2 s0 = z :=
  words_witness jet_ch_32_program entry_r4s_jet_ch_32 x y z

theorem r4s_jet_maj_32_pre_satisfiable (x y z : BitVec 32) :
    ∃ s0, Entry jet_maj_32_program entry_r4s_jet_maj_32 s0 ∧ w32 0 s0 = x ∧ w32 1 s0 = y ∧ w32 2 s0 = z :=
  words_witness jet_maj_32_program entry_r4s_jet_maj_32 x y z

theorem r4s_jet_sha_256_iv_pre_satisfiable (out : BitVec 64) (h : out.toNat + 32 ≤ 2 ^ 64) :
    ∃ s0, Entry jet_sha_256_iv_program entry_r4s_jet_sha_256_iv s0 ∧ r (.GPR 0) s0 = out ∧
      mem_legal' (r (.GPR 0) s0) 32 := by
  obtain ⟨s0, he, h0, -⟩ :=
    args_witness jet_sha_256_iv_program entry_r4s_jet_sha_256_iv out 0#64 0#64 0#64 fun _ => 0#8
  exact ⟨s0, he, h0, by rw [h0]; exact h⟩

theorem r4s_jet_sha_256_block_pre_satisfiable (H L R : Hash256) : ∃ s0 : ArmState,
    BlockPre s0 ∧ state_at (r (.GPR 0) s0) s0 = H ∧ hash_at (r (.GPR 1) s0) s0 = L ∧
      hash_at (r (.GPR 1) s0 + 32#64) s0 = R := by
  obtain ⟨s0, ⟨hpc, hprog, -, herr⟩, hrod, x0, x1, -, -, -, -, sp, -, -, s0h, h1, h2, -, -⟩ :=
    hashes_witness entry_r4s_jet_sha_256_block true fun k => [H, L, R].getD k Hash256.zero
  let s1 := w (.GPR 2#5) 0x30060#64 s0
  have hmem : ∀ n a, read_mem_bytes n a s1 = read_mem_bytes n a s0 := fun _ _ => by simp only [s1, read_mem_bytes_of_w]
  have hr : ∀ i : BitVec 5, i ≠ 2#5 → r (.GPR i) s1 = r (.GPR i) s0 := fun _ hi => r_of_w_different (hi <| StateField.GPR.inj ·)
  have y0 : r (.GPR 0#5) s1 = 0x30000#64 := (hr _ (by decide)).trans x0
  have y1 : r (.GPR 1#5) s1 = 0x30020#64 := (hr _ (by decide)).trans x1
  have y2 : r (.GPR 2#5) s1 = 0x30060#64 := by simp only [s1, r_of_w_same]
  have ysp : r (.GPR 31#5) s1 = 0x50000#64 := (hr _ (by decide)).trans sp
  refine ⟨s1, ⟨⟨(r_of_w_different (by simp)).trans hpc, by simp only [s1, w_program, hprog],
      by simp only [CheckSPAlignment, Aligned, read_gpr, ysp]; decide,
      (r_of_w_different (by simp)).trans herr⟩,
      fun i hi => (hmem 1 _).trans (hrod i hi),
      by simp only [BitVec.ofNat_eq_ofNat, y1, y2, ysp]
         simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
           text_base, text_size, rodata_base, rodata_size],
      by simp only [BitVec.ofNat_eq_ofNat, y0, y2]; simp [mem_separate'.iff_omega],
      by simp only [BitVec.ofNat_eq_ofNat, y0, ysp]; simp [mem_separate'.iff_omega]⟩,
    by simp only [BitVec.ofNat_eq_ofNat, y0, state_at, hmem]; exact s0h rfl,
    by simp only [BitVec.ofNat_eq_ofNat, y1, hash_at, be32_at, hmem]; exact h1,
    by simp only [BitVec.ofNat_eq_ofNat, y1, hash_at, be32_at, hmem, BitVec.reduceAdd]; exact h2⟩

end SimplicityBin.CoreJets
