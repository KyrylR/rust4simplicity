import SimplicityCore.Spec.SHA256
import SimplicityBin.Abi
import SimplicityBin.Program.Sha256

/-! # `r4s_sha256_{ch,maj,bsig0,bsig1,ssig0,ssig1}`

The linked machine code of the six SHA-256 leaf primitives returns the
corresponding `Spec.SHA256` word in `x0` (zero-extended), returns to `x30`,
clobbers only its scratch GPRs, and leaves memory untouched. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

theorem ch_orr (e f g : BitVec 32) : g &&& ~~~e ||| f &&& e = SHA256.ch e f g := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [SHA256.ch, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_not]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> simp

theorem maj32 (a b c : BitVec 32) : (c ^^^ b) &&& a ^^^ c &&& b = SHA256.maj a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [SHA256.maj, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem ch_bits (x y z : BitVec 32) :
    setWidth 64 z &&& setWidth 64 (~~~x) ||| setWidth 64 y &&& setWidth 64 x =
      setWidth 64 (SHA256.ch x y z) := by
  rw [← ch_orr, BitVec.setWidth_or, BitVec.setWidth_and, BitVec.setWidth_and]

theorem maj_bits (x y z : BitVec 32) :
    (setWidth 64 z ^^^ setWidth 64 y) &&& setWidth 64 x ^^^ setWidth 64 z &&& setWidth 64 y =
      setWidth 64 (SHA256.maj x y z) := by
  rw [← maj32, BitVec.setWidth_xor, BitVec.setWidth_and, BitVec.setWidth_and, BitVec.setWidth_xor]

/-- `ROR (immediate)` is `EXTR` with both source registers equal. -/
theorem extr_self_eq_rotateRight (x : BitVec 32) (n : Nat) (h : n < 32) :
    extractLsb' n 32 (x ++ x) = x.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_rotateRight,
    Nat.mod_eq_of_lt h, hi, decide_true, Bool.true_and]
  by_cases h1 : n + i < 32
  · simp [h1, show i < 32 - n by omega]
  · simp only [h1, show ¬ i < 32 - n by omega, ite_false]
    congr 1; omega

theorem bsig0_32 (a : BitVec 32) :
    extractLsb' 2 32 (a ++ a) ^^^ a.rotateRight 13 ^^^ a.rotateRight 22 = SHA256.bsig0 a := by
  simp only [SHA256.bsig0, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 2 < 32)]

theorem bsig1_32 (e : BitVec 32) :
    extractLsb' 6 32 (e ++ e) ^^^ e.rotateRight 11 ^^^ e.rotateRight 25 = SHA256.bsig1 e := by
  simp only [SHA256.bsig1, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 6 < 32)]

theorem ssig0_32 (x : BitVec 32) :
    extractLsb' 7 32 (x ++ x) ^^^ x.rotateRight 18 ^^^ x.ushiftRight 3 = SHA256.ssig0 x := by
  simp only [SHA256.ssig0, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 7 < 32)]; rfl

theorem ssig1_32 (x : BitVec 32) :
    extractLsb' 17 32 (x ++ x) ^^^ x.rotateRight 19 ^^^ x.ushiftRight 10 = SHA256.ssig1 x := by
  simp only [SHA256.ssig1, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 17 < 32)]; rfl

local macro "prove_leaf " he:ident hr:ident e:ident n:num tac:tactic : tactic => `(tactic| (
  step_leaf $he $hr $e $n
  refine ⟨?value, ?regs⟩
  case value => $tac:tactic
  case regs => sym_regs))

theorem ch_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry ch_program entry_r4s_sha256_ch s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.ch (w32 0 s0) (w32 1 s0) (w32 2 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_leaf h_entry h_run entry_r4s_sha256_ch 4 (exact ch_bits _ _ _)

theorem maj_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry maj_program entry_r4s_sha256_maj s0) (h_run : sf = run 5 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.maj (w32 0 s0) (w32 1 s0) (w32 2 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_leaf h_entry h_run entry_r4s_sha256_maj 5 (exact maj_bits _ _ _)

theorem bsig0_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry bsig0_program entry_r4s_sha256_bsig0 s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (SHA256.bsig0 (w32 0 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_leaf h_entry h_run entry_r4s_sha256_bsig0 4 (rw [← bsig0_32, BitVec.setWidth_xor, BitVec.setWidth_xor])

theorem bsig1_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry bsig1_program entry_r4s_sha256_bsig1 s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (SHA256.bsig1 (w32 0 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_leaf h_entry h_run entry_r4s_sha256_bsig1 4 (rw [← bsig1_32, BitVec.setWidth_xor, BitVec.setWidth_xor])

theorem ssig0_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry ssig0_program entry_r4s_sha256_ssig0 s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (SHA256.ssig0 (w32 0 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_leaf h_entry h_run entry_r4s_sha256_ssig0 4 (rw [← ssig0_32, BitVec.setWidth_xor, BitVec.setWidth_xor])

theorem ssig1_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry ssig1_program entry_r4s_sha256_ssig1 s0) (h_run : sf = run 4 s0) :
    read_err sf = .None ∧ r (.GPR 0) sf = setWidth 64 (SHA256.ssig1 (w32 0 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧ REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  prove_leaf h_entry h_run entry_r4s_sha256_ssig1 4 (rw [← ssig1_32, BitVec.setWidth_xor, BitVec.setWidth_xor])

theorem ch_pre_satisfiable : ∃ s0, Entry ch_program entry_r4s_sha256_ch s0 := Entry.satisfiable _ _
theorem maj_pre_satisfiable : ∃ s0, Entry maj_program entry_r4s_sha256_maj s0 := Entry.satisfiable _ _
theorem bsig0_pre_satisfiable : ∃ s0, Entry bsig0_program entry_r4s_sha256_bsig0 s0 := Entry.satisfiable _ _
theorem bsig1_pre_satisfiable : ∃ s0, Entry bsig1_program entry_r4s_sha256_bsig1 s0 := Entry.satisfiable _ _
theorem ssig0_pre_satisfiable : ∃ s0, Entry ssig0_program entry_r4s_sha256_ssig0 s0 := Entry.satisfiable _ _
theorem ssig1_pre_satisfiable : ∃ s0, Entry ssig1_program entry_r4s_sha256_ssig1 s0 := Entry.satisfiable _ _

end SimplicityBin.SHA256
