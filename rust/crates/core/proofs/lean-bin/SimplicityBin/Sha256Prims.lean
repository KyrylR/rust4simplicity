import Arm.Syntax
import Tactics.Sym
import Tactics.Aggregate
import SimplicityCore.Spec.SHA256
import SimplicityBin.Abi
import SimplicityBin.Program.Sha256

/-! # `r4s_sha256_ch` and `r4s_sha256_maj`

The linked machine code of `simplicity_core::sha256::{ch, maj}` returns
`Spec`'s `SHA256.ch` / `SHA256.maj` of its `w0`–`w2` arguments in `x0`
(zero-extended), returns to `x30`, clobbers only `x0`, `x8`, `x9`, and leaves
memory untouched. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-! Kernel-checked bridges from the instructions LLVM selected to `Spec`. -/

theorem ch_bits (x y z : BitVec 32) :
    setWidth 64 z &&& setWidth 64 (~~~x) ||| setWidth 64 y &&& setWidth 64 x =
      setWidth 64 (SHA256.ch x y z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [SHA256.ch, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_not]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> simp

theorem maj_bits (x y z : BitVec 32) :
    (setWidth 64 z ^^^ setWidth 64 y) &&& setWidth 64 x ^^^ setWidth 64 z &&& setWidth 64 y =
      setWidth 64 (SHA256.maj x y z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [SHA256.maj, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> simp

/-- `r4s_sha256_ch` (at `entry_r4s_sha256_ch`) computes `Spec.SHA256.ch`. -/
theorem ch_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry ch_program entry_r4s_sha256_ch s0)
    (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.ch (w32 0 s0) (w32 1 s0) (w32 2 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_sha256_ch, -h_run]
  sym_n 4
  repeat' apply And.intro
  · exact ch_bits _ _ _
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

theorem ch_pre_satisfiable : ∃ s0, Entry ch_program entry_r4s_sha256_ch s0 :=
  Entry.satisfiable _ _

/-- `r4s_sha256_maj` (at `entry_r4s_sha256_maj`) computes `Spec.SHA256.maj`. -/
theorem maj_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry maj_program entry_r4s_sha256_maj s0)
    (h_run : sf = run 5 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.maj (w32 0 s0) (w32 1 s0) (w32 2 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .GPR 9, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_sha256_maj, -h_run]
  sym_n 5
  repeat' apply And.intro
  · exact maj_bits _ _ _
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

theorem maj_pre_satisfiable : ∃ s0, Entry maj_program entry_r4s_sha256_maj s0 :=
  Entry.satisfiable _ _

end SimplicityBin.SHA256
