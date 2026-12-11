import SimplicityBin.Sha256Prims

/-! # `r4s_sha256_{bsig0,bsig1,ssig0,ssig1}`

The linked machine code of `simplicity_core::sha256::{bsig0, bsig1, ssig0, ssig1}`
returns `Spec`'s Σ₀/Σ₁/σ₀/σ₁ of `w0` in `x0` (zero-extended), returns to `x30`,
clobbers only `x0` and `x8`, and leaves memory untouched. The first rotation of
each is `ror wD, wN, #imm`, i.e. `EXTR` with equal sources, which upstream LNSym
does not model; `patches/0001-lnsym-add-EXTR.patch` adds it. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-- `ROR (immediate)` is `EXTR` with both source registers equal. -/
theorem extr_self_eq_rotateRight (x : BitVec 32) (n : Nat) (h : n < 32) :
    extractLsb' n 32 (x ++ x) = x.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_rotateRight,
    Nat.mod_eq_of_lt h, hi, decide_true, Bool.true_and]
  by_cases h1 : n + i < 32
  · simp [h1, show i < 32 - n by omega]
  · simp only [h1, show ¬ i < 32 - n by omega, ite_false]
    congr 1; omega

/-- `r4s_sha256_bsig0` (at `entry_r4s_sha256_bsig0`) computes `Spec.SHA256.bsig0` (Σ₀). -/
theorem bsig0_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry bsig0_program entry_r4s_sha256_bsig0 s0)
    (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.bsig0 (w32 0 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_sha256_bsig0, -h_run]
  sym_n 4
  repeat' apply And.intro
  · simp only [SHA256.bsig0, SHA256.rotr, BitVec.setWidth_xor,
      extr_self_eq_rotateRight _ 2 (by decide)]
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

theorem bsig0_pre_satisfiable : ∃ s0, Entry bsig0_program entry_r4s_sha256_bsig0 s0 :=
  Entry.satisfiable _ _

/-- `r4s_sha256_bsig1` (at `entry_r4s_sha256_bsig1`) computes `Spec.SHA256.bsig1` (Σ₁). -/
theorem bsig1_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry bsig1_program entry_r4s_sha256_bsig1 s0)
    (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.bsig1 (w32 0 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_sha256_bsig1, -h_run]
  sym_n 4
  repeat' apply And.intro
  · simp only [SHA256.bsig1, SHA256.rotr, BitVec.setWidth_xor,
      extr_self_eq_rotateRight _ 6 (by decide)]
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

theorem bsig1_pre_satisfiable : ∃ s0, Entry bsig1_program entry_r4s_sha256_bsig1 s0 :=
  Entry.satisfiable _ _

/-- `r4s_sha256_ssig0` (at `entry_r4s_sha256_ssig0`) computes `Spec.SHA256.ssig0` (σ₀). -/
theorem ssig0_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry ssig0_program entry_r4s_sha256_ssig0 s0)
    (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.ssig0 (w32 0 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_sha256_ssig0, -h_run]
  sym_n 4
  repeat' apply And.intro
  · simp only [SHA256.ssig0, SHA256.rotr, BitVec.setWidth_xor,
      extr_self_eq_rotateRight _ 7 (by decide)]
    rfl
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

theorem ssig0_pre_satisfiable : ∃ s0, Entry ssig0_program entry_r4s_sha256_ssig0 s0 :=
  Entry.satisfiable _ _

/-- `r4s_sha256_ssig1` (at `entry_r4s_sha256_ssig1`) computes `Spec.SHA256.ssig1` (σ₁). -/
theorem ssig1_machine_code_correct (s0 sf : ArmState)
    (h_entry : Entry ssig1_program entry_r4s_sha256_ssig1 s0)
    (h_run : sf = run 4 s0) :
    read_err sf = .None ∧
    r (.GPR 0) sf = setWidth 64 (SHA256.ssig1 (w32 0 s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 8, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [] (sf, s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_sha256_ssig1, -h_run]
  sym_n 4
  repeat' apply And.intro
  · simp only [SHA256.ssig1, SHA256.rotr, BitVec.setWidth_xor,
      extr_self_eq_rotateRight _ 17 (by decide)]
    rfl
  · simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate

theorem ssig1_pre_satisfiable : ∃ s0, Entry ssig1_program entry_r4s_sha256_ssig1 s0 :=
  Entry.satisfiable _ _

end SimplicityBin.SHA256
