import Arm.Exec
import Arm.Insts.Common

/-! # AAPCS64 entry conditions

What a caller of a `bin-abi` forwarder establishes before `bl`: the program is
loaded, `pc` is at the symbol's linked address, the model has no pending error,
and `sp` is 16-byte aligned. Arguments arrive in `x0`–`x7` (`wN` for `u32`),
the return address in `x30`. Every precondition comes with a non-vacuity
witness, so no correctness theorem holds merely because its hypotheses are
unsatisfiable. -/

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [entryState, state_simp_rules]
  · simp [entryState, state_simp_rules, set_program]
  · simp only [entryState, CheckSPAlignment, Aligned, state_simp_rules, minimal_theory]
    with_unfolding_all rfl
  · simp only [entryState, state_simp_rules, minimal_theory]
    with_unfolding_all rfl

theorem Entry.satisfiable (program : Program) (entry : BitVec 64) :
    ∃ s, Entry program entry s :=
  ⟨_, entryState_entry program entry⟩

end SimplicityBin
