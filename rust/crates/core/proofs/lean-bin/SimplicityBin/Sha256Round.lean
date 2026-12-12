import SimplicityBin.ByteMem
import SimplicityBin.Sha256Prims

/-! # `r4s_sha256_round`

`r4s_sha256_round(state: *const [u32; 8], k: u32, w: u32, out: *mut [u32; 8])`
reads `*state` with four `ldp`, computes one FIPS 180-4 round in registers, and
writes `*out` with four `stp`. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-- The `[u32; 8]` at `addr` (little-endian words, as `rustc` lays it out) as a `Hash256`. -/
def state_at (addr : BitVec 64) (s : ArmState) : Hash256 :=
  ⟨read_mem_bytes 4 addr s, read_mem_bytes 4 (addr + 4#64) s,
   read_mem_bytes 4 (addr + 8#64) s, read_mem_bytes 4 (addr + 12#64) s,
   read_mem_bytes 4 (addr + 16#64) s, read_mem_bytes 4 (addr + 20#64) s,
   read_mem_bytes 4 (addr + 24#64) s, read_mem_bytes 4 (addr + 28#64) s⟩

structure RoundEntry (s : ArmState) : Prop extends Entry round_program entry_r4s_sha256_round s where
  state_legal : mem_legal' (r (.GPR 0) s) 32
  out_legal : mem_legal' (r (.GPR 3) s) 32

/-- LLVM adds the two disjoint halves of `Ch` instead of xor-ing them. -/
theorem ch_add (e f g : BitVec 32) : (f &&& e) + (g &&& ~~~e) = SHA256.ch e f g := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · rw [BitVec.or_comm]; exact ch_orr e f g
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> simp

theorem bsig0_32 (a : BitVec 32) :
    extractLsb' 2 32 (a ++ a) ^^^ a.rotateRight 13 ^^^ a.rotateRight 22 = SHA256.bsig0 a := by
  simp only [SHA256.bsig0, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 2 < 32)]

theorem bsig1_32 (e : BitVec 32) :
    extractLsb' 6 32 (e ++ e) ^^^ e.rotateRight 11 ^^^ e.rotateRight 25 = SHA256.bsig1 e := by
  simp only [SHA256.bsig1, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 6 < 32)]

theorem round_machine_code_correct (s0 sf : ArmState)
    (h_entry : RoundEntry s0) (h_run : sf = run 29 s0) :
    read_err sf = .None ∧
    state_at (r (.GPR 3) s0) sf =
      SHA256.round (state_at (r (.GPR 0) s0) s0) (w32 1 s0) (w32 2 s0) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 1, .GPR 2, .GPR 8, .GPR 9, .GPR 10, .GPR 11,
      .GPR 12, .GPR 13, .GPR 14, .GPR 15, .GPR 16, .GPR 17, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 3) s0, 32)] (sf, s0) := by
  obtain ⟨⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩, h_state_legal, h_out_legal⟩ := h_entry
  simp_all only [state_simp_rules, entry_r4s_sha256_round, BitVec.ofNat_eq_ofNat, -h_run]
  simp only [state_at, SHA256.round, Hash256.mk.injEq]
  sym_n 29
  simp only [memory_rules] at *
  refine ⟨?out, ?regs, ?mem⟩
  case regs => sym_regs
  case mem =>
    intro n addr h_sep
    exact stp4_frame s0.mem _ n addr (h_sep.get 0 1) _ _ _ _
  case out =>
    mem_simp [ldp_lo h_state_legal, ldp_lo_a h_state_legal, ldp_hi h_state_legal, ldp_hi_a h_state_legal,
      BitVec.add_assoc, BitVec.reduceAdd]
    have rb := stp4_readback s0.mem (r (.GPR 3#5) s0) h_out_legal
    refine ⟨(rb ..).1.trans ?_, (rb ..).2.1.trans ?_, (rb ..).2.2.1.trans ?_,
      (rb ..).2.2.2.1.trans ?_, (rb ..).2.2.2.2.1.trans ?_, (rb ..).2.2.2.2.2.1.trans ?_,
      (rb ..).2.2.2.2.2.2.1.trans ?_, (rb ..).2.2.2.2.2.2.2.trans ?_⟩
    all_goals first
      | rfl
      | (simp only [maj32, bsig0_32, bsig1_32, ← ch_add]; ac_rfl)

theorem round_pre_satisfiable : ∃ s0, RoundEntry s0 ∧
    r (.GPR 0) s0 = 0x30000#64 ∧ r (.GPR 3) s0 = 0x40000#64 ∧
    r (.GPR 31) s0 = 0x50000#64 ∧ r (.GPR 30) s0 = 0x100000#64 ∧
    mem_separate' (r (.GPR 0) s0) 32 (r (.GPR 3) s0) 32 ∧
    mem_separate' (r (.GPR 0) s0) 32 text_base text_size ∧
    mem_separate' (r (.GPR 3) s0) 32 text_base text_size ∧
    mem_separate' (r (.GPR 0) s0) 32 rodata_base rodata_size ∧
    mem_separate' (r (.GPR 3) s0) 32 rodata_base rodata_size := by
  obtain ⟨s0, he, x0, -, -, x3, -, sp, x30, -⟩ :=
    args5_witness round_program entry_r4s_sha256_round 0x30000#64 0#64 0#64 0x40000#64 0#64
      0x50000#64 (by decide) fun _ => 0#8
  refine ⟨s0, ⟨he, ?_, ?_⟩, x0, x3, sp, x30, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [x0, x3, mem_separate'.iff_omega, mem_legal'.iff_omega, text_base, text_size,
    rodata_base, rodata_size]; decide

end SimplicityBin.SHA256
