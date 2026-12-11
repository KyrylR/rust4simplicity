import Arm.Memory.SeparateAutomation
import SimplicityBin.MemLemmas
import SimplicityBin.Sha256Sigma

/-! # `r4s_sha256_round`

`r4s_sha256_round(state: *const [u32; 8], k: u32, w: u32, out: *mut [u32; 8])`
forwards to `simplicity_core::sha256::round`. Its 29 linked instructions read
`*state` with four `ldp`, compute one FIPS 180-4 round in registers (no stack,
no calls), and write `*out` with four `stp`. Every load precedes every store,
so the theorem needs no separation between `state` and `out`. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-- The `[u32; 8]` at `addr` (little-endian words, as `rustc` lays it out) as a `Hash256`. -/
def state_at (addr : BitVec 64) (s : ArmState) : Hash256 :=
  ⟨read_mem_bytes 4 addr s, read_mem_bytes 4 (addr + 4#64) s,
   read_mem_bytes 4 (addr + 8#64) s, read_mem_bytes 4 (addr + 12#64) s,
   read_mem_bytes 4 (addr + 16#64) s, read_mem_bytes 4 (addr + 20#64) s,
   read_mem_bytes 4 (addr + 24#64) s, read_mem_bytes 4 (addr + 28#64) s⟩

/-- Entry to `r4s_sha256_round`: `x0 = state` and `x3 = out` each address 32 bytes
that do not wrap around the 64-bit address space. -/
structure RoundEntry (s : ArmState) : Prop extends Entry round_program entry_r4s_sha256_round s where
  state_legal : mem_legal' (r (.GPR 0) s) 32
  out_legal : mem_legal' (r (.GPR 3) s) 32

/-! Kernel-checked bridges from the instructions LLVM selected to `Spec`. -/

theorem maj32 (a b c : BitVec 32) : (c ^^^ b) &&& a ^^^ c &&& b = SHA256.maj a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [SHA256.maj, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- LLVM adds the two disjoint halves of `Ch` instead of xor-ing them. -/
theorem ch_add (e f g : BitVec 32) : (f &&& e) + (g &&& ~~~e) = SHA256.ch e f g := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [SHA256.ch, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
      BitVec.getLsbD_not, hi]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> simp

theorem bsig0_32 (a : BitVec 32) :
    extractLsb' 2 32 (a ++ a) ^^^ a.rotateRight 13 ^^^ a.rotateRight 22 = SHA256.bsig0 a := by
  simp only [SHA256.bsig0, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 2 < 32)]

theorem bsig1_32 (e : BitVec 32) :
    extractLsb' 6 32 (e ++ e) ^^^ e.rotateRight 11 ^^^ e.rotateRight 25 = SHA256.bsig1 e := by
  simp only [SHA256.bsig1, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 6 < 32)]

/-- `r4s_sha256_round` (at `entry_r4s_sha256_round`) writes `Spec.SHA256.round (*state) k w` to `*out`,
returns to `x30`, clobbers only caller-saved `x0`–`x2` and `x8`–`x17`, keeps `sp`, the
platform register `x18` (`just bin-build` passes `-Z fixed-x18`), `x19`–`x30` and all
SIMD registers, and changes no memory outside `[out, out + 32)` (it uses no stack). -/
theorem round_machine_code_correct (s0 sf : ArmState)
    (h_entry : RoundEntry s0)
    (h_run : sf = run 29 s0) :
    read_err sf = .None ∧
    state_at (r (.GPR 3) s0) sf =
      SHA256.round (state_at (r (.GPR 0) s0) s0) (w32 1 s0) (w32 2 s0) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 1, .GPR 2, .GPR 8, .GPR 9, .GPR 10, .GPR 11,
      .GPR 12, .GPR 13, .GPR 14, .GPR 15, .GPR 16, .GPR 17, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 3) s0, 32)] (sf, s0) := by
  obtain ⟨⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩, h_state_legal, h_out_legal⟩ :=
    h_entry
  simp_all only [state_simp_rules, entry_r4s_sha256_round, -h_run]
  sym_n 29
  simp only [state_at, SHA256.round, Hash256.mk.injEq]
  simp only [memory_rules] at *
  simp only [h_s29_memory_effects, h_s28_memory_effects, h_s27_memory_effects, h_s26_memory_effects,
    h_s25_memory_effects, h_s24_memory_effects, h_s23_memory_effects, h_s22_memory_effects,
    h_s21_memory_effects, h_s20_memory_effects, h_s19_memory_effects, h_s18_memory_effects,
    h_s17_memory_effects, h_s16_memory_effects, h_s15_memory_effects, h_s14_memory_effects,
    h_s13_memory_effects, h_s12_memory_effects, h_s11_memory_effects, h_s10_memory_effects,
    h_s9_memory_effects, h_s8_memory_effects, h_s7_memory_effects, h_s6_memory_effects,
    h_s5_memory_effects, h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects,
    h_s1_memory_effects]
  sym_aggregate
  simp only [h_s8_memory_effects, h_s7_memory_effects, h_s6_memory_effects, h_s5_memory_effects,
    h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects, h_s1_memory_effects]
  have l0 : mem_legal' (r (StateField.GPR 0#5) s0) 8 := by mem_omega
  have l8 : mem_legal' (r (StateField.GPR 0#5) s0 + 8#64) 8 := by mem_omega
  have l16 : mem_legal' (r (StateField.GPR 0#5) s0 + 16#64) 8 := by mem_omega
  have l24 : mem_legal' (r (StateField.GPR 0#5) s0 + 24#64) 8 := by mem_omega
  simp only [read8_lo _ _ l0, read8_hi _ _ l0, read8_lo _ _ l8, read8_hi _ _ l8,
    read8_lo _ _ l16, read8_hi _ _ l16, read8_lo _ _ l24, read8_hi _ _ l24,
    BitVec.add_assoc, BitVec.reduceAdd]
  -- `read_err` and `read_pc` are closed; three goals remain.
  refine ⟨?out, ?regs, ?mem⟩
  case regs =>
    simp only [List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate
  case mem =>
    intro n addr h_sep
    exact stp4_frame s0.mem _ h_out_legal n addr
      (Memory.Region.separate'_of_pairwiseSeprate_of_mem_of_mem h_sep 0 1 (by decide) _ _ rfl rfl)
      _ _ _ _
  case out =>
    generalize Memory.read_bytes 4 (r (StateField.GPR 0#5) s0) s0.mem = a
    generalize Memory.read_bytes 4 (r (StateField.GPR 0#5) s0 + 4#64) s0.mem = b
    generalize Memory.read_bytes 4 (r (StateField.GPR 0#5) s0 + 8#64) s0.mem = c
    generalize Memory.read_bytes 4 (r (StateField.GPR 0#5) s0 + 12#64) s0.mem = d
    generalize Memory.read_bytes 4 (r (StateField.GPR 0#5) s0 + 16#64) s0.mem = e
    generalize Memory.read_bytes 4 (r (StateField.GPR 0#5) s0 + 20#64) s0.mem = f
    generalize Memory.read_bytes 4 (r (StateField.GPR 0#5) s0 + 24#64) s0.mem = g
    generalize Memory.read_bytes 4 (r (StateField.GPR 0#5) s0 + 28#64) s0.mem = h
    generalize setWidth 32 (r (StateField.GPR 1#5) s0) = k
    generalize setWidth 32 (r (StateField.GPR 2#5) s0) = w
    have rb := stp4_readback s0.mem (r (StateField.GPR 3#5) s0) h_out_legal
    refine ⟨(rb ..).1.trans ?_, (rb ..).2.1.trans ?_, (rb ..).2.2.1.trans ?_,
      (rb ..).2.2.2.1.trans ?_, (rb ..).2.2.2.2.1.trans ?_, (rb ..).2.2.2.2.2.1.trans ?_,
      (rb ..).2.2.2.2.2.2.1.trans ?_, (rb ..).2.2.2.2.2.2.2.trans ?_⟩
    all_goals first
      | rfl
      | (simp only [maj32, bsig0_32, bsig1_32, ← ch_add e f g]; ac_rfl)

/-- A concrete `RoundEntry` state whose `state = 0x30000` and `out = 0x40000` buffers are
non-null and disjoint from each other, from `.text` and from `.rodata` (the extracted
layout), with `sp = 0x50000` and return address `x30 = 0x100000`. -/
theorem round_pre_satisfiable : ∃ s0, RoundEntry s0 ∧
    r (.GPR 0) s0 = 0x30000#64 ∧ r (.GPR 3) s0 = 0x40000#64 ∧
    r (.GPR 31) s0 = 0x50000#64 ∧ r (.GPR 30) s0 = 0x100000#64 ∧
    mem_separate' (r (.GPR 0) s0) 32 (r (.GPR 3) s0) 32 ∧
    mem_separate' (r (.GPR 0) s0) 32 text_base text_size ∧
    mem_separate' (r (.GPR 3) s0) 32 text_base text_size ∧
    mem_separate' (r (.GPR 0) s0) 32 rodata_base rodata_size ∧
    mem_separate' (r (.GPR 3) s0) 32 rodata_base rodata_size := by
  let s0 := w (.GPR 30) 0x100000#64 <| w (.GPR 31) 0x50000#64 <| w (.GPR 3) 0x40000#64 <|
    w (.GPR 0) 0x30000#64 <| entryState round_program entry_r4s_sha256_round
  have x0 : r (.GPR 0) s0 = 0x30000#64 := by with_unfolding_all decide
  have x3 : r (.GPR 3) s0 = 0x40000#64 := by with_unfolding_all decide
  have sp : r (.GPR 31) s0 = 0x50000#64 := by with_unfolding_all decide
  have x30 : r (.GPR 30) s0 = 0x100000#64 := by with_unfolding_all decide
  refine ⟨s0, ⟨⟨?pc, ?program, ?sp, ?err⟩, ?_, ?_⟩, x0, x3, sp, x30, ?_, ?_, ?_, ?_, ?_⟩
  case pc => with_unfolding_all decide
  case program => simp [s0, entryState, state_simp_rules, set_program]
  case sp =>
    simp only [CheckSPAlignment, Aligned, state_simp_rules, minimal_theory]
    with_unfolding_all decide
  case err => with_unfolding_all decide
  all_goals
    simp only [x0, x3, mem_separate'.iff_omega, mem_legal'.iff_omega, text_base, text_size,
      rodata_base, rodata_size]
    decide

end SimplicityBin.SHA256
