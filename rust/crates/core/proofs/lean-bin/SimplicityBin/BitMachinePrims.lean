import SimplicityBin.CoreJets
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.StaticAnalysis

/-! # Bit Machine cell primitives and static-analysis totals

`bin-abi` exports `r4s_get_bit`, `r4s_set_bit`, `r4s_is_consensus_cost_valid`, `r4s_total_frames`,
and `r4s_total_cells`. Every path is a fixed instruction sequence stepped with the generated
`stepi_eq_0x...` theorems; every theorem states the full register/memory frame and has a
`_pre_satisfiable` witness. -/

namespace SimplicityBin.BitMachinePrims

open BitVec Simplicity Simplicity.StaticAnalysis SimplicityBin.Program.Sha256
  SimplicityBin.Types SimplicityBin.CoreJets

attribute [-state_simp_rules] read_mem_bytes_of_write_mem_bytes_same
  Memory.read_bytes_write_bytes_same
attribute [-memory_rules] read_mem_bytes_of_write_mem_bytes_same
attribute [local state_simp_rules] read_mem_bytes_write_mem_bytes_self

/-! ## MSB-first cells and instruction helpers -/

/-- Cell `pos` of the MSB-first cell array at `cells` in `s`: bit `7 - pos % 8` of byte `pos / 8`. -/
def cellBit (cells : BitVec 64) (pos : Nat) (s : ArmState) : Bool :=
  (read_mem_bytes 1 (cells + BitVec.ofNat 64 (pos / 8)) s).getLsbD (7 - pos % 8)

/-- The cells of the array at `cells` from cell `start` on hold the `Spec` Bit Machine cells `cs`. -/
def CellsAt (cells : BitVec 64) (start : Nat) (cs : List BitMachine.Cell) (s : ArmState) : Prop :=
  ∀ (k : Nat), k < cs.length → ∀ (b : Bool), cs[k]? = some (some b) → cellBit cells (start + k) s = b

private theorem mask61 : (2305843009213693951#64) = allOnes 64 >>> 3 := by decide +kernel

private theorem lsr3 (v : BitVec 32) :
    (setWidth 64 v).rotateRight 3 &&& 18446744073709551615#64 &&& 2305843009213693951#64 =
      BitVec.ofNat 64 (v.toNat / 8) := by
  have h : (setWidth 64 v).rotateRight 3 &&& 18446744073709551615#64 &&&
      2305843009213693951#64 = setWidth 64 v >>> 3 := by
    rw [mask61, mask_all]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_and, getLsbD_rotateRight, getLsbD_ushiftRight, getLsbD_allOnes, getLsbD_setWidth]
    by_cases h : i < 61
    · simp [show i < 64 - 3 % 64 by omega, show 3 + i < 64 by omega, hi]
    · simp [show ¬ i < 64 - 3 % 64 by omega, show ¬ 3 + i < 64 by omega, hi]
  rw [h]; apply BitVec.eq_of_toNat_eq; have := v.isLt
  simp only [BitVec.toNat_ushiftRight, toNat_sw64, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem lsl0_eq (x : BitVec 64) : setWidth 64 (setWidth 64 x ++ 0#0) = x := by simp

private theorem div8_toNat (v : BitVec 32) : (BitVec.ofNat 64 (v.toNat / 8)).toNat = v.toNat / 8 := by
  have := v.isLt; simp only [BitVec.toNat_ofNat]; omega

private theorem shamt (p : BitVec 32) :
    (BitVec.ofInt 6 ((7#32 &&& ~~~p).toInt % 32)).toNat = 7 - p.toNat % 8 := by
  have hp := p.isLt
  have h1 : (7#32 &&& ~~~p).toNat = 7 - p.toNat % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_not, Nat.and_comm,
      show (7#32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_of_lt (by rw [h1]; omega), h1]; omega

private theorem shamt_lo (p : BitVec 32) :
    (BitVec.ofInt 6 ((p &&& 7#32).toInt % 32)).toNat = p.toNat % 8 := by
  have hp := p.isLt
  have h1 : (p &&& 7#32).toNat = p.toNat % 8 := by
    rw [BitVec.toNat_and, show (7#32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_of_lt (by rw [h1]; omega), h1]; omega

private theorem get_bit_val (byte : BitVec (1 * 8)) (p : BitVec 32) :
    (setWidth 32 byte).ushiftRight (BitVec.ofInt 6 ((7#32 &&& ~~~p).toInt % 32)).toNat &&& 1#32 =
      if byte.getLsbD (7 - p.toNat % 8) then 1#32 else 0#32 := by
  rw [shamt]; have hk : 7 - p.toNat % 8 < 8 := by omega
  generalize 7 - p.toNat % 8 = k at hk ⊢; apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h0 : i = 0
  · subst h0; cases hb : byte.getLsbD k <;> simp [hb, show k < 32 by omega]
  · cases hb : byte.getLsbD k <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_one, h0]

private theorem c128 : (128#32) = BitVec.twoPow 32 7 := by decide

private theorem set_bit_byte (old : BitVec (1 * 8)) (p b : BitVec 32) (j : Nat) (hj : j < 8) :
    (setWidth 8 (setWidth 64 (setWidth 32 old) &&& setWidth 64 (~~~(128#32).ushiftRight
        (BitVec.ofInt 6 ((p &&& 7#32).toInt % 32)).toNat) |||
      setWidth 64 ((b &&& 1#32) <<< (BitVec.ofInt 6 ((7#32 &&& ~~~p).toInt % 32)).toNat))).getLsbD j =
    if j = 7 - p.toNat % 8 then b.getLsbD 0 else old.getLsbD j := by
  rw [shamt, shamt_lo, c128]; have hk : p.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize p.toNat % 8 = k at hk ⊢
  simp only [getLsbD_setWidth, getLsbD_or, getLsbD_and, getLsbD_not, BitVec.ushiftRight_eq,
    getLsbD_ushiftRight, getLsbD_twoPow, getLsbD_shiftLeft, getLsbD_one]
  by_cases h : j = 7 - k
  · rw [ite_eq_left h]
    simp [decide_eq_true (show 7 = k + j by omega), decide_eq_false (show ¬ j < 7 - k by omega),
      show j - (7 - k) = 0 by omega, hj, show j < 32 by omega, show j < 64 by omega]
  · rw [ite_eq_right h]
    rcases (show j < 7 - k ∨ j - (7 - k) ≠ 0 by omega) with h2 | h2 <;>
      simp [decide_eq_false (show ¬ 7 = k + j by omega), h2, hj, show j < 32 by omega, show j < 64 by omega]

private theorem sep1 {a b : BitVec 64} (h : a ≠ b) : mem_separate' a 1 b 1 := by
  have := a.isLt; have := b.isLt; have hne : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
  exact ⟨by unfold mem_legal'; omega, by unfold mem_legal'; omega, by omega⟩

private theorem byte_addr_ne (cells : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : i ≠ j) : cells + BitVec.ofNat 64 i ≠ cells + BitVec.ofNat 64 j := by
  intro e; apply h
  have := congrArg BitVec.toNat ((BitVec.add_right_inj cells).mp e)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this

private theorem cmn3_hi (v : BitVec 32) :
    ((AddWithCarry v 3#32 0#1).snd.c = 1#1 ∧ (AddWithCarry v 3#32 0#1).snd.z = 0#1) ↔
      4294967293 < v.toNat := by
  have hv := v.isLt
  simp only [awc32_c0, awc_z, show (3#32).toNat = 3 from rfl, show (0#1).toNat = 0 from rfl,
    Nat.add_zero, Nat.reducePow] at hv ⊢
  split <;> split <;> simp <;> omega

private theorem cost_bits (x : BitVec 32) :
    setWidth 64 (if decide ((AddWithCarry x 294917294#32 1#1).snd.c = 1#1) = true then 0#32
      else 1#32) = if x.toNat ≤ 4000050000 then 1#64 else 0#64 := by
  have hx := x.isLt; rw [awc32_c, show (294917294#32).toNat = 294917294 from rfl]
  by_cases h : x.toNat ≤ 4000050000
  · simp only [show ¬ 2 ^ 32 ≤ x.toNat + 294917294 + 1 by omega, h, ↓reduceIte]; decide
  · simp only [show 2 ^ 32 ≤ x.toNat + 294917294 + 1 by omega, h, ↓reduceIte]; decide

/-! ## `r4s_get_bit` and `r4s_set_bit` -/

set_option hygiene false in
local macro "step_get_bit" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
      get_bit_program.stepi_eq_0x10c08, get_bit_program.stepi_eq_0x10c0c,
      get_bit_program.stepi_eq_0x10c10, get_bit_program.stepi_eq_0x10c14,
      get_bit_program.stepi_eq_0x10c18, get_bit_program.stepi_eq_0x10c1c,
      get_bit_program.stepi_eq_0x10c20, get_bit_program.stepi_eq_0x10c24,
      get_bit_program.stepi_eq_0x10c28, get_bit_program.stepi_eq_0x10c2c,
      get_bit_program.stepi_eq_0x10c30, get_bit_program.stepi_eq_0x10c34,
      get_bit_program.stepi_eq_0x10c38, get_bit_program.stepi_eq_0x10c3c,
      get_bit_program.stepi_eq_0x10c40,
      state_simp_rules, lsr3, cmp_hi, div8_toNat, decide_true, decide_false, ↓reduceIte, $ls,*] at h_run)

set_option hygiene false in
local macro "step_set_bit" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
      set_bit_program.stepi_eq_0x10d68, set_bit_program.stepi_eq_0x10d6c,
      set_bit_program.stepi_eq_0x10d70, set_bit_program.stepi_eq_0x10d74,
      set_bit_program.stepi_eq_0x10d78, set_bit_program.stepi_eq_0x10d7c,
      set_bit_program.stepi_eq_0x10d80, set_bit_program.stepi_eq_0x10d84,
      set_bit_program.stepi_eq_0x10d88, set_bit_program.stepi_eq_0x10d8c,
      set_bit_program.stepi_eq_0x10d90, set_bit_program.stepi_eq_0x10d94,
      set_bit_program.stepi_eq_0x10d98, set_bit_program.stepi_eq_0x10d9c,
      set_bit_program.stepi_eq_0x10da0, set_bit_program.stepi_eq_0x10da4,
      set_bit_program.stepi_eq_0x10da8, set_bit_program.stepi_eq_0x10dac,
      set_bit_program.stepi_eq_0x10db0, set_bit_program.stepi_eq_0x10db4,
      state_simp_rules, lsr3, cmp_hi, div8_toNat, decide_true, decide_false, ↓reduceIte, $ls,*] at h_run)

set_option maxHeartbeats 0 in
theorem r4s_get_bit_ok (s0 sf : ArmState) (h_entry : Entry get_bit_program entry_r4s_get_bit s0)
    (h_pos : (w32 2#5 s0).toNat / 8 < (r (.GPR 1#5) s0).toNat) (h_run : sf = run 13 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 0#64 ∧
    read_mem_bytes 4 (r (.GPR 3#5) s0) sf =
      (if cellBit (r (.GPR 0#5) s0) (w32 2#5 s0).toNat s0 then 1#32 else 0#32) ∧
    (∀ (cs : List BitMachine.Cell) (b : Bool), CellsAt (r (.GPR 0#5) s0) 0 cs s0 →
      cs[(w32 2#5 s0).toNat]? = some (some b) →
      read_mem_bytes 4 (r (.GPR 3#5) s0) sf = if b then 1#32 else 0#32) ∧
    (∀ (m : BitMachine.RunState) (p q : BitMachine.Program) (b : Bool) (rest : List BitMachine.Cell),
      m.activeReadFrame.nextData = some b :: rest →
      CellsAt (r (.GPR 0#5) s0) (w32 2#5 s0).toNat m.activeReadFrame.nextData s0 →
      BitMachine.exec (.branch p q) m =
        BitMachine.exec (if read_mem_bytes 4 (r (.GPR 3#5) s0) sf = 1#32 then q else p) m) ∧
    read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .FLAG .N, .FLAG .Z, .FLAG .C,
      .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 3#5) s0, 4)] (sf, s0) := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_get_bit] at hpc herr; simp only [w32] at h_pos
  step_get_bit [h_pos]
  rw (config := { transparency := .default }) [lsl0_eq] at h_run
  simp (config := {decide := true}) only [setWidth_setWidth_of_le, setWidth_and,
    BitVec.reduceSetWidth, BitVec.setWidth_eq, get_bit_val] at h_run
  have hout : read_mem_bytes 4 (r (.GPR 3#5) s0) sf =
      (if cellBit (r (.GPR 0#5) s0) (w32 2#5 s0).toNat s0 then 1#32 else 0#32) := by
    rw [h_run]; simp only [read_mem_bytes_of_w, read_mem_bytes_write_mem_bytes_self (by decide : 4 ≤ 2 ^ 64), cellBit, w32]; rfl
  refine ⟨?_, ?_, hout, ?spec, ?branch, ?_, ?regs, ?mem⟩
  case branch =>
    intro m p q b rest hnext hc; rw [hnext] at hc
    have hb := hc 0 (by simp) b rfl; rw [Nat.add_zero] at hb; rw [hout, hb]
    cases b
    · simpa using BitMachine.branch_false_correct p q m rest hnext
    · simpa using BitMachine.branch_true_correct p q m rest hnext
  case spec =>
    intro cs b hcs hb; obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hb
    have := hcs _ hk b hb; rw [Nat.zero_add] at this; rw [hout, this]
  all_goals subst h_run
  case regs => close_w_regs
  case mem =>
    intro n a hsep; have h : mem_separate' a n (r (.GPR 3#5) s0) 4 := hsep.get 0 1
    simp only [read_mem_bytes_of_w, rd_wr_sep h]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

set_option maxHeartbeats 0 in
theorem r4s_get_bit_oob (s0 sf : ArmState) (h_entry : Entry get_bit_program entry_r4s_get_bit s0)
    (h_oob : (r (.GPR 1#5) s0).toNat ≤ (w32 2#5 s0).toNat / 8) (h_run : sf = run 6 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 1#64 ∧ read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .FLAG .N, .FLAG .Z, .FLAG .C,
      .FLAG .V, .PC] (sf, s0) ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_get_bit] at hpc herr
  have hn : ¬ (setWidth 32 (r (.GPR 2#5) s0)).toNat / 8 < (r (.GPR 1#5) s0).toNat := by
    simp only [w32] at h_oob; omega
  step_get_bit [hn]; subst h_run
  refine ⟨?_, ?_, ?_, by close_w_regs, fun _ _ => by simp only [read_mem_bytes_of_w]⟩
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

set_option maxHeartbeats 0 in
theorem r4s_set_bit_ok (s0 sf : ArmState) (h_entry : Entry set_bit_program entry_r4s_set_bit s0)
    (h_pos : (w32 2#5 s0).toNat / 8 < (r (.GPR 1#5) s0).toNat) (h_run : sf = run 18 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 0#64 ∧
    (∀ q, q / 8 < (r (.GPR 1#5) s0).toNat →
      cellBit (r (.GPR 0#5) s0) q sf =
        if q = (w32 2#5 s0).toNat then (w32 3#5 s0).getLsbD 0
        else cellBit (r (.GPR 0#5) s0) q s0) ∧
    (∀ (cs : List BitMachine.Cell), cs.length ≤ 8 * (r (.GPR 1#5) s0).toNat →
      CellsAt (r (.GPR 0#5) s0) 0 cs s0 →
      CellsAt (r (.GPR 0#5) s0) 0 (cs.set (w32 2#5 s0).toNat (some ((w32 3#5 s0).getLsbD 0))) sf) ∧
    (∀ ctx, BitMachine.exec (.write ((w32 3#5 s0).getLsbD 0))
        (BitMachine.fillContext ctx ⟨[], BitMachine.newWriteFrame 1⟩) =
      .running (BitMachine.fillContext ctx ⟨[], BitMachine.fullWriteFrame
        [some (cellBit (r (.GPR 0#5) s0) (w32 2#5 s0).toNat sf)]⟩)) ∧
    read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 12#5,
      .GPR 13#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 0#5) s0 + BitVec.ofNat 64 ((w32 2#5 s0).toNat / 8), 1)] (sf, s0) := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_set_bit] at hpc herr; simp only [w32] at h_pos ⊢
  step_set_bit [h_pos]
  rw (config := { transparency := .default }) [lsl0_eq] at h_run
  simp (config := {decide := true}) only [setWidth_setWidth_of_le, setWidth_and,
    BitVec.reduceSetWidth, BitVec.setWidth_eq] at h_run
  have hl := (r (.GPR 1#5) s0).isLt
  have hcell : ∀ q, q / 8 < (r (.GPR 1#5) s0).toNat →
      cellBit (r (.GPR 0#5) s0) q sf =
        if q = (setWidth 32 (r (.GPR 2#5) s0)).toNat then (setWidth 32 (r (.GPR 3#5) s0)).getLsbD 0
        else cellBit (r (.GPR 0#5) s0) q s0 := by
    intro q hq; rw [h_run]; simp only [cellBit, read_mem_bytes_of_w]
    by_cases hb : q / 8 = (setWidth 32 (r (.GPR 2#5) s0)).toNat / 8
    · rw [hb, read_mem_bytes_write_mem_bytes_self (by decide : 1 ≤ 2 ^ 64), set_bit_byte _ _ _ _ (by omega)]
      by_cases hqp : q = (setWidth 32 (r (.GPR 2#5) s0)).toNat
      · subst hqp; simp
      · rw [ite_eq_right (show 7 - q % 8 ≠ 7 - (setWidth 32 (r (.GPR 2#5) s0)).toNat % 8 by omega),
          ite_eq_right hqp]
    · have hne := byte_addr_ne (r (.GPR 0#5) s0) (by omega) (by omega) hb
      rw [rd_wr_sep (sep1 hne), ite_eq_right (fun e => hb (by rw [e]))]; simp only [read_mem_bytes_of_w]
  refine ⟨?_, ?_, hcell, ?spec, ?write, ?_, ?regs, ?mem⟩
  case write => intro ctx; rw [hcell _ h_pos, ite_eq_left rfl]; exact BitMachine.write_correct _ ctx
  case spec =>
    intro cs hlen hcs k hk b hb; rw [Nat.zero_add]; rw [List.length_set] at hk; rw [hcell k (by omega)]
    by_cases hkp : k = (setWidth 32 (r (.GPR 2#5) s0)).toNat
    · subst hkp; rw [List.getElem?_set_self hk] at hb; simp only [Option.some.injEq] at hb
      rw [ite_eq_left rfl]; exact hb
    · rw [List.getElem?_set_ne (Ne.symm hkp)] at hb; rw [ite_eq_right hkp]
      simpa only [Nat.zero_add] using hcs k hk b hb
  all_goals subst h_run
  case regs => close_w_regs
  case mem =>
    intro n a hsep
    have h : mem_separate' a n (r (.GPR 0#5) s0 +
        BitVec.ofNat 64 ((setWidth 32 (r (.GPR 2#5) s0)).toNat / 8)) 1 := hsep.get 0 1
    simp only [read_mem_bytes_of_w, rd_wr_sep h]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

set_option maxHeartbeats 0 in
theorem r4s_set_bit_oob (s0 sf : ArmState) (h_entry : Entry set_bit_program entry_r4s_set_bit s0)
    (h_oob : (r (.GPR 1#5) s0).toNat ≤ (w32 2#5 s0).toNat / 8) (h_run : sf = run 6 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 1#64 ∧ read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .FLAG .N, .FLAG .Z, .FLAG .C,
      .FLAG .V, .PC] (sf, s0) ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_set_bit] at hpc herr
  have hn : ¬ (setWidth 32 (r (.GPR 2#5) s0)).toNat / 8 < (r (.GPR 1#5) s0).toNat := by
    simp only [w32] at h_oob; omega
  step_set_bit [hn]; subst h_run
  refine ⟨?_, ?_, ?_, by close_w_regs, fun _ _ => by simp only [read_mem_bytes_of_w]⟩
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

/-! ## `r4s_is_consensus_cost_valid` and `r4s_total_frames` -/

set_option maxHeartbeats 0 in
theorem r4s_is_consensus_cost_valid_correct (s0 sf : ArmState)
    (h_entry : Entry is_consensus_cost_valid_program entry_r4s_is_consensus_cost_valid s0)
    (h_run : sf = run 5 s0) :
    read_err sf = .None ∧
    r (.GPR 0#5) sf = (if (w32 0#5 s0).toNat ≤ 4000050000 then 1#64 else 0#64) ∧
    (∀ {J : Ty → Ty → Type} (jc : JetCost J) {A B : Ty} (t : Term J A B),
      (w32 0#5 s0).toNat = min (costBound jc t) (2 ^ 32 - 1) →
      (r (.GPR 0#5) sf = 1#64 ↔ costBound jc t ≤ 4000050000)) ∧
    read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_is_consensus_cost_valid] at hpc herr
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
      is_consensus_cost_valid_program.stepi_eq_0x10c44, is_consensus_cost_valid_program.stepi_eq_0x10c48,
      is_consensus_cost_valid_program.stepi_eq_0x10c4c, is_consensus_cost_valid_program.stepi_eq_0x10c50,
      is_consensus_cost_valid_program.stepi_eq_0x10c54,
      state_simp_rules, BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot,
      cost_bits] at h_run
  have hx0 : r (.GPR 0#5) sf = (if (w32 0#5 s0).toNat ≤ 4000050000 then 1#64 else 0#64) := by
    rw [h_run]; simp (config := {decide := true}) only [state_simp_rules]
  refine ⟨?_, hx0, ?spec, ?_, ?regs, ?mem⟩
  case spec =>
    intro J jc A B t ht; rw [hx0, ht]
    by_cases h : costBound jc t ≤ 4000050000
    · simp only [show min (costBound jc t) (2 ^ 32 - 1) ≤ 4000050000 by omega, h, ↓reduceIte]
    · simp only [show ¬ min (costBound jc t) (2 ^ 32 - 1) ≤ 4000050000 by omega, h, ↓reduceIte]; decide
  all_goals subst h_run
  case regs => close_w_regs
  case mem => intro n a; simp only [read_mem_bytes_of_w]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

/-- `b.extra_frames` of the `NodeBounds` at `b` (`#[repr(C)]`, offset 4). -/
def extraFramesAt (b : BitVec 64) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (b + 4#64) s

set_option hygiene false in
local macro "step_frames" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
      total_frames_program.stepi_eq_0x10dec, total_frames_program.stepi_eq_0x10df0,
      total_frames_program.stepi_eq_0x10df4, total_frames_program.stepi_eq_0x10df8,
      total_frames_program.stepi_eq_0x10dfc, total_frames_program.stepi_eq_0x10e00,
      total_frames_program.stepi_eq_0x10e04, total_frames_program.stepi_eq_0x10e08,
      total_frames_program.stepi_eq_0x10e0c,
      state_simp_rules, sw32_sw64, cmn3_hi, decide_false, decide_true, ↓reduceIte, $ls,*] at h_run)

set_option maxHeartbeats 0 in
theorem r4s_total_frames_ok (s0 sf : ArmState)
    (h_entry : Entry total_frames_program entry_r4s_total_frames s0)
    (h_ok : (extraFramesAt (r (.GPR 0#5) s0) s0).toNat ≤ 4294967293) (h_run : sf = run 7 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 0#64 ∧
    (read_mem_bytes 4 (r (.GPR 1#5) s0) sf).toNat = (extraFramesAt (r (.GPR 0#5) s0) s0).toNat + 2 ∧
    (∀ {J : Ty → Ty → Type} {A B : Ty} (t : Term J A B),
      (extraFramesAt (r (.GPR 0#5) s0) s0).toNat = extraFrames t →
      (read_mem_bytes 4 (r (.GPR 1#5) s0) sf).toNat = totalFrames t) ∧
    read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 1#5) s0, 4)] (sf, s0) := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_total_frames] at hpc herr; simp only [extraFramesAt] at h_ok ⊢
  have hn : ¬ 4294967293 < (read_mem_bytes 4 (r (.GPR 0#5) s0 + 4#64) s0).toNat := by omega
  step_frames [hn]
  have hout : (read_mem_bytes 4 (r (.GPR 1#5) s0) sf).toNat =
      (read_mem_bytes 4 (r (.GPR 0#5) s0 + 4#64) s0).toNat + 2 := by
    rw [h_run]; simp only [read_mem_bytes_of_w, read_mem_bytes_write_mem_bytes_self (by decide : 4 ≤ 2 ^ 64),
      BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, hout, fun t ht => by rw [hout, ht, totalFrames, ioExtraFrames, Nat.add_comm], ?_, ?regs, ?mem⟩
  all_goals subst h_run
  case regs => close_w_regs
  case mem =>
    intro n a hsep; have h : mem_separate' a n (r (.GPR 1#5) s0) 4 := hsep.get 0 1
    simp only [read_mem_bytes_of_w, rd_wr_sep h]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

set_option maxHeartbeats 0 in
theorem r4s_total_frames_overflow (s0 sf : ArmState)
    (h_entry : Entry total_frames_program entry_r4s_total_frames s0)
    (h_ovf : 4294967293 < (extraFramesAt (r (.GPR 0#5) s0) s0).toNat) (h_run : sf = run 5 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 6#64 ∧
    (∀ {J : Ty → Ty → Type} {A B : Ty} (t : Term J A B),
      (extraFramesAt (r (.GPR 0#5) s0) s0).toNat = extraFrames t → 2 ^ 32 ≤ totalFrames t) ∧
    read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_total_frames] at hpc herr; simp only [extraFramesAt] at h_ovf ⊢
  step_frames [h_ovf]; subst h_run
  refine ⟨?_, ?_, fun t ht => by rw [totalFrames, ioExtraFrames, ← ht]; omega, ?_,
    by close_w_regs, fun _ _ => by simp only [read_mem_bytes_of_w]⟩
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

/-! ## `r4s_total_cells` -/

def nodeSrc (node : BitVec 64) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (node + 12#64) s
def nodeTgt (node : BitVec 64) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (node + 16#64) s
def extraCellsAt (b : BitVec 64) (s : ArmState) : BitVec 32 := read_mem_bytes 4 b s

structure TotalCellsPre (s : ArmState) : Prop extends
    Entry text_program entry_r4s_total_cells s where
  arena : (r (.GPR 2#5) s).toNat ≤ (r (.GPR 1#5) s).toNat →
    mem_separate' (r (.GPR 0#5) s) (16 * (r (.GPR 2#5) s).toNat) (r (.GPR 31#5) s - 16#64) 16
  node : mem_separate' (r (.GPR 3#5) s) 32 (r (.GPR 31#5) s - 16#64) 16
  bounds : mem_separate' (r (.GPR 4#5) s) 16 (r (.GPR 31#5) s - 16#64) 16
  out : mem_separate' (r (.GPR 5#5) s) 4 (r (.GPR 31#5) s - 16#64) 16

structure TotalCellsPost (s0 sf : ArmState) : Prop where
  err : read_err sf = .None
  pc : read_pc sf = r (.GPR 30#5) s0
  program : sf.program = text_program
  sp_aligned : CheckSPAlignment sf
  regs : REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5,
    .GPR 12#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0)

private theorem sub_sep {B F : BitVec 64} {n m : Nat} (h : mem_separate' B n F m) (c k : Nat)
    (hc : c + k ≤ n) : mem_separate' (B + BitVec.ofNat 64 c) k F m := by
  sep_omega h

private theorem sub_sep0 {B F : BitVec 64} {n m : Nat} (h : mem_separate' B n F m) (k : Nat)
    (hc : k ≤ n) : mem_separate' B k F m := by
  sep_omega h

private theorem pack_ok (T S : BitVec 32) :
    (setWidth 64 T).rotateRight 32 &&& 18446744069414584320#64 &&& 18446744073709551615#64 &&&
      4294901760#64 ||| setWidth 64 S <<< 32 ||| 0#64 = setWidth 64 S <<< 32 := by
  rw [BitVec.and_assoc, BitVec.and_assoc]
  simp only [BitVec.reduceAnd, BitVec.and_zero, BitVec.zero_or, BitVec.or_zero]

private theorem pack_ok_tag (v : BitVec 32) : setWidth 1 (setWidth 64 v <<< 32) = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
  subst this; simp

private theorem pack_ok_val (v : BitVec 32) :
    setWidth 32 ((setWidth 64 v <<< 32).rotateRight 32 &&& 18446744073709551615#64 &&&
      4294967295#64) = v := by
  rw [mask_all, mask_lo32]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_setWidth, getLsbD_and, getLsbD_rotateRight, getLsbD_shiftLeft,
    getLsbD_ushiftRight, getLsbD_allOnes, Nat.reduceMod, Nat.reduceSub,
    show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega, show 32 + i - 32 = i by omega,
    show i < 64 by omega, hi, decide_true, decide_false, Bool.true_and, Bool.and_true,
    Bool.not_false, ite_true]

private theorem pack_err (T : BitVec 32) (c : BitVec 64) :
    (setWidth 64 T).rotateRight 32 &&& 18446744069414584320#64 &&& 18446744073709551615#64 &&&
      4294901760#64 ||| setWidth 64 T <<< 32 ||| c = setWidth 64 T <<< 32 ||| c := by
  rw [BitVec.and_assoc, BitVec.and_assoc]; simp only [BitVec.reduceAnd, BitVec.and_zero, BitVec.zero_or]

private theorem ovf_low (T : BitVec 32) : setWidth 32 (setWidth 64 T <<< 32 ||| 1537#64) = 1537#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem ovf_tag (T : BitVec 32) : setWidth 1 (setWidth 64 T <<< 32 ||| 1537#64) = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
  subst this; simp

private theorem ovf_code (T : BitVec 32) :
    setWidth 64 ((setWidth 32 (setWidth 64 T <<< 32 ||| 1537#64)).rotateRight 8) &&&
      4278190335#64 &&& 255#64 = 6#64 := by
  rw [ovf_low]; decide

private theorem cells_oob_code :
    setWidth 64 ((setWidth 32 (257#64 &&& 4294901760#64 ||| 0#64 <<< 32 |||
      (257#64 &&& 768#64 ||| 1#64))).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 1#64 := by
  decide +kernel

private theorem invalid_src_code :
    setWidth 64 ((setWidth 32 (513#64 &&& 4294901760#64 ||| 0#64 <<< 32 |||
      (513#64 &&& 768#64 ||| 1#64))).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 2#64 := by
  decide +kernel

private theorem invalid_tgt_code :
    setWidth 64 ((setWidth 32 (513#64 &&& 4294901760#64 ||| 0#64 <<< 32 |||
      (512#64 ||| 1#64))).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 2#64 := by
  decide +kernel

set_option hygiene false in
local macro "step_cells" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
      text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
      text_program.stepi_eq_0x10dc4, text_program.stepi_eq_0x10dc8, text_program.stepi_eq_0x10dcc,
      text_program.stepi_eq_0x10dd0, text_program.stepi_eq_0x10dd4, text_program.stepi_eq_0x10dd8,
      text_program.stepi_eq_0x10ddc, text_program.stepi_eq_0x10de0, text_program.stepi_eq_0x10de4,
      text_program.stepi_eq_0x10de8, text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14,
      text_program.stepi_eq_0x10e18, text_program.stepi_eq_0x10e1c, text_program.stepi_eq_0x10e20,
      text_program.stepi_eq_0x10e24, text_program.stepi_eq_0x10e28, text_program.stepi_eq_0x10e2c,
      text_program.stepi_eq_0x10e30, text_program.stepi_eq_0x10e34, text_program.stepi_eq_0x10e38,
      text_program.stepi_eq_0x10e3c, text_program.stepi_eq_0x10e40, text_program.stepi_eq_0x10e44,
      text_program.stepi_eq_0x10e48, text_program.stepi_eq_0x10e4c, text_program.stepi_eq_0x10e50,
      text_program.stepi_eq_0x10e54, text_program.stepi_eq_0x10e58, text_program.stepi_eq_0x10e5c,
      text_program.stepi_eq_0x10e60, text_program.stepi_eq_0x10e64, text_program.stepi_eq_0x10e68,
      text_program.stepi_eq_0x10e6c, text_program.stepi_eq_0x10e70, text_program.stepi_eq_0x10e74,
      text_program.stepi_eq_0x10e78, text_program.stepi_eq_0x10e7c, text_program.stepi_eq_0x10e80,
      text_program.stepi_eq_0x10e84, text_program.stepi_eq_0x10e88, text_program.stepi_eq_0x10e8c,
      text_program.stepi_eq_0x10e90, text_program.stepi_eq_0x10e94, text_program.stepi_eq_0x10e98,
      text_program.stepi_eq_0x10e9c, text_program.stepi_eq_0x10ea0, text_program.stepi_eq_0x10ea4,
      text_program.stepi_eq_0x10ea8, text_program.stepi_eq_0x10eac, text_program.stepi_eq_0x10eb0,
      text_program.stepi_eq_0x10eb4, text_program.stepi_eq_0x10eb8, text_program.stepi_eq_0x10ebc,
      text_program.stepi_eq_0x10ec0, text_program.stepi_eq_0x10ec4, text_program.stepi_eq_0x10ec8,
      state_simp_rules, cmp_hi, cmp_imm_hi _ 4294967293#32 2 (by decide), sw32_sw64, toNat_sw64,
      sw64_lsl4, adds_c, CheckSPAlignment_w_different_eq, CheckSPAlignment_write_mem_bytes_eq,
      CheckSPAlignment_of_w_sp, BitVec.reduceOr, pack_ok, pack_ok_tag, pack_err, ovf_tag, ovf_code,
      cells_oob_code, invalid_src_code, invalid_tgt_code,
      hsp, hal, decide_false, decide_true, ↓reduceIte, $ls,*] at h_run)

set_option hygiene false in
local macro "cells_regs" : tactic => `(tactic| (
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
  obtain ⟨h0, h8, h9, h10, h11, h12, hN, hZ, hC, hV, hPC⟩ := hf
  by_cases h31 : f = .GPR 31#5
  · subst h31; simp (config := {decide := true}) only [state_simp_rules, hsp']
  by_cases h19 : f = .GPR 19#5
  · subst h19; simp (config := {decide := true}) only [state_simp_rules, extractLsb'_append_hi64]
  by_cases h30 : f = .GPR 30#5
  · subst h30; simp (config := {decide := true}) only [state_simp_rules, extractLsb'_append_lo64]
  simp only [state_simp_rules, ne_eq, h0, h8, h9, h10, h11, h12, hN, hZ, hC, hV, hPC, h19, h30, h31,
    not_false_eq_true]))

set_option hygiene false in
local macro "cells_err_exit" : tactic => `(tactic| (
  subst h_run
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  rotate_left 3
  · refine CheckSPAlignment_of_r_sp_eq ?_ hsp
    simp (config := {decide := true}) only [state_simp_rules, hsp']
  · cells_regs
  rotate_left 1
  · simp only [read_mem_bytes_of_w, rd_wr_sep hout]
  · intro n a hsep
    have h2 : mem_separate' a n (r (.GPR 31#5) s0 - 16#64) 16 := hsep.get 0 1
    rw [sub16] at h2; simp only [read_mem_bytes_of_w, rd_wr_sep h2]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr, hprog,
    extractLsb'_append_lo64]))

set_option hygiene false in
local macro "cells_typed_setup" : tactic => `(tactic| (
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, h_arena, h_node, h_bounds, hout⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_total_cells] at hpc herr
  have h_arena := h_arena h_len
  rw [sub16] at h_arena h_node h_bounds hout
  have hal : Aligned (r (.GPR 31#5) s0 + 18446744073709551600#64) 4 := sp_aligned_add hsp _ (by decide)
  have hsp' : r (.GPR 31#5) s0 + 18446744073709551600#64 + 16#64 = r (.GPR 31#5) s0 := sp_restore _
  have hlA := h_src.lt; have hlB := h_tgt.lt; have htA := h_src.tag_le; have htB := h_tgt.tag_le
  have hwA := h_src.width; have hwB := h_tgt.width; have hbA := h_src.bitSize_lt; have hbB := h_tgt.bitSize_lt
  generalize hS : nodeSrc (r (.GPR 3#5) s0) s0 = sv at hlA htA hwA
  generalize hT : nodeTgt (r (.GPR 3#5) s0) s0 = tv at hlB htB hwB
  simp only [nodeSrc, nodeTgt, tyTag, tyWidth, entryAddr] at hS hT htA htB hwA hwB
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have htA' := Nat.not_lt.mpr htA; have htB' := Nat.not_lt.mpr htB
  have sS := sub_sep h_node 12 4 (by decide); have sT := sub_sep h_node 16 4 (by decide)
  have sE := sub_sep0 h_bounds 4 (by decide)
  have sAt := entry_sep h_arena hlA; have sBt := entry_sep h_arena hlB
  have sAw := field_sep h_arena hlA 12 (by decide); have sBw := field_sep h_arena hlB 12 (by decide)
  have hA' : (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat =
      A.bitSize := by rw [hwA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbA]
  have hB' : (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0).toNat =
      B.bitSize := by rw [hwB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbB]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_total_cells_ok (s0 sf : ArmState) (A B : Ty) (h_pre : TotalCellsPre s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_src : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (nodeSrc (r (.GPR 3#5) s0) s0).toNat A)
    (h_tgt : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (nodeTgt (r (.GPR 3#5) s0) s0).toNat B)
    (h_fit : A.bitSize + B.bitSize + (extraCellsAt (r (.GPR 4#5) s0) s0).toNat < 2 ^ 32)
    (h_run : sf = run 43 s0) :
    TotalCellsPost s0 sf ∧ r (.GPR 0#5) sf = 0#64 ∧
    (read_mem_bytes 4 (r (.GPR 5#5) s0) sf).toNat =
      A.bitSize + B.bitSize + (extraCellsAt (r (.GPR 4#5) s0) s0).toNat ∧
    (∀ {J : Ty → Ty → Type} (t : Term J A B),
      (extraCellsAt (r (.GPR 4#5) s0) s0).toNat = extraCells t →
      (read_mem_bytes 4 (r (.GPR 5#5) s0) sf).toNat = totalCells t) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 5#5) s0, 4), (r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  cells_typed_setup
  simp only [extraCellsAt] at h_fit ⊢
  have sO := hout.symm
  have hno1 : ¬ 2 ^ 32 ≤
      (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0).toNat +
      (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by omega
  have hno2 : ¬ 2 ^ 32 ≤ (read_mem_bytes 4 (r (.GPR 4#5) s0) s0).toNat +
      (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0 +
       read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by
    rw [BitVec.toNat_add]; omega
  step_cells [rd_wr_sep sS, rd_wr_sep sT, rd_wr_sep sE, rd_wr_sep sAt, rd_wr_sep sBt,
    rd_wr_sep sAw, rd_wr_sep sBw, rd_wr_sep sO, hlen, hS, hT, hlA, hlB, htA', htB', hno1, hno2]
  have hval : (read_mem_bytes 4 (r (.GPR 5#5) s0) sf).toNat =
      A.bitSize + B.bitSize + (read_mem_bytes 4 (r (.GPR 4#5) s0) s0).toNat := by
    rw [h_run]; simp (config := {decide := true}) only [state_simp_rules, pack_ok_val]
    rw [BitVec.toNat_add, BitVec.toNat_add, hA', hB']; omega
  refine ⟨⟨?_, ?_, ?_, ?sp, ?regs⟩, ?_, hval, fun t ht => by rw [hval, ht, totalCells], ?mem⟩
  all_goals subst h_run
  case regs => cells_regs
  case sp =>
    refine CheckSPAlignment_of_r_sp_eq ?_ hsp
    simp (config := {decide := true}) only [state_simp_rules, hsp']
  case mem =>
    intro n a hsep
    have h1 : mem_separate' a n (r (.GPR 5#5) s0) 4 := hsep.get 0 1
    have h2 : mem_separate' a n (r (.GPR 31#5) s0 - 16#64) 16 := hsep.get 0 2
    rw [sub16] at h2; simp only [read_mem_bytes_of_w, rd_wr_sep h1, rd_wr_sep h2]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr, hprog, extractLsb'_append_lo64]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_total_cells_oob (s0 sf : ArmState) (h_pre : TotalCellsPre s0)
    (h_oob : (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat) (h_run : sf = run 20 s0) :
    TotalCellsPost s0 sf ∧ r (.GPR 0#5) sf = 1#64 ∧
    read_mem_bytes 4 (r (.GPR 5#5) s0) sf = read_mem_bytes 4 (r (.GPR 5#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, -, -, -, hout⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_total_cells] at hpc herr; rw [sub16] at hout
  have hal : Aligned (r (.GPR 31#5) s0 + 18446744073709551600#64) 4 := sp_aligned_add hsp _ (by decide)
  have hsp' : r (.GPR 31#5) s0 + 18446744073709551600#64 + 16#64 = r (.GPR 31#5) s0 := sp_restore _
  step_cells [h_oob]
  cells_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_total_cells_overflow (s0 sf : ArmState) (A B : Ty) (h_pre : TotalCellsPre s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_src : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (nodeSrc (r (.GPR 3#5) s0) s0).toNat A)
    (h_tgt : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (nodeTgt (r (.GPR 3#5) s0) s0).toNat B)
    (h_ovf : 2 ^ 32 ≤ A.bitSize + B.bitSize + (extraCellsAt (r (.GPR 4#5) s0) s0).toNat)
    (h_run : sf = run (if 2 ^ 32 ≤ A.bitSize + B.bitSize then 37 else 40) s0) :
    (∀ {J : Ty → Ty → Type} (t : Term J A B),
      (extraCellsAt (r (.GPR 4#5) s0) s0).toNat = extraCells t → 2 ^ 32 ≤ totalCells t) ∧
    TotalCellsPost s0 sf ∧ r (.GPR 0#5) sf = 6#64 ∧
    read_mem_bytes 4 (r (.GPR 5#5) s0) sf = read_mem_bytes 4 (r (.GPR 5#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  refine ⟨fun t ht => by rw [totalCells, ← ht]; exact h_ovf, ?_⟩
  cells_typed_setup
  simp only [extraCellsAt] at h_ovf ⊢
  by_cases h1 : 2 ^ 32 ≤ A.bitSize + B.bitSize
  · simp only [h1, ite_true] at h_run
    have ho1 : 2 ^ 32 ≤
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0).toNat +
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by omega
    step_cells [rd_wr_sep sS, rd_wr_sep sT, rd_wr_sep sAt, rd_wr_sep sBt, rd_wr_sep sAw,
      rd_wr_sep sBw, hlen, hS, hT, hlA, hlB, htA', htB', ho1]
    cells_err_exit
  · simp only [h1, ite_false] at h_run
    have hn1 : ¬ 2 ^ 32 ≤
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0).toNat +
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by omega
    have ho2 : 2 ^ 32 ≤ (read_mem_bytes 4 (r (.GPR 4#5) s0) s0).toNat +
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0 +
         read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by
      rw [BitVec.toNat_add]; omega
    step_cells [rd_wr_sep sS, rd_wr_sep sT, rd_wr_sep sE, rd_wr_sep sAt, rd_wr_sep sBt,
      rd_wr_sep sAw, rd_wr_sep sBw, hlen, hS, hT, hlA, hlB, htA', htB', hn1, ho2]
    cells_err_exit

/-- `total_cells` checks each index before reading its tag, source before target. -/
def InvalidType (s : ArmState) (steps : Nat) : Prop :=
  let len := (r (.GPR 2#5) s).toNat
  let src := (nodeSrc (r (.GPR 3#5) s) s).toNat
  let tgt := (nodeTgt (r (.GPR 3#5) s) s).toNat
  let tag := fun i => (tyTag (r (.GPR 0#5) s) i s).toNat
  (steps = 22 ∧ len ≤ src) ∨
  (src < len ∧ ((steps = 26 ∧ 2 < tag src) ∨
    (tag src ≤ 2 ∧ ((steps = 30 ∧ len ≤ tgt) ∨
      (steps = 34 ∧ tgt < len ∧ 2 < tag tgt)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_total_cells_invalid_type (s0 sf : ArmState) (steps : Nat) (h_pre : TotalCellsPre s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_bad : InvalidType s0 steps) (h_run : sf = run steps s0) :
    TotalCellsPost s0 sf ∧ r (.GPR 0#5) sf = 2#64 ∧
    read_mem_bytes 4 (r (.GPR 5#5) s0) sf = read_mem_bytes 4 (r (.GPR 5#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, h_arena, h_node, -, hout⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_total_cells] at hpc herr
  have h_arena := h_arena h_len; rw [sub16] at h_arena h_node hout
  have hal : Aligned (r (.GPR 31#5) s0 + 18446744073709551600#64) 4 := sp_aligned_add hsp _ (by decide)
  have hsp' := sp_restore (r (.GPR 31#5) s0); have hlen := Nat.not_lt.mpr h_len
  have sS := sub_sep h_node 12 4 (by decide); have sT := sub_sep h_node 16 4 (by decide)
  unfold InvalidType at h_bad
  generalize hS : nodeSrc (r (.GPR 3#5) s0) s0 = sv at h_bad
  generalize hT : nodeTgt (r (.GPR 3#5) s0) s0 = tv at h_bad
  simp only [nodeSrc, nodeTgt, tyTag, entryAddr] at hS hT h_bad
  rcases h_bad with ⟨rfl, houtS⟩ | ⟨hinS, hrest⟩
  · have hbad := Nat.not_lt.mpr houtS
    step_cells [rd_wr_sep sS, hlen, hS, hbad]; cells_err_exit
  have sAt := entry_sep h_arena hinS
  rcases hrest with ⟨rfl, hbad⟩ | ⟨htag, hrest⟩
  · step_cells [rd_wr_sep sS, rd_wr_sep sAt, hlen, hS, hinS, hbad]; cells_err_exit
  have htagS := Nat.not_lt.mpr htag
  rcases hrest with ⟨rfl, houtT⟩ | ⟨rfl, hinT, hbad⟩
  · have hbad := Nat.not_lt.mpr houtT
    step_cells [rd_wr_sep sS, rd_wr_sep sAt, rd_wr_sep sT, hlen, hS, hT, hinS, htagS, hbad]; cells_err_exit
  · have sBt := entry_sep h_arena hinT
    step_cells [rd_wr_sep sS, rd_wr_sep sAt, rd_wr_sep sT, rd_wr_sep sBt, hlen, hS, hT, hinS, htagS, hinT, hbad]
    cells_err_exit

/-! ## Non-vacuity witnesses -/

def cellMem (base : BitVec 64) (cs : List BitMachine.Cell) : Memory := fun a =>
  setWidth 8 (BitVec.ofBoolListLE (List.ofFn fun j : Fin 8 =>
    (cs.getD (8 * (a - base).toNat + (7 - j.val)) none).getD false))

private theorem cell_witness (program : Program) (entry arg len : BitVec 64) (pos : BitVec 32)
    (cs : List BitMachine.Cell) (hcs : cs.length ≤ 8 * len.toNat) :
    ∃ s, Entry program entry s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      r (.GPR 3#5) s = arg ∧ CellsAt (r (.GPR 0#5) s) 0 cs s := by
  obtain ⟨s, he, h0, h1, h2, h3, -, hm⟩ := args_witness program entry 0x30000#64 len
    (setWidth 64 pos) arg (cellMem 0x30000#64 cs)
  simp only [BitVec.ofNat_eq_ofNat] at h0 h2
  refine ⟨s, he, h1, by rw [w32, h2, sw32_sw64], h3, fun k hk b hb => ?_⟩
  have hi : k / 8 < 2 ^ 64 := by have := len.isLt; omega
  have hj : 7 - k % 8 < 8 := by omega
  rw [cellBit, Nat.zero_add, h0, hm, Memory.read_bytes_one_eq, Memory.read, read_store]
  have hoff (a b : BitVec 64) : a + b - a = b := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [cellMem, hoff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, ↓reduceDIte,
    show 8 * (k / 8) + (7 - (7 - k % 8)) = k by omega, hb, Option.getD_some]

theorem r4s_get_bit_pre_satisfiable (len : BitVec 64) (pos : BitVec 32)
    (cs : List BitMachine.Cell) (hcs : cs.length ≤ 8 * len.toNat) (hpos : pos.toNat / 8 < len.toNat) :
    ∃ s, Entry get_bit_program entry_r4s_get_bit s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      (w32 2#5 s).toNat / 8 < (r (.GPR 1#5) s).toNat ∧ CellsAt (r (.GPR 0#5) s) 0 cs s := by
  obtain ⟨s, he, hl, hp, -, hc⟩ := cell_witness _ _ 0x200000000#64 len pos cs hcs
  exact ⟨s, he, hl, hp, by rw [hp, hl]; exact hpos, hc⟩

theorem r4s_set_bit_pre_satisfiable (len : BitVec 64) (pos bit : BitVec 32)
    (cs : List BitMachine.Cell) (hcs : cs.length ≤ 8 * len.toNat) (hpos : pos.toNat / 8 < len.toNat) :
    ∃ s, Entry set_bit_program entry_r4s_set_bit s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      w32 3#5 s = bit ∧ (w32 2#5 s).toNat / 8 < (r (.GPR 1#5) s).toNat ∧ CellsAt (r (.GPR 0#5) s) 0 cs s := by
  obtain ⟨s, he, hl, hp, hb, hc⟩ := cell_witness _ _ (setWidth 64 bit) len pos cs hcs
  exact ⟨s, he, hl, hp, by rw [w32, hb, sw32_sw64], by rw [hp, hl]; exact hpos, hc⟩

theorem r4s_get_bit_oob_pre_satisfiable (len : BitVec 64) (pos : BitVec 32)
    (hpos : len.toNat ≤ pos.toNat / 8) :
    ∃ s, Entry get_bit_program entry_r4s_get_bit s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      (r (.GPR 1#5) s).toNat ≤ (w32 2#5 s).toNat / 8 := by
  obtain ⟨s, he, hl, hp, -, -⟩ := cell_witness _ _ 0x200000000#64 len pos [] (Nat.zero_le _)
  exact ⟨s, he, hl, hp, by rw [hp, hl]; exact hpos⟩

theorem r4s_set_bit_oob_pre_satisfiable (len : BitVec 64) (pos bit : BitVec 32)
    (hpos : len.toNat ≤ pos.toNat / 8) :
    ∃ s, Entry set_bit_program entry_r4s_set_bit s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      w32 3#5 s = bit ∧ (r (.GPR 1#5) s).toNat ≤ (w32 2#5 s).toNat / 8 := by
  obtain ⟨s, he, hl, hp, hb, -⟩ := cell_witness _ _ (setWidth 64 bit) len pos [] (Nat.zero_le _)
  exact ⟨s, he, hl, hp, by rw [w32, hb, sw32_sw64], by rw [hp, hl]; exact hpos⟩

theorem r4s_is_consensus_cost_valid_pre_satisfiable (cost : BitVec 32) :
    ∃ s, Entry is_consensus_cost_valid_program entry_r4s_is_consensus_cost_valid s ∧ w32 0#5 s = cost := by
  obtain ⟨s, he, h0, -⟩ := words_witness _ _ cost 0#32 0#32; exact ⟨s, he, h0⟩

private theorem frames_witness (extra : BitVec 32) :
    ∃ s, Entry total_frames_program entry_r4s_total_frames s ∧ extraFramesAt (r (.GPR 0#5) s) s = extra := by
  obtain ⟨s, he, h0, -, -, -, -, hm⟩ := args_witness total_frames_program entry_r4s_total_frames
    0x30000#64 0x40000#64 0#64 0#64 (Memory.write_bytes 4 (0x30000#64 + 4#64) extra fun _ => 0#8)
  simp only [BitVec.ofNat_eq_ofNat] at h0
  exact ⟨s, he, by rw [extraFramesAt, h0, hm, read_bytes_write_bytes_self (by decide)]⟩

theorem r4s_total_frames_pre_satisfiable (extra : BitVec 32) (h : extra.toNat ≤ 4294967293) :
    ∃ s, Entry total_frames_program entry_r4s_total_frames s ∧
      extraFramesAt (r (.GPR 0#5) s) s = extra ∧ (extraFramesAt (r (.GPR 0#5) s) s).toNat ≤ 4294967293 := by
  obtain ⟨s, he, hv⟩ := frames_witness extra; exact ⟨s, he, hv, by rw [hv]; exact h⟩

theorem r4s_total_frames_overflow_pre_satisfiable (extra : BitVec 32) (h : 4294967293 < extra.toNat) :
    ∃ s, Entry total_frames_program entry_r4s_total_frames s ∧
      extraFramesAt (r (.GPR 0#5) s) s = extra ∧ 4294967293 < (extraFramesAt (r (.GPR 0#5) s) s).toNat := by
  obtain ⟨s, he, hv⟩ := frames_witness extra; exact ⟨s, he, hv, by rw [hv]; exact h⟩

def totalsState (s : ArmState) (src tgt extra : BitVec 32) : ArmState :=
  w (.GPR 5#5) 0x200000010#64 <| write_mem_bytes 4 0x200000000#64 extra <|
    write_mem_bytes 4 0x180000010#64 tgt <| write_mem_bytes 4 0x18000000c#64 src s

private theorem totals_read (s : ArmState) (src tgt extra : BitVec 32) (a : BitVec 64)
    (ha : a.toNat < 6442450944 - 4) :
    read_mem_bytes 4 a (totalsState s src tgt extra) = read_mem_bytes 4 a s := by
  have h : ∀ b : BitVec 64, 6442450944 ≤ b.toNat → b.toNat + 4 ≤ 2 ^ 64 → mem_separate' a 4 b 4 :=
    fun b hb hc => by rw [mem_separate'.iff_omega]; omega
  simp only [totalsState, read_mem_bytes_of_w, rd_wr_sep (h 0x200000000#64 (by decide) (by decide)),
    rd_wr_sep (h 0x180000010#64 (by decide) (by decide)), rd_wr_sep (h 0x18000000c#64 (by decide) (by decide))]

private theorem totals_field (s : ArmState) (src tgt extra : BitVec 32) (i : Nat) (hi : i < 2 ^ 28) :
    let s' := totalsState s src tgt extra
    tyTag 0x30000#64 i s' = tyTag 0x30000#64 i s ∧ tyLeft 0x30000#64 i s' = tyLeft 0x30000#64 i s ∧
    tyRight 0x30000#64 i s' = tyRight 0x30000#64 i s ∧ tyWidth 0x30000#64 i s' = tyWidth 0x30000#64 i s := by
  simp only [tyTag, tyLeft, tyRight, tyWidth, entryAddr]
  refine ⟨totals_read _ _ _ _ _ ?_, totals_read _ _ _ _ _ ?_, totals_read _ _ _ _ _ ?_, totals_read _ _ _ _ _ ?_⟩
  all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega

private theorem totals_tyAt (s : ArmState) (src tgt extra : BitVec 32) {len : Nat} (hl : len < 2 ^ 28)
    (A : Ty) (i : Nat) (h : TyAt 0x30000#64 len s i A) :
    TyAt 0x30000#64 len (totalsState s src tgt extra) i A := by
  induction A generalizing i with
  | unit =>
    obtain ⟨ht, -, -, hw⟩ := totals_field s src tgt extra i (Nat.lt_trans h.lt hl)
    rw [TyAt, ht, hw]; exact h
  | sum A B iha ihb | prod A B iha ihb =>
    obtain ⟨ht, hl', hr, hw⟩ := totals_field s src tgt extra i (Nat.lt_trans h.lt hl)
    rw [TyAt, ht, hl', hr, hw]; rw [TyAt] at h
    obtain ⟨hi, tag, fit, width, left, right⟩ := h
    exact ⟨hi, tag, fit, width, iha _ left, ihb _ right⟩

private theorem totals_witness (E : List (Nat × Nat × Nat × Nat)) (capacity len : BitVec 64)
    (hl : len.toNat ≤ capacity.toNat → len.toNat < 2 ^ 28) (src tgt extra : BitVec 32) :
    ∃ s : ArmState, (∀ a, read_mem_bytes 4 a s = Memory.read_bytes 4 a (arenaMem E)) ∧
      let s' := totalsState s src tgt extra
      TotalCellsPre s' ∧ r (.GPR 0#5) s' = 0x30000#64 ∧ r (.GPR 1#5) s' = capacity ∧
      r (.GPR 2#5) s' = len ∧ nodeSrc (r (.GPR 3#5) s') s' = src ∧
      nodeTgt (r (.GPR 3#5) s') s' = tgt ∧ extraCellsAt (r (.GPR 4#5) s') s' = extra := by
  obtain ⟨s, ⟨hpc, hprog, hsp, herr⟩, x0, x1, x2, x3, x4, sp, hm⟩ :=
    ty_witness entry_r4s_total_cells capacity len 0x180000000#64 E
  refine ⟨s, hm, ?_⟩; simp only [read_pc, read_err] at hpc herr
  simp (config := {decide := true}) only [totalsState, nodeSrc, nodeTgt, extraCellsAt,
    r_of_w_different, r_of_write_mem_bytes, read_mem_bytes_of_w, x0, x1, x2, x3, x4,
    read_mem_bytes_write_mem_bytes_self (by decide : 4 ≤ 2 ^ 64), BitVec.reduceAdd,
    rd_wr_sep (by decide +kernel : mem_separate' 0x18000000c#64 4 0x200000000#64 4),
    rd_wr_sep (by decide +kernel : mem_separate' 0x180000010#64 4 0x200000000#64 4),
    rd_wr_sep (by decide +kernel : mem_separate' 0x18000000c#64 4 0x180000010#64 4), and_true]
  refine ⟨⟨by simp (config := {decide := true}) only [read_pc, r_of_w_different, r_of_write_mem_bytes, hpc],
      by simp only [w_program, write_mem_bytes_program, hprog],
      CheckSPAlignment_of_r_sp_eq (by simp (config := {decide := true}) only [r_of_w_different, r_of_write_mem_bytes]) hsp,
      by simp (config := {decide := true}) only [read_err, r_of_w_different, r_of_write_mem_bytes, herr]⟩,
    ?_, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) only [r_of_w_same, r_of_w_different, r_of_write_mem_bytes,
      x0, x1, x2, x3, x4, sp, mem_separate'.iff_omega, BitVec.reduceSub, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
  simp only [true_and, or_false]; intro hcap; have := hl hcap; omega

structure TypedTotals (A B : Ty) (extra : BitVec 32) (s : ArmState) : Prop extends
    TotalCellsPre s where
  len : (r (.GPR 2#5) s).toNat ≤ (r (.GPR 1#5) s).toNat
  src : TyAt (r (.GPR 0#5) s) (r (.GPR 2#5) s).toNat s (nodeSrc (r (.GPR 3#5) s) s).toNat A
  tgt : TyAt (r (.GPR 0#5) s) (r (.GPR 2#5) s).toNat s (nodeTgt (r (.GPR 3#5) s) s).toNat B
  bounds_value : extraCellsAt (r (.GPR 4#5) s) s = extra

private theorem typed_totals_witness (A B : Ty) (extra : BitVec 32) (E : List (Nat × Nat × Nat × Nat))
    (hl : E.length < 2 ^ 28) (src tgt : Nat) (hsrc : src < E.length) (htgt : tgt < E.length)
    (h : ∀ s, (∀ a, read_mem_bytes 4 a s = Memory.read_bytes 4 a (arenaMem E)) →
      TyAt 0x30000#64 E.length s src A ∧ TyAt 0x30000#64 E.length s tgt B) :
    ∃ s, TypedTotals A B extra s := by
  have hn : (BitVec.ofNat 64 E.length).toNat = E.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s, hm, hp, h0, h1, h2, hs, ht, he⟩ := totals_witness E (BitVec.ofNat 64 E.length)
    (BitVec.ofNat 64 E.length) (by omega) (BitVec.ofNat 32 src) (BitVec.ofNat 32 tgt) extra
  obtain ⟨ha, hb⟩ := h s hm
  refine ⟨_, hp, by rw [h1, h2]; exact Nat.le_refl _, ?_, ?_, he⟩
  · rw [h0, h2, hs, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact totals_tyAt _ _ _ _ hl _ _ ha
  · rw [h0, h2, ht, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact totals_tyAt _ _ _ _ hl _ _ hb

private theorem totals_arena (A B : Ty) (extra : BitVec 32) (hA : A.bitSize < 2 ^ 32)
    (hB : B.bitSize < 2 ^ 32) (hn : nodes A + nodes B < 2 ^ 28) : ∃ s, TypedTotals A B extra s := by
  let E := arena A 0 ++ arena B (nodes A)
  have hl : E.length = nodes A + nodes B := by simp only [E, List.length_append, arena_length]
  have ha : 0 < nodes A := by cases A <;> simp [nodes]
  have hb : 0 < nodes B := by cases B <;> simp [nodes]
  refine typed_totals_witness A B extra E (by omega) (0 + nodes A - 1) (nodes A + nodes B - 1) (by omega) (by omega)
    (fun s hm => ⟨arena_tyAt E (by omega) s hm A 0 (by omega) hA
        (fun k hk => by rw [Nat.zero_add]; exact getD_app_l _ (by rw [arena_length]; exact hk)),
      arena_tyAt E (by omega) s hm B (nodes A) (by omega) hB
        (fun k _ => by unfold E; rw [getD_app_r _ (by rw [arena_length]; omega), arena_length, Nat.add_sub_cancel_left])⟩)

theorem r4s_total_cells_pre_satisfiable (A B : Ty) (extra : BitVec 32)
    (hn : nodes A + nodes B < 2 ^ 28) (fit : A.bitSize + B.bitSize + extra.toNat < 2 ^ 32) :
    ∃ s, TypedTotals A B extra s ∧
      A.bitSize + B.bitSize + (extraCellsAt (r (.GPR 4#5) s) s).toNat < 2 ^ 32 := by
  obtain ⟨s, h⟩ := totals_arena A B extra (by omega) (by omega) hn
  exact ⟨s, h, by rw [h.bounds_value]; exact fit⟩

theorem r4s_total_cells_overflow_pre_satisfiable (A B : Ty) (extra : BitVec 32)
    (hA : A.bitSize < 2 ^ 32) (hB : B.bitSize < 2 ^ 32) (hn : nodes A + nodes B < 2 ^ 28)
    (ovf : 2 ^ 32 ≤ A.bitSize + B.bitSize + extra.toNat) :
    ∃ s, TypedTotals A B extra s ∧
      2 ^ 32 ≤ A.bitSize + B.bitSize + (extraCellsAt (r (.GPR 4#5) s) s).toNat := by
  obtain ⟨s, h⟩ := totals_arena A B extra hA hB hn; exact ⟨s, h, by rw [h.bounds_value]; exact ovf⟩

theorem r4s_total_cells_oob_pre_satisfiable (capacity len : BitVec 64) (ho : capacity.toNat < len.toNat) :
    ∃ s, TotalCellsPre s ∧ r (.GPR 1#5) s = capacity ∧ r (.GPR 2#5) s = len ∧
      (r (.GPR 1#5) s).toNat < (r (.GPR 2#5) s).toNat := by
  obtain ⟨s, -, hp, -, h1, h2, -⟩ := totals_witness [] capacity len (by omega) 0#32 0#32 0#32
  exact ⟨_, hp, h1, h2, by rw [h1, h2]; exact ho⟩

private def wordArena : List (Nat × Nat × Nat × Nat) :=
  List.ofFn fun i : Fin 33 =>
    if i.val = 0 then (0, 0, 0, 0)
    else (if i.val = 1 then 1 else 2, i.val - 1, i.val - 1, 2 ^ (i.val - 1))

private theorem wordArena_tyAt (s : ArmState)
    (hm : ∀ a, read_mem_bytes 4 a s = Memory.read_bytes 4 a (arenaMem wordArena))
    (n : Nat) (hn : n ≤ 31) : TyAt 0x30000#64 wordArena.length s (n + 1) (Ty.word n) := by
  have hl : wordArena.length = 33 := List.length_ofFn
  have hu : TyAt 0x30000#64 wordArena.length s 0 .unit := by
    obtain ⟨ht, -, -, hw⟩ := arenaMem_field wordArena (by omega) 0 (by omega)
    exact ⟨by omega, by rw [tyTag, hm, ht]; rfl, by rw [tyWidth, hm, hw]; rfl⟩
  induction n with
  | zero =>
    obtain ⟨ht, hL, hR, hw⟩ := arenaMem_field wordArena (by omega) 1 (by omega)
    rw [Ty.word, Ty.two, TyAt, tyTag, tyLeft, tyRight, tyWidth, hm, hm, hm, hm, ht, hL, hR, hw]
    exact ⟨by omega, rfl, by decide, rfl, hu, hu⟩
  | succ n ih =>
    obtain ⟨ht, hL, hR, hw⟩ := arenaMem_field wordArena (by omega) (n + 1 + 1) (by omega)
    have hE : wordArena.getD (n + 1 + 1) (0, 0, 0, 0) = (2, n + 1, n + 1, 2 ^ (n + 1)) := by
      unfold wordArena; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by omega)]; simp
    have hpow : (Ty.prod (Ty.word n) (Ty.word n)).bitSize = 2 ^ (n + 1) := Ty.word_bitSize (n + 1)
    have hidx : (BitVec.ofNat 32 (n + 1)).toNat = n + 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [hE, field] at ht hL hR hw
    rw [Ty.word, TyAt, tyTag, tyLeft, tyRight, tyWidth, hm, hm, hm, hm, ht, hL, hR, hw, hpow, hidx]
    exact ⟨by omega, rfl, Nat.pow_lt_pow_right (by decide) (by omega), rfl, ih (by omega), ih (by omega)⟩

theorem r4s_total_cells_width_overflow_pre_satisfiable (extra : BitVec 32) :
    ∃ s, TypedTotals (Ty.word 31) (Ty.word 31) extra s ∧
      2 ^ 32 ≤ (Ty.word 31).bitSize + (Ty.word 31).bitSize := by
  have hl : wordArena.length = 33 := List.length_ofFn
  obtain ⟨s, h⟩ := typed_totals_witness (Ty.word 31) (Ty.word 31) extra wordArena
    (by omega) 32 32 (by omega) (by omega) (fun s hm => let hw := wordArena_tyAt s hm 31 (by decide); ⟨hw, hw⟩)
  exact ⟨s, h, by rw [Ty.word_bitSize]; decide⟩

theorem r4s_total_cells_invalid_type_pre_satisfiable (target : Bool) (idx tag : BitVec 32)
    (hi : 0 < idx.toNat) (ht : 2 < tag.toNat) :
    ∃ s, TotalCellsPre s ∧ (r (.GPR 2#5) s).toNat ≤ (r (.GPR 1#5) s).toNat ∧
      nodeSrc (r (.GPR 3#5) s) s = (if target then 0#32 else idx) ∧
      nodeTgt (r (.GPR 3#5) s) s = (if target then idx else 0#32) ∧
      tyTag (r (.GPR 0#5) s) 1 s = tag ∧
      InvalidType s ((if target then 30 else 22) + if idx.toNat < 2 then 4 else 0) := by
  let E := [(0, 0, 0, 0), (tag.toNat, 0, 0, 0)]
  let src := if target then 0#32 else idx; let tgt := if target then idx else 0#32
  obtain ⟨s, hm, hp, h0, h1, h2, hs, htgt, -⟩ := totals_witness E 2#64 2#64 (by decide) src tgt 0#32
  have hgood : tyTag 0x30000#64 0 (totalsState s src tgt 0#32) = 0#32 := by
    rw [(totals_field s src tgt 0#32 0 (by decide)).1, tyTag, hm, (arenaMem_field E (by simp [E]) 0 (by simp [E])).1]; rfl
  have hbad : tyTag 0x30000#64 1 (totalsState s src tgt 0#32) = tag := by
    rw [(totals_field s src tgt 0#32 1 (by decide)).1, tyTag, hm, (arenaMem_field E (by simp [E]) 1 (by simp [E])).1]
    change BitVec.ofNat 32 tag.toNat = tag; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, hp, by rw [h1, h2]; decide, hs, htgt, by rw [h0]; exact hbad, ?_⟩
  simp only [InvalidType, h0, h2, hs, htgt, show (2#64).toNat = 2 from rfl]
  cases target <;> by_cases hx : idx.toNat < 2
  all_goals
    simp only [src, tgt, ↓reduceIte, Bool.false_eq_true] at hbad hgood
    simp only [src, tgt, hx, ↓reduceIte, Bool.false_eq_true, Nat.reduceAdd,
      show (0#32).toNat = 0 from rfl, hgood, true_and, false_and, or_false]
  all_goals first | (rw [show idx.toNat = 1 by omega, hbad]; omega) | omega

end SimplicityBin.BitMachinePrims
