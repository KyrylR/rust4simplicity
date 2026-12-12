import SimplicityBin.CoreJets
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.StaticAnalysis

/-! # Bit Machine cell primitives and static-analysis totals

`bin-abi` exports the cell accessors of `simplicity_core::bit_machine` and the static-analysis
totals of `simplicity_core::analysis`:

* `r4s_get_bit(cells, len, pos, out)` and `r4s_set_bit(cells, len, pos, bit)` (`cells` in
  `x0`, `len` in `x1`, `pos` in `w2`, `out`/`bit` in `x3`/`w3`). The cell array is MSB-first:
  cell `pos` is bit `7 - pos % 8` of byte `pos / 8` (`cellBit`), as in the shared
  `Verification/Jets.lean` `bitAt`. `CellsAt cells start cs s` relates the bytes to a `Spec`
  Bit Machine cell list `cs : List BitMachine.Cell` exactly as `CellsMatch` does: every
  defined cell `some b` is the bit there, `none` padding is unconstrained. In range
  (`pos / 8 < len`) `get_bit` stores the cell to `*out` and `set_bit` writes `bit & 1` to it
  and keeps every other cell, so `cs` becomes `cs.set pos (some bit)`; both return `0`.
  The bit read selects the branch of `BitMachine.exec` for a defined read cursor, and the
  new cell agrees with `BitMachine.exec` of a one-cell write in any context.
  Out of range both return `ExecError::OutOfBounds = 1` and change no memory.
* `r4s_is_consensus_cost_valid(cost)`: `cost ≤ CONSENSUS_MAX_COST = 4_000_050_000`. With
  `cost` the `u32`-saturated `Spec` bound `min (costBound jc t) (2^32 - 1)` it decides
  `costBound jc t ≤ 4_000_050_000`.
* `r4s_total_frames(b, out)` stores `IO_EXTRA_FRAMES + b.extra_frames`, the `Spec`
  `totalFrames t`, or returns `AnalysisError::Overflow = 6` when that does not fit a `u32`.
* `r4s_total_cells(tys, tys_len, ty_len, node, b, out)` stores
  `src.bit_width + tgt.bit_width + b.extra_cells`, the `Spec` `totalCells t`, or returns
  `AnalysisError::OutOfBounds = 1` (`tys_len < ty_len`), `InvalidType = 2` (a type index at
  or past `ty_len`, or a tag above `TY_PROD`) or `Overflow = 6`.

Every path is a fixed instruction sequence, stepped with the generated `stepi_eq_0x…`
theorems as in `Types.lean`; every theorem states the whole register and memory frame and has
a `_pre_satisfiable` witness. -/

namespace SimplicityBin.BitMachinePrims

open BitVec Simplicity Simplicity.StaticAnalysis SimplicityBin.Program.Sha256
  SimplicityBin.Types SimplicityBin.CoreJets

/- In this file only, read back stores through the kernel-checked `ByteMem` lemmas instead
of the corresponding LNSym lemmas, which rely on an external solver. -/
attribute [-state_simp_rules] read_mem_bytes_of_write_mem_bytes_same
  Memory.read_bytes_write_bytes_same
attribute [-memory_rules] read_mem_bytes_of_write_mem_bytes_same
attribute [local state_simp_rules] read_mem_bytes_write_mem_bytes_self

/-! ## MSB-first cells -/

/-- Cell `pos` of the MSB-first cell array at `cells` in `s`: bit `7 - pos % 8` of byte
`pos / 8`. -/
def cellBit (cells : BitVec 64) (pos : Nat) (s : ArmState) : Bool :=
  (read_mem_bytes 1 (cells + BitVec.ofNat 64 (pos / 8)) s).getLsbD (7 - pos % 8)

/-- The cells of the array at `cells` from cell `start` on hold the `Spec` Bit Machine cells
`cs` in `s`: every defined cell `some b` is `b`, undefined (`none`) cells are unconstrained. -/
def CellsAt (cells : BitVec 64) (start : Nat) (cs : List BitMachine.Cell) (s : ArmState) :
    Prop :=
  ∀ (k : Nat), k < cs.length → ∀ (b : Bool), cs[k]? = some (some b) →
    cellBit cells (start + k) s = b

/-! ## The instructions `rustc` selected -/

theorem mask61 : (2305843009213693951#64) = allOnes 64 >>> 3 := by decide +kernel

/-- `lsr x9, x8, #3` of the zero-extended `w2` (as LNSym's `ubfm` leaves it) is `pos / 8`. -/
theorem lsr3 (v : BitVec 32) :
    (setWidth 64 v).rotateRight 3 &&& 18446744073709551615#64 &&& 2305843009213693951#64 =
      BitVec.ofNat 64 (v.toNat / 8) := by
  have h : (setWidth 64 v).rotateRight 3 &&& 18446744073709551615#64 &&&
      2305843009213693951#64 = setWidth 64 v >>> 3 := by
    rw [mask61, mask_all]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_and, getLsbD_rotateRight, getLsbD_ushiftRight, getLsbD_allOnes,
      getLsbD_setWidth]
    by_cases h : i < 61
    · have h1 : i < 64 - 3 % 64 := by omega
      have h2 : 3 + i < 64 := by omega
      simp only [h1, h2, hi, decide_true, ite_true, Bool.and_true, Bool.true_and, Nat.reduceMod]
    · have h1 : ¬ i < 64 - 3 % 64 := by omega
      have h2 : ¬ 3 + i < 64 := by omega
      simp only [h1, h2, hi, decide_true, decide_false, ite_false, Bool.and_false,
        Bool.false_and, Bool.and_true]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_ushiftRight, toNat_sw64, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The register offset of `ldrb`/`strb wT, [xN, xM]` (`lsl #0`). -/
theorem lsl0_eq (x : BitVec 64) : setWidth 64 (setWidth 64 x ++ 0#0) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    Nat.sub_zero, Nat.not_lt_zero, ite_false]

theorem div8_toNat (v : BitVec 32) : (BitVec.ofNat 64 (v.toNat / 8)).toNat = v.toNat / 8 := by
  have := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-- `bic wD, #7, wPos` as a shift amount: `7 - pos % 8`. -/
theorem shamt (p : BitVec 32) :
    (BitVec.ofInt 6 ((7#32 &&& ~~~p).toInt % 32)).toNat = 7 - p.toNat % 8 := by
  have hp := p.isLt
  have h1 : (7#32 &&& ~~~p).toNat = 7 - p.toNat % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_not, Nat.and_comm,
      show (7#32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_of_lt (by rw [h1]; omega), h1]
  omega

/-- `and xD, xPos, #7` as a shift amount: `pos % 8`. -/
theorem shamt_lo (p : BitVec 32) :
    (BitVec.ofInt 6 ((p &&& 7#32).toInt % 32)).toNat = p.toNat % 8 := by
  have hp := p.isLt
  have h1 : (p &&& 7#32).toNat = p.toNat % 8 := by
    rw [BitVec.toNat_and, show (7#32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_of_lt (by rw [h1]; omega), h1]
  omega

/-- `get_bit`'s `lsr` and `and #1`: the selected bit of the loaded byte. -/
theorem get_bit_val (byte : BitVec (1 * 8)) (p : BitVec 32) :
    (setWidth 32 byte).ushiftRight (BitVec.ofInt 6 ((7#32 &&& ~~~p).toInt % 32)).toNat &&& 1#32 =
      if byte.getLsbD (7 - p.toNat % 8) then 1#32 else 0#32 := by
  rw [shamt]
  have hk : 7 - p.toNat % 8 < 8 := by omega
  generalize 7 - p.toNat % 8 = k at hk ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h0 : i = 0
  · subst h0
    cases hb : byte.getLsbD k <;> simp [hb, show k < 32 by omega]
  · cases hb : byte.getLsbD k <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_one, h0]

theorem c128 : (128#32) = BitVec.twoPow 32 7 := by decide

/-- `set_bit`'s new byte: bit `7 - pos % 8` is `bit & 1`, the others are the old byte's. -/
theorem set_bit_byte (old : BitVec (1 * 8)) (p b : BitVec 32) (j : Nat) (hj : j < 8) :
    (setWidth 8 (setWidth 64 (setWidth 32 old) &&& setWidth 64 (~~~(128#32).ushiftRight
        (BitVec.ofInt 6 ((p &&& 7#32).toInt % 32)).toNat) |||
      setWidth 64 ((b &&& 1#32) <<< (BitVec.ofInt 6 ((7#32 &&& ~~~p).toInt % 32)).toNat))).getLsbD
        j =
    if j = 7 - p.toNat % 8 then b.getLsbD 0 else old.getLsbD j := by
  rw [shamt, shamt_lo, c128]
  have hk : p.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize p.toNat % 8 = k at hk ⊢
  simp only [getLsbD_setWidth, getLsbD_or, getLsbD_and, getLsbD_not, BitVec.ushiftRight_eq,
    getLsbD_ushiftRight, getLsbD_twoPow, getLsbD_shiftLeft, getLsbD_one]
  by_cases h : j = 7 - k
  · rw [ite_eq_left h]
    have h1 : decide (7 = k + j) = true := decide_eq_true (by omega)
    have h2 : decide (j < 7 - k) = false := decide_eq_false (by omega)
    have h3 : j - (7 - k) = 0 := by omega
    simp [h1, h2, h3, hj, show j < 32 by omega, show j < 64 by omega]
  · rw [ite_eq_right h]
    have h1 : decide (7 = k + j) = false := decide_eq_false (by omega)
    rcases (show j < 7 - k ∨ j - (7 - k) ≠ 0 by omega) with h2 | h2 <;>
      simp [h1, h2, hj, show j < 32 by omega, show j < 64 by omega]

/-- Two different byte addresses are separate one-byte regions. -/
theorem sep1 {a b : BitVec 64} (h : a ≠ b) : mem_separate' a 1 b 1 := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
  exact ⟨by unfold mem_legal'; omega, by unfold mem_legal'; omega, by omega⟩

/-- Distinct in-range byte indices of the array are distinct addresses. -/
theorem byte_addr_ne (cells : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : i ≠ j) : cells + BitVec.ofNat 64 i ≠ cells + BitVec.ofNat 64 j := by
  intro e
  apply h
  have := congrArg BitVec.toNat ((BitVec.add_right_inj cells).mp e)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this

theorem awc32_z0 (x z : BitVec 32) :
    (AddWithCarry x z 0#1).snd.z = if (x.toNat + z.toNat) % 2 ^ 32 = 0 then 1#1 else 0#1 := by
  have hx := x.isLt
  have hz := z.isLt
  simp only [AddWithCarry, make_pstate]
  split <;> split <;> rename_i h1 h2
  · rfl
  · exfalso; apply h2
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceAdd, BitVec.zero_eq] at this hx hz ⊢
    omega
  · exfalso; apply h1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceAdd, BitVec.zero_eq] at hx hz h2 ⊢
    omega
  · rfl

/-- `cmn wN, #3` then `b.hi`: `wN + 2` overflows a `u32`. -/
theorem cmn3_hi (v : BitVec 32) :
    ((AddWithCarry v 3#32 0#1).snd.c = 1#1 ∧ (AddWithCarry v 3#32 0#1).snd.z = 0#1) ↔
      4294967293 < v.toNat := by
  have hv := v.isLt
  rw [awc32_c0, awc32_z0, show (3#32).toNat = 3 from rfl]
  simp only [Nat.reducePow] at hv ⊢
  constructor
  · rintro ⟨hc, hz⟩
    split at hc <;> split at hz <;> first | omega | exact absurd hc (by decide) |
      exact absurd hz (by decide)
  · intro h
    refine ⟨?_, ?_⟩ <;> split <;> first | rfl | omega

/-- `cmp w0, #0xee6beb51` then `cset w0, lo`: `w0 ≤ CONSENSUS_MAX_COST`. -/
theorem cost_bits (x : BitVec 32) :
    setWidth 64 (if decide ((AddWithCarry x 294917294#32 1#1).snd.c = 1#1) = true then 0#32
      else 1#32) = if x.toNat ≤ 4000050000 then 1#64 else 0#64 := by
  have hx := x.isLt
  rw [awc32_c, show (294917294#32).toNat = 294917294 from rfl]
  by_cases h : x.toNat ≤ 4000050000
  · have hc : ¬ 2 ^ 32 ≤ x.toNat + 294917294 + 1 := by omega
    simp only [hc, h, ↓reduceIte]
    decide
  · have hc : 2 ^ 32 ≤ x.toNat + 294917294 + 1 := by omega
    simp only [hc, h, ↓reduceIte]
    decide

/-! ## `r4s_get_bit` -/

set_option maxHeartbeats 0 in
/-- **`r4s_get_bit` in range** (`pos / 8 < len`) returns `0` and stores cell `pos` to
`*out` (`1` or `0`): 13 instructions. -/
theorem r4s_get_bit_ok (s0 sf : ArmState) (h_entry : Entry get_bit_program entry_r4s_get_bit s0)
    (h_pos : (w32 2#5 s0).toNat / 8 < (r (.GPR 1#5) s0).toNat)
    (h_run : sf = run 13 s0) :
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
  simp only [read_pc, read_err, entry_r4s_get_bit] at hpc herr
  simp only [w32] at h_pos
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    get_bit_program.stepi_eq_0x10c08, get_bit_program.stepi_eq_0x10c0c,
    get_bit_program.stepi_eq_0x10c10, get_bit_program.stepi_eq_0x10c14,
    get_bit_program.stepi_eq_0x10c18, get_bit_program.stepi_eq_0x10c1c,
    get_bit_program.stepi_eq_0x10c20, get_bit_program.stepi_eq_0x10c24,
    get_bit_program.stepi_eq_0x10c28, get_bit_program.stepi_eq_0x10c2c,
    get_bit_program.stepi_eq_0x10c30, get_bit_program.stepi_eq_0x10c34,
    get_bit_program.stepi_eq_0x10c38,
    state_simp_rules, lsr3, cmp_hi, div8_toNat, h_pos, decide_true, ↓reduceIte] at h_run
  rw (config := { transparency := .default }) [lsl0_eq] at h_run
  simp (config := {decide := true}) only [setWidth_setWidth_of_le, setWidth_and,
    BitVec.reduceSetWidth] at h_run
  simp only [BitVec.setWidth_eq, get_bit_val] at h_run
  have hout : read_mem_bytes 4 (r (.GPR 3#5) s0) sf =
      (if cellBit (r (.GPR 0#5) s0) (w32 2#5 s0).toNat s0 then 1#32 else 0#32) := by
    rw [h_run]
    simp only [read_mem_bytes_of_w, read_mem_bytes_write_mem_bytes_self (by decide : 4 ≤ 2 ^ 64),
      cellBit, w32]
    rfl
  refine ⟨?err, ?x0, hout, ?spec, ?branch, ?pc, ?regs, ?mem⟩
  case branch =>
    intro m p q b rest hnext hc
    rw [hnext] at hc
    have hb := hc 0 (by simp) b rfl
    rw [Nat.add_zero] at hb
    rw [hout, hb]
    cases b
    · simpa using BitMachine.branch_false_correct p q m rest hnext
    · simpa using BitMachine.branch_true_correct p q m rest hnext
  case spec =>
    intro cs b hcs hb
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hb
    have := hcs _ hk b hb
    rw [Nat.zero_add] at this
    rw [hout, this]
  all_goals subst h_run
  case regs =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, h9, hN, hZ, hC, hV, hPC⟩ := hf
    simp only [state_simp_rules, ne_eq, h0, h8, h9, hN, hZ, hC, hV, hPC, not_false_eq_true]
  case mem =>
    intro n a hsep
    have h : mem_separate' a n (r (.GPR 3#5) s0) 4 := hsep.get 0 1
    simp only [read_mem_bytes_of_w, rd_wr_sep h]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

set_option maxHeartbeats 0 in
/-- **`r4s_get_bit` out of range** (`len ≤ pos / 8`) returns `ExecError::OutOfBounds = 1` and
changes no memory: 6 instructions. -/
theorem r4s_get_bit_oob (s0 sf : ArmState) (h_entry : Entry get_bit_program entry_r4s_get_bit s0)
    (h_oob : (r (.GPR 1#5) s0).toNat ≤ (w32 2#5 s0).toNat / 8)
    (h_run : sf = run 6 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 1#64 ∧ read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .FLAG .N, .FLAG .Z, .FLAG .C,
      .FLAG .V, .PC] (sf, s0) ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_get_bit] at hpc herr
  have hn : ¬ (setWidth 32 (r (.GPR 2#5) s0)).toNat / 8 < (r (.GPR 1#5) s0).toNat := by
    simp only [w32] at h_oob; omega
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    get_bit_program.stepi_eq_0x10c08, get_bit_program.stepi_eq_0x10c0c,
    get_bit_program.stepi_eq_0x10c10, get_bit_program.stepi_eq_0x10c14,
    get_bit_program.stepi_eq_0x10c3c, get_bit_program.stepi_eq_0x10c40,
    state_simp_rules, lsr3, cmp_hi, div8_toNat, hn, decide_false, ↓reduceIte] at h_run
  subst h_run
  refine ⟨?err, ?x0, ?pc, ?regs, ?mem⟩
  case regs =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, h9, hN, hZ, hC, hV, hPC⟩ := hf
    simp only [state_simp_rules, ne_eq, h0, h8, h9, hN, hZ, hC, hV, hPC, not_false_eq_true]
  case mem => intro n a; simp only [read_mem_bytes_of_w]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

/-! ## `r4s_set_bit` -/

set_option maxHeartbeats 0 in
/-- **`r4s_set_bit` in range** (`pos / 8 < len`) returns `0`, sets cell `pos` to `bit & 1`
and keeps every other cell of the array, so the `Spec` cells `cs` it holds become
`cs.set pos (some (bit & 1 ≠ 0))`; it writes only the byte `pos / 8`: 18 instructions. -/
theorem r4s_set_bit_ok (s0 sf : ArmState) (h_entry : Entry set_bit_program entry_r4s_set_bit s0)
    (h_pos : (w32 2#5 s0).toNat / 8 < (r (.GPR 1#5) s0).toNat)
    (h_run : sf = run 18 s0) :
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
    MEM_UNCHANGED_EXCEPT [(r (.GPR 0#5) s0 + BitVec.ofNat 64 ((w32 2#5 s0).toNat / 8), 1)]
      (sf, s0) := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_set_bit] at hpc herr
  simp only [w32] at h_pos ⊢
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
    state_simp_rules, lsr3, cmp_hi, div8_toNat, h_pos, decide_true, ↓reduceIte] at h_run
  rw (config := { transparency := .default }) [lsl0_eq] at h_run
  simp (config := {decide := true}) only [setWidth_setWidth_of_le, setWidth_and,
    BitVec.reduceSetWidth] at h_run
  simp only [BitVec.setWidth_eq] at h_run
  have hl := (r (.GPR 1#5) s0).isLt
  have hcell : ∀ q, q / 8 < (r (.GPR 1#5) s0).toNat →
      cellBit (r (.GPR 0#5) s0) q sf =
        if q = (setWidth 32 (r (.GPR 2#5) s0)).toNat then (setWidth 32 (r (.GPR 3#5) s0)).getLsbD 0
        else cellBit (r (.GPR 0#5) s0) q s0 := by
    intro q hq
    rw [h_run]
    simp only [cellBit, read_mem_bytes_of_w]
    by_cases hb : q / 8 = (setWidth 32 (r (.GPR 2#5) s0)).toNat / 8
    · rw [hb, read_mem_bytes_write_mem_bytes_self (by decide : 1 ≤ 2 ^ 64),
        set_bit_byte _ _ _ _ (by omega)]
      by_cases hqp : q = (setWidth 32 (r (.GPR 2#5) s0)).toNat
      · subst hqp; simp
      · have : 7 - q % 8 ≠ 7 - (setWidth 32 (r (.GPR 2#5) s0)).toNat % 8 := by omega
        rw [ite_eq_right this, ite_eq_right hqp]
    · have hne := byte_addr_ne (r (.GPR 0#5) s0) (by omega) (by omega) hb
      have hqp : q ≠ (setWidth 32 (r (.GPR 2#5) s0)).toNat := fun e => hb (by rw [e])
      rw [rd_wr_sep (sep1 hne), ite_eq_right hqp]
      simp only [read_mem_bytes_of_w]
  refine ⟨?err, ?x0, hcell, ?spec, ?write, ?pc, ?regs, ?mem⟩
  case write =>
    intro ctx
    rw [hcell _ h_pos, ite_eq_left rfl]
    exact BitMachine.write_correct _ ctx
  case spec =>
    intro cs hlen hcs k hk b hb
    rw [Nat.zero_add]
    rw [List.length_set] at hk
    rw [hcell k (by omega)]
    by_cases hkp : k = (setWidth 32 (r (.GPR 2#5) s0)).toNat
    · subst hkp
      rw [List.getElem?_set_self hk] at hb
      simp only [Option.some.injEq] at hb
      rw [ite_eq_left rfl]
      exact hb
    · rw [List.getElem?_set_ne (Ne.symm hkp)] at hb
      have := hcs k hk b hb
      rw [Nat.zero_add] at this
      rw [ite_eq_right hkp]
      exact this
  all_goals subst h_run
  case regs =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, h9, h10, h11, h12, h13, hN, hZ, hC, hV, hPC⟩ := hf
    simp only [state_simp_rules, ne_eq, h0, h8, h9, h10, h11, h12, h13, hN, hZ, hC, hV, hPC,
      not_false_eq_true]
  case mem =>
    intro n a hsep
    have h : mem_separate' a n (r (.GPR 0#5) s0 +
        BitVec.ofNat 64 ((setWidth 32 (r (.GPR 2#5) s0)).toNat / 8)) 1 := hsep.get 0 1
    simp only [read_mem_bytes_of_w, rd_wr_sep h]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

set_option maxHeartbeats 0 in
/-- **`r4s_set_bit` out of range** (`len ≤ pos / 8`) returns `ExecError::OutOfBounds = 1` and
changes no memory: 6 instructions. -/
theorem r4s_set_bit_oob (s0 sf : ArmState) (h_entry : Entry set_bit_program entry_r4s_set_bit s0)
    (h_oob : (r (.GPR 1#5) s0).toNat ≤ (w32 2#5 s0).toNat / 8)
    (h_run : sf = run 6 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 1#64 ∧ read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .FLAG .N, .FLAG .Z, .FLAG .C,
      .FLAG .V, .PC] (sf, s0) ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_set_bit] at hpc herr
  have hn : ¬ (setWidth 32 (r (.GPR 2#5) s0)).toNat / 8 < (r (.GPR 1#5) s0).toNat := by
    simp only [w32] at h_oob; omega
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    set_bit_program.stepi_eq_0x10d68, set_bit_program.stepi_eq_0x10d6c,
    set_bit_program.stepi_eq_0x10d70, set_bit_program.stepi_eq_0x10d74,
    set_bit_program.stepi_eq_0x10db0, set_bit_program.stepi_eq_0x10db4,
    state_simp_rules, lsr3, cmp_hi, div8_toNat, hn, decide_false, ↓reduceIte] at h_run
  subst h_run
  refine ⟨?err, ?x0, ?pc, ?regs, ?mem⟩
  case regs =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, h9, hN, hZ, hC, hV, hPC⟩ := hf
    simp only [state_simp_rules, ne_eq, h0, h8, h9, hN, hZ, hC, hV, hPC, not_false_eq_true]
  case mem => intro n a; simp only [read_mem_bytes_of_w]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

/-! ## `r4s_is_consensus_cost_valid` -/

set_option maxHeartbeats 0 in
/-- **`r4s_is_consensus_cost_valid`** returns `cost ≤ CONSENSUS_MAX_COST`; on the
`u32`-saturated `Spec` bound of a term it decides `costBound jc t ≤ 4_000_050_000`:
5 instructions. -/
theorem r4s_is_consensus_cost_valid_correct (s0 sf : ArmState)
    (h_entry : Entry is_consensus_cost_valid_program entry_r4s_is_consensus_cost_valid s0)
    (h_run : sf = run 5 s0) :
    read_err sf = .None ∧
    r (.GPR 0#5) sf = (if (w32 0#5 s0).toNat ≤ 4000050000 then 1#64 else 0#64) ∧
    (∀ {J : Ty → Ty → Type} (jc : JetCost J) {A B : Ty} (t : Term J A B),
      (w32 0#5 s0).toNat = min (costBound jc t) (2 ^ 32 - 1) →
      (r (.GPR 0#5) sf = 1#64 ↔ costBound jc t ≤ 4000050000)) ∧
    read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]
      (sf, s0) ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_is_consensus_cost_valid] at hpc herr
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    is_consensus_cost_valid_program.stepi_eq_0x10c44,
    is_consensus_cost_valid_program.stepi_eq_0x10c48,
    is_consensus_cost_valid_program.stepi_eq_0x10c4c,
    is_consensus_cost_valid_program.stepi_eq_0x10c50,
    is_consensus_cost_valid_program.stepi_eq_0x10c54,
    state_simp_rules] at h_run
  simp only [BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot,
    cost_bits] at h_run
  have hx0 : r (.GPR 0#5) sf = (if (w32 0#5 s0).toNat ≤ 4000050000 then 1#64 else 0#64) := by
    rw [h_run]; simp (config := {decide := true}) only [state_simp_rules]
  refine ⟨?err, hx0, ?spec, ?pc, ?regs, ?mem⟩
  case spec =>
    intro J jc A B t ht
    rw [hx0, ht]
    by_cases h : costBound jc t ≤ 4000050000
    · simp only [show min (costBound jc t) (2 ^ 32 - 1) ≤ 4000050000 by omega, h, ↓reduceIte]
    · simp only [show ¬ min (costBound jc t) (2 ^ 32 - 1) ≤ 4000050000 by omega, h, ↓reduceIte]
      decide
  all_goals subst h_run
  case regs =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, hN, hZ, hC, hV, hPC⟩ := hf
    simp only [state_simp_rules, ne_eq, h0, h8, hN, hZ, hC, hV, hPC, not_false_eq_true]
  case mem => intro n a; simp only [read_mem_bytes_of_w]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

/-! ## `r4s_total_frames` -/

/-- `b.extra_frames` of the `NodeBounds` at `b` (`#[repr(C)]`, offset 4). -/
def extraFramesAt (b : BitVec 64) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (b + 4#64) s

set_option maxHeartbeats 0 in
/-- **`r4s_total_frames` without overflow** (`b.extra_frames ≤ u32::MAX - 2`) returns `0` and
stores `IO_EXTRA_FRAMES + b.extra_frames`, the `Spec` `totalFrames t` of a term whose
`extraFrames t` is `b.extra_frames`: 7 instructions. -/
theorem r4s_total_frames_ok (s0 sf : ArmState)
    (h_entry : Entry total_frames_program entry_r4s_total_frames s0)
    (h_ok : (extraFramesAt (r (.GPR 0#5) s0) s0).toNat ≤ 4294967293)
    (h_run : sf = run 7 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 0#64 ∧
    (read_mem_bytes 4 (r (.GPR 1#5) s0) sf).toNat =
      (extraFramesAt (r (.GPR 0#5) s0) s0).toNat + 2 ∧
    (∀ {J : Ty → Ty → Type} {A B : Ty} (t : Term J A B),
      (extraFramesAt (r (.GPR 0#5) s0) s0).toNat = extraFrames t →
      (read_mem_bytes 4 (r (.GPR 1#5) s0) sf).toNat = totalFrames t) ∧
    read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]
      (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 1#5) s0, 4)] (sf, s0) := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_total_frames] at hpc herr
  simp only [extraFramesAt] at h_ok ⊢
  have hn : ¬ 4294967293 < (read_mem_bytes 4 (r (.GPR 0#5) s0 + 4#64) s0).toNat := by omega
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    total_frames_program.stepi_eq_0x10dec, total_frames_program.stepi_eq_0x10df0,
    total_frames_program.stepi_eq_0x10df4, total_frames_program.stepi_eq_0x10df8,
    total_frames_program.stepi_eq_0x10dfc, total_frames_program.stepi_eq_0x10e00,
    total_frames_program.stepi_eq_0x10e04,
    state_simp_rules, sw32_sw64, cmn3_hi, hn, decide_false, ↓reduceIte] at h_run
  have hout : (read_mem_bytes 4 (r (.GPR 1#5) s0) sf).toNat =
      (read_mem_bytes 4 (r (.GPR 0#5) s0 + 4#64) s0).toNat + 2 := by
    rw [h_run]
    simp only [read_mem_bytes_of_w, read_mem_bytes_write_mem_bytes_self (by decide : 4 ≤ 2 ^ 64),
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?err, ?x0, hout, ?spec, ?pc, ?regs, ?mem⟩
  case spec =>
    intro J A B t ht
    rw [hout, ht, totalFrames, ioExtraFrames, Nat.add_comm]
  all_goals subst h_run
  case regs =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, hN, hZ, hC, hV, hPC⟩ := hf
    simp only [state_simp_rules, ne_eq, h0, h8, hN, hZ, hC, hV, hPC, not_false_eq_true]
  case mem =>
    intro n a hsep
    have h : mem_separate' a n (r (.GPR 1#5) s0) 4 := hsep.get 0 1
    simp only [read_mem_bytes_of_w, rd_wr_sep h]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

set_option maxHeartbeats 0 in
/-- **`r4s_total_frames` on overflow** (`u32::MAX - 2 < b.extra_frames`, so `totalFrames t`
does not fit a `u32`) returns `AnalysisError::Overflow = 6` and changes no memory:
5 instructions. -/
theorem r4s_total_frames_overflow (s0 sf : ArmState)
    (h_entry : Entry total_frames_program entry_r4s_total_frames s0)
    (h_ovf : 4294967293 < (extraFramesAt (r (.GPR 0#5) s0) s0).toNat)
    (h_run : sf = run 5 s0) :
    read_err sf = .None ∧ r (.GPR 0#5) sf = 6#64 ∧
    (∀ {J : Ty → Ty → Type} {A B : Ty} (t : Term J A B),
      (extraFramesAt (r (.GPR 0#5) s0) s0).toNat = extraFrames t → 2 ^ 32 ≤ totalFrames t) ∧
    read_pc sf = r (.GPR 30#5) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]
      (sf, s0) ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨hpc, hprog, -, herr⟩ := h_entry
  simp only [read_pc, read_err, entry_r4s_total_frames] at hpc herr
  simp only [extraFramesAt] at h_ovf ⊢
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    total_frames_program.stepi_eq_0x10dec, total_frames_program.stepi_eq_0x10df0,
    total_frames_program.stepi_eq_0x10df4, total_frames_program.stepi_eq_0x10e08,
    total_frames_program.stepi_eq_0x10e0c,
    state_simp_rules, sw32_sw64, cmn3_hi, h_ovf, decide_true, ↓reduceIte] at h_run
  refine ⟨?err, ?x0, ?spec, ?pc, ?regs, ?mem⟩
  case spec =>
    intro J A B t ht
    rw [totalFrames, ioExtraFrames, ← ht]
    omega
  all_goals subst h_run
  case regs =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, hN, hZ, hC, hV, hPC⟩ := hf
    simp only [state_simp_rules, ne_eq, h0, h8, hN, hZ, hC, hV, hPC, not_false_eq_true]
  case mem => intro n a; simp only [read_mem_bytes_of_w]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr]

/-! ## `r4s_total_cells` -/

/-- `node.src_ty` of the `#[repr(C)]` `Node` at `node` (offset 12). -/
def nodeSrc (node : BitVec 64) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (node + 12#64) s

/-- `node.tgt_ty` (offset 16). -/
def nodeTgt (node : BitVec 64) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (node + 16#64) s

/-- `b.extra_cells` of the `NodeBounds` at `b` (offset 0). -/
def extraCellsAt (b : BitVec 64) (s : ArmState) : BitVec 32 := read_mem_bytes 4 b s

/-- Entry to `r4s_total_cells`: the arena `tys[..ty_len]`, the 32-byte `Node`, the 16-byte
`NodeBounds` and the 4-byte `*out` are each separate from the 16 bytes below `sp` that the
export saves `x30`/`x19` to. The arena is needed only if the slice length check passes. -/
structure TotalCellsPre (s : ArmState) : Prop extends
    Entry text_program entry_r4s_total_cells s where
  arena : (r (.GPR 2#5) s).toNat ≤ (r (.GPR 1#5) s).toNat →
    mem_separate' (r (.GPR 0#5) s) (16 * (r (.GPR 2#5) s).toNat)
      (r (.GPR 31#5) s - 16#64) 16
  node : mem_separate' (r (.GPR 3#5) s) 32 (r (.GPR 31#5) s - 16#64) 16
  bounds : mem_separate' (r (.GPR 4#5) s) 16 (r (.GPR 31#5) s - 16#64) 16
  out : mem_separate' (r (.GPR 5#5) s) 4 (r (.GPR 31#5) s - 16#64) 16

/-- Exit from `r4s_total_cells`: back at the return address with no error, `sp` aligned, and
among the registers only `x0`, `x8`–`x12`, `NZCV` and `pc` changed. -/
structure TotalCellsPost (s0 sf : ArmState) : Prop where
  err : read_err sf = .None
  pc : read_pc sf = r (.GPR 30#5) s0
  program : sf.program = text_program
  sp_aligned : CheckSPAlignment sf
  regs : REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5,
    .GPR 12#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0)

/-- A field of a region separate from the frame is separate from the frame. -/
theorem sub_sep {B F : BitVec 64} {n m : Nat} (h : mem_separate' B n F m) (c k : Nat)
    (hc : c + k ≤ n) : mem_separate' (B + BitVec.ofNat 64 c) k F m := by
  simp only [mem_separate'.iff_omega, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at h ⊢
  omega

theorem sub_sep0 {B F : BitVec 64} {n m : Nat} (h : mem_separate' B n F m) (k : Nat)
    (hc : k ≤ n) : mem_separate' B k F m := by
  simp only [mem_separate'.iff_omega] at h ⊢
  omega

/-- The packed `Ok(v)` of `total_cells`: `orr x8, x8, x9, lsl #32` over a cleared low word. -/
theorem pack_ok (T S : BitVec 32) :
    (setWidth 64 T).rotateRight 32 &&& 18446744069414584320#64 &&& 18446744073709551615#64 &&&
      4294901760#64 ||| setWidth 64 S <<< 32 ||| (0#64 ||| 0#64) = setWidth 64 S <<< 32 := by
  rw [BitVec.and_assoc, BitVec.and_assoc]
  simp only [BitVec.reduceAnd, BitVec.and_zero, BitVec.zero_or, BitVec.or_zero]

/-- … whose discriminant bit `0` is clear (`tbz w8, #0`). -/
theorem pack_ok_tag (v : BitVec 32) : setWidth 1 (setWidth 64 v <<< 32) = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst this
  simp

/-- … and the export recovers the sum (`lsr x8, x8, #32`, then `str w8`). -/
theorem pack_ok_val (v : BitVec 32) :
    setWidth 32 ((setWidth 64 v <<< 32).rotateRight 32 &&& 18446744073709551615#64 &&&
      4294967295#64) = v := by
  rw [mask_all, mask_lo32]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_setWidth, getLsbD_and, getLsbD_rotateRight, getLsbD_shiftLeft,
    getLsbD_ushiftRight, getLsbD_allOnes]
  have h1 : ¬ 32 + i < 32 := by omega
  have h2 : 32 + i < 64 := by omega
  have h3 : 32 + i - 32 = i := by omega
  have h4 : i < 64 := by omega
  simp only [Nat.reduceMod, Nat.reduceSub, h1, h2, h3, h4, hi, decide_true, decide_false,
    Bool.true_and, Bool.and_true, Bool.not_false, ite_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **`r4s_total_cells` in range and without overflow** (`ty_len ≤ tys_len`, `tys[src_ty] = A`,
`tys[tgt_ty] = B` and `A.bitSize + B.bitSize + b.extra_cells < 2^32`) returns `0` and stores
`A.bitSize + B.bitSize + b.extra_cells`, the `Spec` `totalCells t` of a term `t : A ⊢ B`
whose `extraCells t` is `b.extra_cells`: 43 instructions, `bl total_cells` included. -/
theorem r4s_total_cells_ok (s0 sf : ArmState) (A B : Ty) (h_pre : TotalCellsPre s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_src : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0
      (nodeSrc (r (.GPR 3#5) s0) s0).toNat A)
    (h_tgt : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0
      (nodeTgt (r (.GPR 3#5) s0) s0).toNat B)
    (h_fit : A.bitSize + B.bitSize + (extraCellsAt (r (.GPR 4#5) s0) s0).toNat < 2 ^ 32)
    (h_run : sf = run 43 s0) :
    TotalCellsPost s0 sf ∧ r (.GPR 0#5) sf = 0#64 ∧
    (read_mem_bytes 4 (r (.GPR 5#5) s0) sf).toNat =
      A.bitSize + B.bitSize + (extraCellsAt (r (.GPR 4#5) s0) s0).toNat ∧
    (∀ {J : Ty → Ty → Type} (t : Term J A B),
      (extraCellsAt (r (.GPR 4#5) s0) s0).toNat = extraCells t →
      (read_mem_bytes 4 (r (.GPR 5#5) s0) sf).toNat = totalCells t) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 5#5) s0, 4), (r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, h_arena, h_node, h_bounds, hout⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_total_cells] at hpc herr
  have h_arena := h_arena h_len
  rw [sub16] at h_arena h_node h_bounds hout
  have hal : Aligned (r (.GPR 31#5) s0 + 18446744073709551600#64) 4 :=
    SimplicityBin.SHA256.sp_aligned_add hsp _ (by decide)
  have hlA := h_src.lt
  have hlB := h_tgt.lt
  have htA := h_src.tag_le
  have htB := h_tgt.tag_le
  have hwA := h_src.width
  have hwB := h_tgt.width
  have hbA := h_src.bitSize_lt
  have hbB := h_tgt.bitSize_lt
  generalize hS : nodeSrc (r (.GPR 3#5) s0) s0 = sv at hlA htA hwA
  generalize hT : nodeTgt (r (.GPR 3#5) s0) s0 = tv at hlB htB hwB
  simp only [nodeSrc, nodeTgt, tyTag, tyWidth, entryAddr] at hS hT htA htB hwA hwB
  simp only [extraCellsAt] at h_fit ⊢
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have htA' := Nat.not_lt.mpr htA
  have htB' := Nat.not_lt.mpr htB
  have sS := sub_sep h_node 12 4 (by decide)
  have sT := sub_sep h_node 16 4 (by decide)
  have sE := sub_sep0 h_bounds 4 (by decide)
  have sAt := entry_sep h_arena hlA
  have sBt := entry_sep h_arena hlB
  have sAw := field_sep h_arena hlA 12 (by decide)
  have sBw := field_sep h_arena hlB 12 (by decide)
  have sO := hout.symm
  have hA' : (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64)
      s0).toNat = A.bitSize := by rw [hwA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbA]
  have hB' : (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64)
      s0).toNat = B.bitSize := by rw [hwB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbB]
  have hno1 : ¬ 2 ^ 32 ≤
      (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0).toNat +
      (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by
    omega
  have hno2 : ¬ 2 ^ 32 ≤ (read_mem_bytes 4 (r (.GPR 4#5) s0) s0).toNat +
      (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0 +
       read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by
    rw [BitVec.toNat_add]; omega
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
    text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14, text_program.stepi_eq_0x10e20,
    text_program.stepi_eq_0x10e24, text_program.stepi_eq_0x10e28, text_program.stepi_eq_0x10e2c,
    text_program.stepi_eq_0x10e30, text_program.stepi_eq_0x10e34, text_program.stepi_eq_0x10e38,
    text_program.stepi_eq_0x10e60, text_program.stepi_eq_0x10e64, text_program.stepi_eq_0x10e68,
    text_program.stepi_eq_0x10e6c, text_program.stepi_eq_0x10e70, text_program.stepi_eq_0x10e74,
    text_program.stepi_eq_0x10e78, text_program.stepi_eq_0x10e90, text_program.stepi_eq_0x10e94,
    text_program.stepi_eq_0x10e98, text_program.stepi_eq_0x10e9c, text_program.stepi_eq_0x10ea0,
    text_program.stepi_eq_0x10ea4, text_program.stepi_eq_0x10ea8, text_program.stepi_eq_0x10eac,
    text_program.stepi_eq_0x10eb0, text_program.stepi_eq_0x10eb4, text_program.stepi_eq_0x10eb8,
    text_program.stepi_eq_0x10ebc, text_program.stepi_eq_0x10e4c, text_program.stepi_eq_0x10e50,
    text_program.stepi_eq_0x10e54, text_program.stepi_eq_0x10e58, text_program.stepi_eq_0x10e5c,
    text_program.stepi_eq_0x10dc4, text_program.stepi_eq_0x10dc8, text_program.stepi_eq_0x10dd8,
    text_program.stepi_eq_0x10ddc, text_program.stepi_eq_0x10de0, text_program.stepi_eq_0x10de4,
    text_program.stepi_eq_0x10de8,
    state_simp_rules, cmp_hi, cmp_imm_hi _ 4294967293#32 2 (by decide), sw32_sw64, toNat_sw64,
    sw64_lsl4, adds_c, CheckSPAlignment_w_different_eq,
    CheckSPAlignment_write_mem_bytes_eq, CheckSPAlignment_of_w_sp,
    rd_wr_sep sS, rd_wr_sep sT, rd_wr_sep sE, rd_wr_sep sAt, rd_wr_sep sBt, rd_wr_sep sAw,
    rd_wr_sep sBw, rd_wr_sep sO,
    hsp, hal, hlen, hS, hT, hlA, hlB, htA', htB', hno1, hno2, pack_ok, pack_ok_tag, decide_false, decide_true,
    ↓reduceIte] at h_run
  have hval : (read_mem_bytes 4 (r (.GPR 5#5) s0) sf).toNat =
      A.bitSize + B.bitSize + (read_mem_bytes 4 (r (.GPR 4#5) s0) s0).toNat := by
    rw [h_run]
    simp (config := {decide := true}) only [state_simp_rules, pack_ok_val]
    rw [BitVec.toNat_add, BitVec.toNat_add, hA', hB']
    omega
  have hsp' : r (.GPR 31#5) s0 + 18446744073709551600#64 + 16#64 = r (.GPR 31#5) s0 :=
    sp_restore _
  refine ⟨⟨?err, ?pc, ?prog, ?sp, ?regs⟩, ?x0, hval, ?spec, ?mem⟩
  case spec =>
    intro J t ht
    rw [hval, ht, totalCells]
  all_goals subst h_run
  case regs =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, h9, h10, h11, h12, hN, hZ, hC, hV, hPC⟩ := hf
    by_cases h31 : f = .GPR 31#5
    · subst h31
      simp (config := {decide := true}) only [state_simp_rules, hsp']
    by_cases h19 : f = .GPR 19#5
    · subst h19
      simp (config := {decide := true}) only [state_simp_rules,
        SimplicityBin.SHA256.extractLsb'_append_hi64]
    by_cases h30 : f = .GPR 30#5
    · subst h30
      simp (config := {decide := true}) only [state_simp_rules,
        SimplicityBin.SHA256.extractLsb'_append_lo64]
    simp only [state_simp_rules, ne_eq, h0, h8, h9, h10, h11, h12, hN, hZ, hC, hV, hPC, h19, h30,
      h31, not_false_eq_true]
  case sp =>
    refine CheckSPAlignment_of_r_sp_eq ?_ hsp
    simp (config := {decide := true}) only [state_simp_rules, hsp']
  case mem =>
    intro n a hsep
    have h1 : mem_separate' a n (r (.GPR 5#5) s0) 4 := hsep.get 0 1
    have h2 : mem_separate' a n (r (.GPR 31#5) s0 - 16#64) 16 := hsep.get 0 2
    rw [sub16] at h2
    simp only [read_mem_bytes_of_w, rd_wr_sep h1, rd_wr_sep h2]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr, hprog,
    SimplicityBin.SHA256.extractLsb'_append_lo64]

/-- The packed `Err(e)` of `total_cells` keeps the target width in the high word. -/
theorem pack_err (T : BitVec 32) (c : BitVec 64) :
    (setWidth 64 T).rotateRight 32 &&& 18446744069414584320#64 &&& 18446744073709551615#64 &&&
      4294901760#64 ||| setWidth 64 T <<< 32 ||| c = setWidth 64 T <<< 32 ||| c := by
  rw [BitVec.and_assoc, BitVec.and_assoc]
  simp only [BitVec.reduceAnd, BitVec.and_zero, BitVec.zero_or]

theorem ovf_low (T : BitVec 32) : setWidth 32 (setWidth 64 T <<< 32 ||| 1537#64) = 1537#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- `Err(Overflow)` (`0x601` in the low word) has discriminant bit `0` set … -/
theorem ovf_tag (T : BitVec 32) : setWidth 1 (setWidth 64 T <<< 32 ||| 1537#64) = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst this
  simp

/-- … and `ubfx w0, w8, #8, #8` extracts the code `6`. -/
theorem ovf_code (T : BitVec 32) :
    setWidth 64 ((setWidth 32 (setWidth 64 T <<< 32 ||| 1537#64)).rotateRight 8) &&&
      4278190335#64 &&& 255#64 = 6#64 := by
  rw [ovf_low]
  decide

/-- `Err(OutOfBounds)` (`mov w8, #0x101`, packed and unpacked): the code `1`. -/
theorem cells_oob_code :
    setWidth 64 ((setWidth 32 (257#64 &&& 4294901760#64 ||| 0#64 <<< 32 |||
      (257#64 &&& 768#64 ||| 1#64))).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 1#64 := by
  decide +kernel

set_option hygiene false in
/-- Closes the postcondition of an `r4s_total_cells` error exit once `h_run` has been stepped
to the final state and substituted: `TotalCellsPost`, the result code, `*out` unchanged and
only the 16-byte frame below `sp` written. Uses `s0`, `hsp`, `hsp'`, `hout`, `herr` and
`hprog` from the context. -/
local macro "cells_err_exit" : tactic => `(tactic| (
  -- Positional goals (`err`, `pc`, `program`, `sp_aligned`, `regs`, `x0`, `*out`, memory):
  -- named holes would clash when a proof expands this macro in two branches.
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  rotate_left 3
  · refine CheckSPAlignment_of_r_sp_eq ?_ hsp
    simp (config := {decide := true}) only [state_simp_rules, hsp']
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
    obtain ⟨h0, h8, h9, h10, h11, h12, hN, hZ, hC, hV, hPC⟩ := hf
    by_cases h31 : f = .GPR 31#5
    · subst h31
      simp (config := {decide := true}) only [state_simp_rules, hsp']
    by_cases h19 : f = .GPR 19#5
    · subst h19
      simp (config := {decide := true}) only [state_simp_rules,
        SimplicityBin.SHA256.extractLsb'_append_hi64]
    by_cases h30 : f = .GPR 30#5
    · subst h30
      simp (config := {decide := true}) only [state_simp_rules,
        SimplicityBin.SHA256.extractLsb'_append_lo64]
    simp only [state_simp_rules, ne_eq, h0, h8, h9, h10, h11, h12, hN, hZ, hC, hV, hPC, h19, h30,
      h31, not_false_eq_true]
  rotate_left 1
  · simp only [read_mem_bytes_of_w, rd_wr_sep hout]
  · intro n a hsep
    have h2 : mem_separate' a n (r (.GPR 31#5) s0 - 16#64) 16 := hsep.get 0 1
    rw [sub16] at h2
    simp only [read_mem_bytes_of_w, rd_wr_sep h2]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr, hprog,
    SimplicityBin.SHA256.extractLsb'_append_lo64]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **`r4s_total_cells` with `tys_len < ty_len`** returns `AnalysisError::OutOfBounds = 1`,
leaves `*out` alone and writes only its 16-byte frame: 20 instructions. -/
theorem r4s_total_cells_oob (s0 sf : ArmState) (h_pre : TotalCellsPre s0)
    (h_oob : (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat)
    (h_run : sf = run 20 s0) :
    TotalCellsPost s0 sf ∧ r (.GPR 0#5) sf = 1#64 ∧
    read_mem_bytes 4 (r (.GPR 5#5) s0) sf = read_mem_bytes 4 (r (.GPR 5#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, -, -, -, hout⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_total_cells] at hpc herr
  rw [sub16] at hout
  have hal : Aligned (r (.GPR 31#5) s0 + 18446744073709551600#64) 4 :=
    SimplicityBin.SHA256.sp_aligned_add hsp _ (by decide)
  have hsp' : r (.GPR 31#5) s0 + 18446744073709551600#64 + 16#64 = r (.GPR 31#5) s0 :=
    sp_restore _
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
    text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14, text_program.stepi_eq_0x10e18,
    text_program.stepi_eq_0x10e1c, text_program.stepi_eq_0x10e40, text_program.stepi_eq_0x10e44,
    text_program.stepi_eq_0x10e48, text_program.stepi_eq_0x10e4c, text_program.stepi_eq_0x10e50,
    text_program.stepi_eq_0x10e54, text_program.stepi_eq_0x10e58, text_program.stepi_eq_0x10e5c,
    text_program.stepi_eq_0x10dc4, text_program.stepi_eq_0x10dc8, text_program.stepi_eq_0x10dcc,
    text_program.stepi_eq_0x10dd0, text_program.stepi_eq_0x10dd4,
    state_simp_rules, cmp_hi, CheckSPAlignment_w_different_eq, CheckSPAlignment_of_w_sp,
    cells_oob_code,
    hsp, hal, h_oob, decide_true, ↓reduceIte] at h_run
  subst h_run
  cells_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **`r4s_total_cells` on overflow** (in range, but `A.bitSize + B.bitSize + b.extra_cells`,
the `Spec` `totalCells t`, does not fit a `u32`) returns `AnalysisError::Overflow = 6`, leaves
`*out` alone and writes only its 16-byte frame: 37 instructions when already
`A.bitSize + B.bitSize` overflows, 40 otherwise. -/
theorem r4s_total_cells_overflow (s0 sf : ArmState) (A B : Ty) (h_pre : TotalCellsPre s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_src : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0
      (nodeSrc (r (.GPR 3#5) s0) s0).toNat A)
    (h_tgt : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0
      (nodeTgt (r (.GPR 3#5) s0) s0).toNat B)
    (h_ovf : 2 ^ 32 ≤ A.bitSize + B.bitSize + (extraCellsAt (r (.GPR 4#5) s0) s0).toNat)
    (h_run : sf = run (if 2 ^ 32 ≤ A.bitSize + B.bitSize then 37 else 40) s0) :
    (∀ {J : Ty → Ty → Type} (t : Term J A B),
      (extraCellsAt (r (.GPR 4#5) s0) s0).toNat = extraCells t → 2 ^ 32 ≤ totalCells t) ∧
    TotalCellsPost s0 sf ∧ r (.GPR 0#5) sf = 6#64 ∧
    read_mem_bytes 4 (r (.GPR 5#5) s0) sf = read_mem_bytes 4 (r (.GPR 5#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  refine ⟨fun t ht => by rw [totalCells, ← ht]; exact h_ovf, ?_⟩
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, h_arena, h_node, h_bounds, hout⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_total_cells] at hpc herr
  have h_arena := h_arena h_len
  rw [sub16] at h_arena h_node h_bounds hout
  have hal : Aligned (r (.GPR 31#5) s0 + 18446744073709551600#64) 4 :=
    SimplicityBin.SHA256.sp_aligned_add hsp _ (by decide)
  have hsp' : r (.GPR 31#5) s0 + 18446744073709551600#64 + 16#64 = r (.GPR 31#5) s0 :=
    sp_restore _
  have hlA := h_src.lt
  have hlB := h_tgt.lt
  have htA := h_src.tag_le
  have htB := h_tgt.tag_le
  have hwA := h_src.width
  have hwB := h_tgt.width
  have hbA := h_src.bitSize_lt
  have hbB := h_tgt.bitSize_lt
  generalize hS : nodeSrc (r (.GPR 3#5) s0) s0 = sv at hlA htA hwA
  generalize hT : nodeTgt (r (.GPR 3#5) s0) s0 = tv at hlB htB hwB
  simp only [nodeSrc, nodeTgt, tyTag, tyWidth, entryAddr] at hS hT htA htB hwA hwB
  simp only [extraCellsAt] at h_ovf ⊢
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have htA' := Nat.not_lt.mpr htA
  have htB' := Nat.not_lt.mpr htB
  have sS := sub_sep h_node 12 4 (by decide)
  have sT := sub_sep h_node 16 4 (by decide)
  have sE := sub_sep0 h_bounds 4 (by decide)
  have sAt := entry_sep h_arena hlA
  have sBt := entry_sep h_arena hlB
  have sAw := field_sep h_arena hlA 12 (by decide)
  have sBw := field_sep h_arena hlB 12 (by decide)
  have hA' : (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64)
      s0).toNat = A.bitSize := by rw [hwA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbA]
  have hB' : (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64)
      s0).toNat = B.bitSize := by rw [hwB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbB]
  by_cases h1 : 2 ^ 32 ≤ A.bitSize + B.bitSize
  · simp only [h1, ite_true] at h_run
    have ho1 : 2 ^ 32 ≤
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0).toNat +
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by
      omega
    simp (config := {maxSteps := 10000000, decide := true})
      (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
      [run_opener_general, run_opener_zero,
    text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
    text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14, text_program.stepi_eq_0x10e20,
    text_program.stepi_eq_0x10e24, text_program.stepi_eq_0x10e28, text_program.stepi_eq_0x10e2c,
    text_program.stepi_eq_0x10e30, text_program.stepi_eq_0x10e34, text_program.stepi_eq_0x10e38,
    text_program.stepi_eq_0x10e60, text_program.stepi_eq_0x10e64, text_program.stepi_eq_0x10e68,
    text_program.stepi_eq_0x10e6c, text_program.stepi_eq_0x10e70, text_program.stepi_eq_0x10e74,
    text_program.stepi_eq_0x10e78, text_program.stepi_eq_0x10e90, text_program.stepi_eq_0x10e94,
    text_program.stepi_eq_0x10e98, text_program.stepi_eq_0x10e9c, text_program.stepi_eq_0x10ea0,
    text_program.stepi_eq_0x10ec0, text_program.stepi_eq_0x10ec4, text_program.stepi_eq_0x10ec8,
    text_program.stepi_eq_0x10e4c, text_program.stepi_eq_0x10e50,
    text_program.stepi_eq_0x10e54, text_program.stepi_eq_0x10e58, text_program.stepi_eq_0x10e5c,
    text_program.stepi_eq_0x10dc4, text_program.stepi_eq_0x10dc8, text_program.stepi_eq_0x10dcc,
    text_program.stepi_eq_0x10dd0, text_program.stepi_eq_0x10dd4,
    state_simp_rules, cmp_hi, cmp_imm_hi _ 4294967293#32 2 (by decide), sw32_sw64, toNat_sw64,
    sw64_lsl4, adds_c, CheckSPAlignment_w_different_eq, CheckSPAlignment_of_w_sp,
    BitVec.reduceOr, pack_err, ovf_tag, ovf_code,
      rd_wr_sep sS, rd_wr_sep sT, rd_wr_sep sAt, rd_wr_sep sBt, rd_wr_sep sAw, rd_wr_sep sBw,
      hsp, hal, hlen, hS, hT, hlA, hlB, htA', htB', ho1, decide_false, decide_true,
      ↓reduceIte] at h_run
    subst h_run
    cells_err_exit
  · simp only [h1, ite_false] at h_run
    have hn1 : ¬ 2 ^ 32 ≤
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0).toNat +
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by
      omega
    have ho2 : 2 ^ 32 ≤ (read_mem_bytes 4 (r (.GPR 4#5) s0) s0).toNat +
        (read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * tv.toNat) + 12#64) s0 +
         read_mem_bytes 4 (r (.GPR 0#5) s0 + BitVec.ofNat 64 (16 * sv.toNat) + 12#64) s0).toNat := by
      rw [BitVec.toNat_add]; omega
    simp (config := {maxSteps := 10000000, decide := true})
      (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
      [run_opener_general, run_opener_zero,
    text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
    text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14, text_program.stepi_eq_0x10e20,
    text_program.stepi_eq_0x10e24, text_program.stepi_eq_0x10e28, text_program.stepi_eq_0x10e2c,
    text_program.stepi_eq_0x10e30, text_program.stepi_eq_0x10e34, text_program.stepi_eq_0x10e38,
    text_program.stepi_eq_0x10e60, text_program.stepi_eq_0x10e64, text_program.stepi_eq_0x10e68,
    text_program.stepi_eq_0x10e6c, text_program.stepi_eq_0x10e70, text_program.stepi_eq_0x10e74,
    text_program.stepi_eq_0x10e78, text_program.stepi_eq_0x10e90, text_program.stepi_eq_0x10e94,
    text_program.stepi_eq_0x10e98, text_program.stepi_eq_0x10e9c, text_program.stepi_eq_0x10ea0,
      text_program.stepi_eq_0x10ea4, text_program.stepi_eq_0x10ea8, text_program.stepi_eq_0x10eac,
    text_program.stepi_eq_0x10ec0, text_program.stepi_eq_0x10ec4, text_program.stepi_eq_0x10ec8,
    text_program.stepi_eq_0x10e4c, text_program.stepi_eq_0x10e50,
    text_program.stepi_eq_0x10e54, text_program.stepi_eq_0x10e58, text_program.stepi_eq_0x10e5c,
    text_program.stepi_eq_0x10dc4, text_program.stepi_eq_0x10dc8, text_program.stepi_eq_0x10dcc,
    text_program.stepi_eq_0x10dd0, text_program.stepi_eq_0x10dd4,
    state_simp_rules, cmp_hi, cmp_imm_hi _ 4294967293#32 2 (by decide), sw32_sw64, toNat_sw64,
    sw64_lsl4, adds_c, CheckSPAlignment_w_different_eq, CheckSPAlignment_of_w_sp,
    BitVec.reduceOr, pack_err, ovf_tag, ovf_code,
      rd_wr_sep sS, rd_wr_sep sT, rd_wr_sep sE, rd_wr_sep sAt, rd_wr_sep sBt, rd_wr_sep sAw,
      rd_wr_sep sBw, hsp, hal, hlen, hS, hT, hlA, hlB, htA', htB', hn1, ho2, decide_false,
      decide_true, ↓reduceIte] at h_run
    subst h_run
    cells_err_exit

/-! ## Invalid source and target types -/

/-- `total_cells` checks each index before reading its tag, source before target. The step
count includes packing `Err(InvalidType)` and unpacking the error code in the wrapper. -/
def InvalidType (s : ArmState) (steps : Nat) : Prop :=
  let len := (r (.GPR 2#5) s).toNat
  let src := (nodeSrc (r (.GPR 3#5) s) s).toNat
  let tgt := (nodeTgt (r (.GPR 3#5) s) s).toNat
  let tag := fun i => (tyTag (r (.GPR 0#5) s) i s).toNat
  (steps = 22 ∧ len ≤ src) ∨
  (src < len ∧ ((steps = 26 ∧ 2 < tag src) ∨
    (tag src ≤ 2 ∧ ((steps = 30 ∧ len ≤ tgt) ∨
      (steps = 34 ∧ tgt < len ∧ 2 < tag tgt)))))

theorem invalid_src_code :
    setWidth 64 ((setWidth 32 (513#64 &&& 4294901760#64 ||| 0#64 <<< 32 |||
      (513#64 &&& 768#64 ||| 1#64))).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 2#64 := by
  decide +kernel

theorem invalid_tgt_code :
    setWidth 64 ((setWidth 32 (513#64 &&& 4294901760#64 ||| 0#64 <<< 32 |||
      (512#64 ||| 1#64))).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 2#64 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- An invalid index or tag returns `AnalysisError::InvalidType` and leaves `*out` alone. -/
theorem r4s_total_cells_invalid_type (s0 sf : ArmState) (steps : Nat) (h_pre : TotalCellsPre s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_bad : InvalidType s0 steps) (h_run : sf = run steps s0) :
    TotalCellsPost s0 sf ∧ r (.GPR 0#5) sf = 2#64 ∧
    read_mem_bytes 4 (r (.GPR 5#5) s0) sf = read_mem_bytes 4 (r (.GPR 5#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, h_arena, h_node, -, hout⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_total_cells] at hpc herr
  have h_arena := h_arena h_len
  rw [sub16] at h_arena h_node hout
  have hal : Aligned (r (.GPR 31#5) s0 + 18446744073709551600#64) 4 :=
    SimplicityBin.SHA256.sp_aligned_add hsp _ (by decide)
  have hsp' := sp_restore (r (.GPR 31#5) s0)
  have hlen := Nat.not_lt.mpr h_len
  have sS := sub_sep h_node 12 4 (by decide)
  have sT := sub_sep h_node 16 4 (by decide)
  unfold InvalidType at h_bad
  generalize hS : nodeSrc (r (.GPR 3#5) s0) s0 = sv at h_bad
  generalize hT : nodeTgt (r (.GPR 3#5) s0) s0 = tv at h_bad
  simp only [nodeSrc, nodeTgt, tyTag, entryAddr] at hS hT h_bad
  rcases h_bad with ⟨rfl, houtS⟩ | ⟨hinS, hrest⟩
  · have hbad := Nat.not_lt.mpr houtS
    simp (config := {maxSteps := 10000000, decide := true})
      (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
      [run_opener_general, run_opener_zero,
      text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
      text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14, text_program.stepi_eq_0x10e20,
      text_program.stepi_eq_0x10e24, text_program.stepi_eq_0x10e28, text_program.stepi_eq_0x10e3c,
      text_program.stepi_eq_0x10e40, text_program.stepi_eq_0x10e44, text_program.stepi_eq_0x10e48,
      text_program.stepi_eq_0x10e4c, text_program.stepi_eq_0x10e50, text_program.stepi_eq_0x10e54,
      text_program.stepi_eq_0x10e58, text_program.stepi_eq_0x10e5c, text_program.stepi_eq_0x10dc4,
      text_program.stepi_eq_0x10dc8, text_program.stepi_eq_0x10dcc, text_program.stepi_eq_0x10dd0,
      text_program.stepi_eq_0x10dd4,
      state_simp_rules, cmp_hi, toNat_sw64, CheckSPAlignment_w_different_eq,
      CheckSPAlignment_of_w_sp, rd_wr_sep sS, hsp, hal, hlen, hS, hbad,
      invalid_src_code, decide_false, ↓reduceIte] at h_run
    subst h_run
    cells_err_exit
  have sAt := entry_sep h_arena hinS
  rcases hrest with ⟨rfl, hbad⟩ | ⟨htag, hrest⟩
  · simp (config := {maxSteps := 10000000, decide := true})
      (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
      [run_opener_general, run_opener_zero,
      text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
      text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14, text_program.stepi_eq_0x10e20,
      text_program.stepi_eq_0x10e24, text_program.stepi_eq_0x10e28, text_program.stepi_eq_0x10e2c,
      text_program.stepi_eq_0x10e30, text_program.stepi_eq_0x10e34, text_program.stepi_eq_0x10e38,
      text_program.stepi_eq_0x10e3c, text_program.stepi_eq_0x10e40, text_program.stepi_eq_0x10e44,
      text_program.stepi_eq_0x10e48, text_program.stepi_eq_0x10e4c, text_program.stepi_eq_0x10e50,
      text_program.stepi_eq_0x10e54, text_program.stepi_eq_0x10e58, text_program.stepi_eq_0x10e5c,
      text_program.stepi_eq_0x10dc4, text_program.stepi_eq_0x10dc8, text_program.stepi_eq_0x10dcc,
      text_program.stepi_eq_0x10dd0, text_program.stepi_eq_0x10dd4,
      state_simp_rules, cmp_hi, toNat_sw64, CheckSPAlignment_w_different_eq,
      CheckSPAlignment_of_w_sp, rd_wr_sep sS, hsp, hal, hlen, hS, hbad,
      cmp_imm_hi _ 4294967293#32 2 (by decide), sw32_sw64, sw64_lsl4, rd_wr_sep sAt, hinS,
      invalid_src_code, decide_false, decide_true, ↓reduceIte] at h_run
    subst h_run
    cells_err_exit
  have htagS := Nat.not_lt.mpr htag
  rcases hrest with ⟨rfl, houtT⟩ | ⟨rfl, hinT, hbad⟩
  · have hbad := Nat.not_lt.mpr houtT
    simp (config := {maxSteps := 10000000, decide := true})
      (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
      [run_opener_general, run_opener_zero,
      text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
      text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14, text_program.stepi_eq_0x10e20,
      text_program.stepi_eq_0x10e24, text_program.stepi_eq_0x10e28, text_program.stepi_eq_0x10e2c,
      text_program.stepi_eq_0x10e30, text_program.stepi_eq_0x10e34, text_program.stepi_eq_0x10e38,
      text_program.stepi_eq_0x10e60, text_program.stepi_eq_0x10e64, text_program.stepi_eq_0x10e68,
      text_program.stepi_eq_0x10e7c, text_program.stepi_eq_0x10e80, text_program.stepi_eq_0x10e84,
      text_program.stepi_eq_0x10e88, text_program.stepi_eq_0x10e8c, text_program.stepi_eq_0x10e4c,
      text_program.stepi_eq_0x10e50, text_program.stepi_eq_0x10e54, text_program.stepi_eq_0x10e58,
      text_program.stepi_eq_0x10e5c, text_program.stepi_eq_0x10dc4, text_program.stepi_eq_0x10dc8,
      text_program.stepi_eq_0x10dcc, text_program.stepi_eq_0x10dd0, text_program.stepi_eq_0x10dd4,
      state_simp_rules, cmp_hi, toNat_sw64, CheckSPAlignment_w_different_eq,
      CheckSPAlignment_of_w_sp, rd_wr_sep sS, hsp, hal, hlen, hS, hbad,
      cmp_imm_hi _ 4294967293#32 2 (by decide), sw32_sw64, sw64_lsl4, rd_wr_sep sAt, hinS,
      rd_wr_sep sT, hT, htagS,
      invalid_tgt_code, decide_false, decide_true, ↓reduceIte] at h_run
    subst h_run
    cells_err_exit
  · have sBt := entry_sep h_arena hinT
    simp (config := {maxSteps := 10000000, decide := true})
      (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
      [run_opener_general, run_opener_zero,
      text_program.stepi_eq_0x10db8, text_program.stepi_eq_0x10dbc, text_program.stepi_eq_0x10dc0,
      text_program.stepi_eq_0x10e10, text_program.stepi_eq_0x10e14, text_program.stepi_eq_0x10e20,
      text_program.stepi_eq_0x10e24, text_program.stepi_eq_0x10e28, text_program.stepi_eq_0x10e2c,
      text_program.stepi_eq_0x10e30, text_program.stepi_eq_0x10e34, text_program.stepi_eq_0x10e38,
      text_program.stepi_eq_0x10e60, text_program.stepi_eq_0x10e64, text_program.stepi_eq_0x10e68,
      text_program.stepi_eq_0x10e6c, text_program.stepi_eq_0x10e70, text_program.stepi_eq_0x10e74,
      text_program.stepi_eq_0x10e78, text_program.stepi_eq_0x10e7c, text_program.stepi_eq_0x10e80,
      text_program.stepi_eq_0x10e84, text_program.stepi_eq_0x10e88, text_program.stepi_eq_0x10e8c,
      text_program.stepi_eq_0x10e4c, text_program.stepi_eq_0x10e50, text_program.stepi_eq_0x10e54,
      text_program.stepi_eq_0x10e58, text_program.stepi_eq_0x10e5c, text_program.stepi_eq_0x10dc4,
      text_program.stepi_eq_0x10dc8, text_program.stepi_eq_0x10dcc, text_program.stepi_eq_0x10dd0,
      text_program.stepi_eq_0x10dd4,
      state_simp_rules, cmp_hi, toNat_sw64, CheckSPAlignment_w_different_eq,
      CheckSPAlignment_of_w_sp, rd_wr_sep sS, hsp, hal, hlen, hS, hbad,
      cmp_imm_hi _ 4294967293#32 2 (by decide), sw32_sw64, sw64_lsl4, rd_wr_sep sAt, hinS,
      rd_wr_sep sT, hT, htagS,
      rd_wr_sep sBt, hinT,
      invalid_tgt_code, decide_false, decide_true, ↓reduceIte] at h_run
    subst h_run
    cells_err_exit

/-! ## Non-vacuity of the cell and scalar analysis proofs -/

/-- Pack an arbitrary list of Spec cells in MSB-first order. Undefined bits may be zero. -/
def cellMem (base : BitVec 64) (cs : List BitMachine.Cell) : Memory := fun a =>
  setWidth 8 (BitVec.ofBoolListLE (List.ofFn fun j : Fin 8 =>
    (cs.getD (8 * (a - base).toNat + (7 - j.val)) none).getD false))

theorem cell_witness (program : Program) (entry arg len : BitVec 64) (pos : BitVec 32)
    (cs : List BitMachine.Cell) (hcs : cs.length ≤ 8 * len.toNat) :
    ∃ s, Entry program entry s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      r (.GPR 3#5) s = arg ∧ CellsAt (r (.GPR 0#5) s) 0 cs s := by
  obtain ⟨s, he, h0, h1, h2, h3, -, hm⟩ := args_witness program entry 0x30000#64 len
    (setWidth 64 pos) arg (cellMem 0x30000#64 cs)
  simp only [BitVec.ofNat_eq_ofNat] at h0 h2
  refine ⟨s, he, h1, by rw [w32, h2, sw32_sw64], h3, ?_⟩
  intro k hk b hb
  have hi : k / 8 < 2 ^ 64 := by have := len.isLt; omega
  have hj : 7 - k % 8 < 8 := by omega
  have hread : ∀ a m, Memory.read_bytes 1 a m = m a := by
    intro a m; simp [Memory.read_bytes, Memory.read, read_store]
    change 0#0 ++ m a = m a
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, hi, ite_true]
  rw [cellBit, Nat.zero_add, h0, hm, hread]
  have hoff : ∀ a b : BitVec 64, a + b - a = b := by intros; bv_omega
  simp only [cellMem, hoff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, ↓reduceDIte,
    show 8 * (k / 8) + (7 - (7 - k % 8)) = k by omega, hb, Option.getD_some]

theorem r4s_get_bit_pre_satisfiable (len : BitVec 64) (pos : BitVec 32)
    (cs : List BitMachine.Cell) (hcs : cs.length ≤ 8 * len.toNat) (hpos : pos.toNat / 8 < len.toNat) :
    ∃ s, Entry get_bit_program entry_r4s_get_bit s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      (w32 2#5 s).toNat / 8 < (r (.GPR 1#5) s).toNat ∧ CellsAt (r (.GPR 0#5) s) 0 cs s := by
  obtain ⟨s, he, hl, hp, -, hc⟩ :=
    cell_witness get_bit_program entry_r4s_get_bit 0x200000000#64 len pos cs hcs
  exact ⟨s, he, hl, hp, by rw [hp, hl]; exact hpos, hc⟩

theorem r4s_set_bit_pre_satisfiable (len : BitVec 64) (pos bit : BitVec 32)
    (cs : List BitMachine.Cell) (hcs : cs.length ≤ 8 * len.toNat) (hpos : pos.toNat / 8 < len.toNat) :
    ∃ s, Entry set_bit_program entry_r4s_set_bit s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      w32 3#5 s = bit ∧ (w32 2#5 s).toNat / 8 < (r (.GPR 1#5) s).toNat ∧
      CellsAt (r (.GPR 0#5) s) 0 cs s := by
  obtain ⟨s, he, hl, hp, hb, hc⟩ :=
    cell_witness set_bit_program entry_r4s_set_bit (setWidth 64 bit) len pos cs hcs
  exact ⟨s, he, hl, hp, by rw [w32, hb, sw32_sw64], by rw [hp, hl]; exact hpos, hc⟩

theorem r4s_get_bit_oob_pre_satisfiable (len : BitVec 64) (pos : BitVec 32)
    (hpos : len.toNat ≤ pos.toNat / 8) :
    ∃ s, Entry get_bit_program entry_r4s_get_bit s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      (r (.GPR 1#5) s).toNat ≤ (w32 2#5 s).toNat / 8 := by
  obtain ⟨s, he, hl, hp, -, -⟩ :=
    cell_witness get_bit_program entry_r4s_get_bit 0x200000000#64 len pos [] (Nat.zero_le _)
  exact ⟨s, he, hl, hp, by rw [hp, hl]; exact hpos⟩

theorem r4s_set_bit_oob_pre_satisfiable (len : BitVec 64) (pos bit : BitVec 32)
    (hpos : len.toNat ≤ pos.toNat / 8) :
    ∃ s, Entry set_bit_program entry_r4s_set_bit s ∧ r (.GPR 1#5) s = len ∧ w32 2#5 s = pos ∧
      w32 3#5 s = bit ∧ (r (.GPR 1#5) s).toNat ≤ (w32 2#5 s).toNat / 8 := by
  obtain ⟨s, he, hl, hp, hb, -⟩ :=
    cell_witness set_bit_program entry_r4s_set_bit (setWidth 64 bit) len pos [] (Nat.zero_le _)
  exact ⟨s, he, hl, hp, by rw [w32, hb, sw32_sw64], by rw [hp, hl]; exact hpos⟩

theorem r4s_is_consensus_cost_valid_pre_satisfiable (cost : BitVec 32) :
    ∃ s, Entry is_consensus_cost_valid_program entry_r4s_is_consensus_cost_valid s ∧
      w32 0#5 s = cost := by
  obtain ⟨s, he, h0, -⟩ := words_witness is_consensus_cost_valid_program
    entry_r4s_is_consensus_cost_valid cost 0#32 0#32
  exact ⟨s, he, h0⟩

theorem frames_witness (extra : BitVec 32) :
    ∃ s, Entry total_frames_program entry_r4s_total_frames s ∧
      extraFramesAt (r (.GPR 0#5) s) s = extra := by
  obtain ⟨s, he, h0, -, -, -, -, hm⟩ := args_witness total_frames_program entry_r4s_total_frames
    0x30000#64 0x40000#64 0#64 0#64 (Memory.write_bytes 4 (0x30000#64 + 4#64) extra fun _ => 0#8)
  simp only [BitVec.ofNat_eq_ofNat] at h0
  exact ⟨s, he, by rw [extraFramesAt, h0, hm, read_bytes_write_bytes_self (by decide)]⟩

theorem r4s_total_frames_pre_satisfiable (extra : BitVec 32) (h : extra.toNat ≤ 4294967293) :
    ∃ s, Entry total_frames_program entry_r4s_total_frames s ∧
      extraFramesAt (r (.GPR 0#5) s) s = extra ∧ (extraFramesAt (r (.GPR 0#5) s) s).toNat ≤ 4294967293 := by
  obtain ⟨s, he, hv⟩ := frames_witness extra
  exact ⟨s, he, hv, by rw [hv]; exact h⟩

theorem r4s_total_frames_overflow_pre_satisfiable (extra : BitVec 32) (h : 4294967293 < extra.toNat) :
    ∃ s, Entry total_frames_program entry_r4s_total_frames s ∧
      extraFramesAt (r (.GPR 0#5) s) s = extra ∧ 4294967293 < (extraFramesAt (r (.GPR 0#5) s) s).toNat := by
  obtain ⟨s, he, hv⟩ := frames_witness extra
  exact ⟨s, he, hv, by rw [hv]; exact h⟩

/-! ## Non-vacuity of the total-cell paths -/

/-- The node, its bounds and the output follow the arena in disjoint buffers. The arena
occupies less than 4 GiB starting at 0x30000. -/
def totalsState (s : ArmState) (src tgt extra : BitVec 32) : ArmState :=
  w (.GPR 5#5) 0x200000010#64 <|
    write_mem_bytes 4 0x200000000#64 extra <|
    write_mem_bytes 4 0x180000010#64 tgt <|
    write_mem_bytes 4 0x18000000c#64 src s

theorem totals_read (s : ArmState) (src tgt extra : BitVec 32) (a : BitVec 64)
    (ha : a.toNat < 6442450944 - 4) :
    read_mem_bytes 4 a (totalsState s src tgt extra) = read_mem_bytes 4 a s := by
  have h : ∀ b : BitVec 64, 6442450944 ≤ b.toNat → b.toNat + 4 ≤ 2 ^ 64 →
      mem_separate' a 4 b 4 := by
    intro b hb hc
    rw [mem_separate'.iff_omega]
    omega
  simp only [totalsState, read_mem_bytes_of_w,
    rd_wr_sep (h 0x200000000#64 (by decide) (by decide)),
    rd_wr_sep (h 0x180000010#64 (by decide) (by decide)),
    rd_wr_sep (h 0x18000000c#64 (by decide) (by decide))]

theorem totals_field (s : ArmState) (src tgt extra : BitVec 32) (i : Nat) (hi : i < 2 ^ 28) :
    let s' := totalsState s src tgt extra
    tyTag 0x30000#64 i s' = tyTag 0x30000#64 i s ∧
    tyLeft 0x30000#64 i s' = tyLeft 0x30000#64 i s ∧
    tyRight 0x30000#64 i s' = tyRight 0x30000#64 i s ∧
    tyWidth 0x30000#64 i s' = tyWidth 0x30000#64 i s := by
  simp only [tyTag, tyLeft, tyRight, tyWidth, entryAddr]
  refine ⟨totals_read _ _ _ _ _ ?_, totals_read _ _ _ _ _ ?_, totals_read _ _ _ _ _ ?_,
    totals_read _ _ _ _ _ ?_⟩
  all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega

theorem totals_tyAt (s : ArmState) (src tgt extra : BitVec 32) {len : Nat} (hl : len < 2 ^ 28)
    (A : Ty) (i : Nat) (h : TyAt 0x30000#64 len s i A) :
    TyAt 0x30000#64 len (totalsState s src tgt extra) i A := by
  induction A generalizing i with
  | unit =>
    obtain ⟨ht, -, -, hw⟩ := totals_field s src tgt extra i (Nat.lt_trans h.lt hl)
    rw [TyAt, ht, hw]; exact h
  | sum A B iha ihb | prod A B iha ihb =>
    obtain ⟨ht, hl', hr, hw⟩ := totals_field s src tgt extra i (Nat.lt_trans h.lt hl)
    rw [TyAt, ht, hl', hr, hw]
    rw [TyAt] at h
    obtain ⟨hi, tag, fit, width, left, right⟩ := h
    exact ⟨hi, tag, fit, width, iha _ left, ihb _ right⟩

/-- Entry with arbitrary indices and bounds. The initial state `s` holds the arena alone;
`totalsState` adds the fields of the node and bounds that the function reads. -/
theorem totals_witness (E : List (Nat × Nat × Nat × Nat)) (capacity len : BitVec 64)
    (hl : len.toNat ≤ capacity.toNat → len.toNat < 2 ^ 28) (src tgt extra : BitVec 32) :
    ∃ s : ArmState, (∀ a, read_mem_bytes 4 a s = Memory.read_bytes 4 a (arenaMem E)) ∧
      let s' := totalsState s src tgt extra
      TotalCellsPre s' ∧ r (.GPR 0#5) s' = 0x30000#64 ∧
      r (.GPR 1#5) s' = capacity ∧ r (.GPR 2#5) s' = len ∧
      nodeSrc (r (.GPR 3#5) s') s' = src ∧ nodeTgt (r (.GPR 3#5) s') s' = tgt ∧
      extraCellsAt (r (.GPR 4#5) s') s' = extra := by
  obtain ⟨s, ⟨hpc, hprog, hsp, herr⟩, x0, x1, x2, x3, x4, sp, hm⟩ :=
    ty_witness entry_r4s_total_cells capacity len 0x180000000#64 E
  refine ⟨s, hm, ?_⟩
  simp only [read_pc, read_err] at hpc herr
  simp (config := {decide := true}) only [totalsState, nodeSrc, nodeTgt, extraCellsAt,
    r_of_w_different, r_of_write_mem_bytes, read_mem_bytes_of_w, x0, x1, x2, x3, x4,
    read_mem_bytes_write_mem_bytes_self (by decide : 4 ≤ 2 ^ 64), BitVec.reduceAdd,
    rd_wr_sep (by decide +kernel : mem_separate' 0x18000000c#64 4 0x200000000#64 4),
    rd_wr_sep (by decide +kernel : mem_separate' 0x180000010#64 4 0x200000000#64 4),
    rd_wr_sep (by decide +kernel : mem_separate' 0x18000000c#64 4 0x180000010#64 4),
    and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) only [read_pc, r_of_w_different, r_of_write_mem_bytes, hpc]
  · simp only [w_program, write_mem_bytes_program, hprog]
  · apply CheckSPAlignment_of_r_sp_eq _ hsp
    simp (config := {decide := true}) only [r_of_w_different, r_of_write_mem_bytes]
  · simp (config := {decide := true}) only [read_err, r_of_w_different, r_of_write_mem_bytes, herr]
  all_goals
    simp (config := {decide := true}) only [r_of_w_same, r_of_w_different, r_of_write_mem_bytes,
      x0, x1, x2, x3, x4, sp,
      mem_separate'.iff_omega, BitVec.reduceSub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  simp only [true_and, or_false]
  intro hcap
  have := hl hcap
  omega

/-- All inputs to the successful and overflowing executions, including the two `TyAt`
relations on the actual slice and the value in the bounds record. -/
structure TypedTotals (A B : Ty) (extra : BitVec 32) (s : ArmState) : Prop extends
    TotalCellsPre s where
  len : (r (.GPR 2#5) s).toNat ≤ (r (.GPR 1#5) s).toNat
  src : TyAt (r (.GPR 0#5) s) (r (.GPR 2#5) s).toNat s (nodeSrc (r (.GPR 3#5) s) s).toNat A
  tgt : TyAt (r (.GPR 0#5) s) (r (.GPR 2#5) s).toNat s (nodeTgt (r (.GPR 3#5) s) s).toNat B
  bounds_value : extraCellsAt (r (.GPR 4#5) s) s = extra

theorem typed_totals_witness (A B : Ty) (extra : BitVec 32) (E : List (Nat × Nat × Nat × Nat))
    (hl : E.length < 2 ^ 28) (src tgt : Nat) (hsrc : src < E.length) (htgt : tgt < E.length)
    (h : ∀ s, (∀ a, read_mem_bytes 4 a s = Memory.read_bytes 4 a (arenaMem E)) →
      TyAt 0x30000#64 E.length s src A ∧ TyAt 0x30000#64 E.length s tgt B) :
    ∃ s, TypedTotals A B extra s := by
  have hn : (BitVec.ofNat 64 E.length).toNat = E.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s, hm, hp, h0, h1, h2, hs, ht, he⟩ := totals_witness E (BitVec.ofNat 64 E.length)
    (BitVec.ofNat 64 E.length) (by omega) (BitVec.ofNat 32 src) (BitVec.ofNat 32 tgt) extra
  obtain ⟨ha, hb⟩ := h s hm
  refine ⟨_, hp, by rw [h1, h2]; exact Nat.le_refl _, ?_, ?_, he⟩
  · rw [h0, h2, hs, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact totals_tyAt _ _ _ _ hl _ _ ha
  · rw [h0, h2, ht, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact totals_tyAt _ _ _ _ hl _ _ hb

theorem totals_arena (A B : Ty) (extra : BitVec 32) (hA : A.bitSize < 2 ^ 32)
    (hB : B.bitSize < 2 ^ 32) (hn : nodes A + nodes B < 2 ^ 28) :
    ∃ s, TypedTotals A B extra s := by
  let E := arena A 0 ++ arena B (nodes A)
  have hl : E.length = nodes A + nodes B := by simp only [E, List.length_append, arena_length]
  have ha : 0 < nodes A := by cases A <;> simp [nodes]
  have hb : 0 < nodes B := by cases B <;> simp [nodes]
  refine typed_totals_witness A B extra E (by omega) (0 + nodes A - 1)
    (nodes A + nodes B - 1) (by omega) (by omega) ?_
  intro s hm
  refine ⟨arena_tyAt E (by omega) s hm A 0 (by omega) hA ?_,
    arena_tyAt E (by omega) s hm B (nodes A) (by omega) hB ?_⟩
  · intro k hk
    rw [Nat.zero_add]
    exact getD_app_l _ (by rw [arena_length]; exact hk)
  · intro k _
    unfold E
    rw [getD_app_r _ (by rw [arena_length]; omega), arena_length, Nat.add_sub_cancel_left]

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
  obtain ⟨s, h⟩ := totals_arena A B extra hA hB hn
  exact ⟨s, h, by rw [h.bounds_value]; exact ovf⟩

theorem r4s_total_cells_oob_pre_satisfiable (capacity len : BitVec 64)
    (ho : capacity.toNat < len.toNat) :
    ∃ s, TotalCellsPre s ∧ r (.GPR 1#5) s = capacity ∧ r (.GPR 2#5) s = len ∧
      (r (.GPR 1#5) s).toNat < (r (.GPR 2#5) s).toNat := by
  obtain ⟨s, -, hp, -, h1, h2, -⟩ := totals_witness [] capacity len (by omega) 0#32 0#32 0#32
  exact ⟨_, hp, h1, h2, by rw [h1, h2]; exact ho⟩

/-- Two widths can overflow before adding `extra_cells`. In this shared type graph,
entry zero is unit, entry one is a bit, and every product uses its predecessor twice.
Entry 32 has width `2^31`, exercising the raw ABI beyond the Rust type-arena
constructor limit `MAX_CELLS = 2^31 - 1`. -/
def wordArena : List (Nat × Nat × Nat × Nat) :=
  List.ofFn fun i : Fin 33 =>
    if i.val = 0 then (0, 0, 0, 0)
    else (if i.val = 1 then 1 else 2, i.val - 1, i.val - 1, 2 ^ (i.val - 1))

theorem wordArena_tyAt (s : ArmState)
    (hm : ∀ a, read_mem_bytes 4 a s = Memory.read_bytes 4 a (arenaMem wordArena))
    (n : Nat) (hn : n ≤ 31) : TyAt 0x30000#64 wordArena.length s (n + 1) (Ty.word n) := by
  have hl : wordArena.length = 33 := List.length_ofFn
  have hu : TyAt 0x30000#64 wordArena.length s 0 .unit := by
    obtain ⟨ht, -, -, hw⟩ := arenaMem_field wordArena (by omega) 0 (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · rw [tyTag, hm, ht]; rfl
    · rw [tyWidth, hm, hw]; rfl
  induction n with
  | zero =>
    obtain ⟨ht, hL, hR, hw⟩ := arenaMem_field wordArena (by omega) 1 (by omega)
    rw [Ty.word, Ty.two, TyAt, tyTag, tyLeft, tyRight, tyWidth, hm, hm, hm, hm, ht, hL, hR, hw]
    exact ⟨by omega, rfl, by decide, rfl, hu, hu⟩
  | succ n ih =>
    obtain ⟨ht, hL, hR, hw⟩ := arenaMem_field wordArena (by omega) (n + 1 + 1) (by omega)
    have hE : wordArena.getD (n + 1 + 1) (0, 0, 0, 0) = (2, n + 1, n + 1, 2 ^ (n + 1)) := by
      unfold wordArena
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by omega)]
      simp
    have hpow : (Ty.prod (Ty.word n) (Ty.word n)).bitSize = 2 ^ (n + 1) :=
      Ty.word_bitSize (n + 1)
    have hidx : (BitVec.ofNat 32 (n + 1)).toNat = n + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [hE, field] at ht hL hR hw
    rw [Ty.word, TyAt, tyTag, tyLeft, tyRight, tyWidth, hm, hm, hm, hm, ht, hL, hR, hw, hpow, hidx]
    exact ⟨by omega, rfl, Nat.pow_lt_pow_right (by decide) (by omega), rfl,
      ih (by omega), ih (by omega)⟩

theorem r4s_total_cells_width_overflow_pre_satisfiable (extra : BitVec 32) :
    ∃ s, TypedTotals (Ty.word 31) (Ty.word 31) extra s ∧
      2 ^ 32 ≤ (Ty.word 31).bitSize + (Ty.word 31).bitSize := by
  have hl : wordArena.length = 33 := List.length_ofFn
  obtain ⟨s, h⟩ := typed_totals_witness (Ty.word 31) (Ty.word 31) extra wordArena
    (by omega) 32 32 (by omega) (by omega)
    (fun s hm => let hw := wordArena_tyAt s hm 31 (by decide); ⟨hw, hw⟩)
  exact ⟨s, h, by rw [Ty.word_bitSize]; decide⟩

/-- Either index can fail, by exceeding the two-entry arena or by selecting its malformed
second entry. The other index selects a well-formed unit. -/
theorem r4s_total_cells_invalid_type_pre_satisfiable (target : Bool) (idx tag : BitVec 32)
    (hi : 0 < idx.toNat) (ht : 2 < tag.toNat) :
    ∃ s, TotalCellsPre s ∧ (r (.GPR 2#5) s).toNat ≤ (r (.GPR 1#5) s).toNat ∧
      nodeSrc (r (.GPR 3#5) s) s = (if target then 0#32 else idx) ∧
      nodeTgt (r (.GPR 3#5) s) s = (if target then idx else 0#32) ∧
      tyTag (r (.GPR 0#5) s) 1 s = tag ∧
      InvalidType s ((if target then 30 else 22) + if idx.toNat < 2 then 4 else 0) := by
  let E := [(0, 0, 0, 0), (tag.toNat, 0, 0, 0)]
  let src := if target then 0#32 else idx
  let tgt := if target then idx else 0#32
  obtain ⟨s, hm, hp, h0, h1, h2, hs, htgt, -⟩ :=
    totals_witness E 2#64 2#64 (by decide) src tgt 0#32
  have hgood : tyTag 0x30000#64 0 (totalsState s src tgt 0#32) = 0#32 := by
    rw [(totals_field s src tgt 0#32 0 (by decide)).1, tyTag, hm,
      (arenaMem_field E (by simp [E]) 0 (by simp [E])).1]
    rfl
  have hbad : tyTag 0x30000#64 1 (totalsState s src tgt 0#32) = tag := by
    rw [(totals_field s src tgt 0#32 1 (by decide)).1, tyTag, hm,
      (arenaMem_field E (by simp [E]) 1 (by simp [E])).1]
    change BitVec.ofNat 32 tag.toNat = tag
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, hp, by rw [h1, h2]; decide, hs, htgt, by rw [h0]; exact hbad, ?_⟩
  simp only [InvalidType, h0, h2, hs, htgt, show (2#64).toNat = 2 from rfl]
  cases target <;> by_cases hx : idx.toNat < 2
  all_goals
    simp only [src, tgt, ↓reduceIte, Bool.false_eq_true] at hbad hgood
    simp only [src, tgt, hx, ↓reduceIte, Bool.false_eq_true, Nat.reduceAdd,
      show (0#32).toNat = 0 from rfl, hgood, true_and, false_and, or_false]
  all_goals first
    | (rw [show idx.toNat = 1 by omega, hbad]; omega)
    | omega

end SimplicityBin.BitMachinePrims
