import Arm.Memory.SeparateAutomation
import SimplicityBin.Sha256Round
import SimplicityBin.Sha256Ring
import SimplicityBin.MemLemmas

/-! # Context-free lemmas for `r4s_sha256_compress`

Kernel-checked facts about the instruction forms that `rustc` selected for
`compress_into`, stated without any machine state:

- register-offset addressing (`[xN, xM, lsl #2]`) and the ring indices
  `t % 16`, `(t + 1) % 16`, … that the loop computes with `and xD, xN, #0xf`;
- the `Z` flag of `cmp xN, #imm`;
- read-back of the 4-byte ring stores;
- the bridges from the selected `Ch`, `Σ`, `σ` instruction sequences to `Spec`. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-! ## Register-offset addressing and ring indices -/

/-- `ExtendReg(x, UXTX, 2)` once LNSym has fixed the width at `min 64 (64 - 2)`: the
offset of `[xN, xM, lsl #2]`. -/
theorem lsl2_eq (x : BitVec 64) : setWidth 64 (setWidth 62 x ++ 0#2) = x <<< 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, hi,
    decide_true, Bool.true_and]
  by_cases h : i < 2
  · simp [h]
  · simp only [h, ite_false, decide_false, Bool.not_false, Bool.true_and]
    simp only [show i - 2 < 62 from by omega, decide_true, Bool.true_and]

theorem ofNat_lsl2 (t : Nat) : BitVec.ofNat 64 t <<< 2 = BitVec.ofNat 64 (4 * t) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  omega

theorem ofNat_succ (t : Nat) : BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- The byte offset of ring slot `x % 16` (`and xD, xN, #0xf` then `lsl #2`). -/
theorem and15_lsl2 (x : BitVec 64) :
    (x &&& 15#64) <<< 2 = BitVec.ofNat 64 (4 * (x.toNat % 16)) := by
  have h15 : x.toNat &&& 15 = x.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reducePow, Nat.reduceMod, h15]
  omega

theorem idx_t (t : Nat) (ht : t < 64) :
    (BitVec.ofNat 64 t &&& 15#64) <<< 2 = BitVec.ofNat 64 (4 * (t % 16)) := by
  rw [and15_lsl2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)]

theorem idx_succ (t : Nat) (ht : t < 64) :
    ((BitVec.ofNat 64 t + 1#64) &&& 15#64) <<< 2 = BitVec.ofNat 64 (4 * ((t + 1) % 16)) := by
  rw [and15_lsl2]
  congr 3
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- `add wD, wN, #c` then `and xD, xD, #0xf`: slot `(t + c) % 16`. -/
theorem idx_add32 (t c : Nat) (ht : t < 64) (hc : c < 16) :
    (setWidth 64 (setWidth 32 (BitVec.ofNat 64 t) + BitVec.ofNat 32 c) &&& 15#64) <<< 2 =
      BitVec.ofNat 64 (4 * ((t + c) % 16)) := by
  rw [and15_lsl2]
  congr 3
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-! ## `cmp xN, #imm` -/

/-- `Z` after `cmp xN, #c` (`SUBS xzr, xN, #c`, i.e. `AddWithCarry xN (~~~c) 1`) for a counter
`n ≤ c`: set exactly when the counter reaches `c`. -/
theorem cmp_z (n c : Nat) (y : BitVec 64) (hy : y.toNat + c + 1 = 2 ^ 64) (hn : n ≤ c) :
    (AddWithCarry (BitVec.ofNat 64 n) y 1#1).snd.z = if n = c then 1#1 else 0#1 := by
  have hy' := y.isLt
  simp only [AddWithCarry, make_pstate, BitVec.zero_eq]
  split <;> split <;> rename_i h1 h2
  · rfl
  · exfalso; apply h2
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this
    omega
  · exfalso; apply h1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  · rfl

/-! ## Memory -/

/-- Read-back of a store of the same size at the same address. -/
theorem read_bytes_write_bytes_same' (m : Memory) (a : BitVec 64) (n : Nat) (h : mem_legal' a n)
    (v : BitVec (n * 8)) : Memory.read_bytes n a (Memory.write_bytes n a v m) = v := by
  rw [Memory.read_bytes_write_bytes_eq_of_mem_subset' ⟨h, h, BitVec.le_refl a, Nat.le_refl _⟩,
    Nat.sub_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.extractLsBytes, BitVec.getLsbD_extractLsb',
    Nat.zero_mul, Nat.zero_add, hi, decide_true, Bool.true_and]

/-- Storing word `v` into slot `t % 16` of a ring of sixteen `u32` at `F`. -/
theorem ring_store (m : Memory) (F : BitVec 64) (hF : mem_legal' F 160) (t : Nat)
    (v : BitVec 32) (R : Nat → BitVec 32)
    (hR : ∀ j < 16, Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * j)) m = R j) :
    ∀ j < 16, Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * j))
        (Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * (t % 16))) v m) =
      if j = t % 16 then v else R j := by
  intro j hj
  have := hF.omega_def
  split
  · subst j
    exact read_bytes_write_bytes_same' _ _ 4 (by mem_omega) v
  · rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact hR j hj

/-! ## Bridges from the selected instructions to `Spec` -/

/-- LLVM ORs the two disjoint halves of `Ch` (`bic`, `and`, `orr`). -/
theorem ch_orr (e f g : BitVec 32) : g &&& ~~~e ||| f &&& e = SHA256.ch e f g := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [SHA256.ch, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
    BitVec.getLsbD_not]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> simp_all

theorem ssig0_32 (x : BitVec 32) :
    extractLsb' 7 32 (x ++ x) ^^^ x.rotateRight 18 ^^^ x.ushiftRight 3 = SHA256.ssig0 x := by
  simp only [SHA256.ssig0, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 7 < 32)]
  rfl

theorem ssig1_32 (x : BitVec 32) :
    extractLsb' 17 32 (x ++ x) ^^^ x.rotateRight 19 ^^^ x.ushiftRight 10 = SHA256.ssig1 x := by
  simp only [SHA256.ssig1, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 17 < 32)]
  rfl

/-- `u32::from_be_bytes([b0, b1, b2, b3])` as `rustc` lowered it: three `orr`s gather the
bytes little-endian, then `rev w11, w11` swaps them. -/
theorem rev_gather (b0 b1 b2 b3 : BitVec 8) (h₀ h₁ h₂ h₃ h₄) :
    rev_vector 32 32 8
        (setWidth 32 b0 ||| setWidth 32 b1 <<< 8 ||| setWidth 32 b3 <<< 24 |||
          setWidth 32 b2 <<< 16) h₀ h₁ h₂ h₃ h₄ =
      b0 ++ b1 ++ b2 ++ b3 := by
  unfold rev_vector
  simp (disch := decide) only [↓reduceDIte, rev_elems_step, rev_elems_base]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals first
    | omega
    | simp (disch := decide) only [Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, decide_true,
        decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.not_true,
        Bool.not_false, Bool.or_false, Bool.false_or, ite_true, ite_false, Nat.zero_add,
        BitVec.getLsbD_of_ge]

/-! ## Saved register pairs -/

theorem extractLsb'_append_lo64 (hi lo : BitVec 64) : extractLsb' 0 64 (hi ++ lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem extractLsb'_append_hi64 (hi lo : BitVec 64) : extractLsb' 64 64 (hi ++ lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

/-! ## Multi-byte reads -/

private theorem getLsbD_mem_congr (m : Memory) {x y : BitVec 64} {i j : Nat} (hxy : x = y)
    (hij : i = j) : (m x).getLsbD i = (m y).getLsbD j := by
  subst hxy hij; rfl

/-- A 4-byte little-endian read, byte by byte. -/
theorem read_bytes_4 (m : Memory) (a : BitVec 64) :
    Memory.read_bytes 4 a m =
      Memory.read (a + 3#64) m ++ Memory.read (a + 2#64) m ++ Memory.read (a + 1#64) m ++
        Memory.read a m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, Memory.getLsbD_read_bytes (show 4 ≤ 2 ^ 64 by decide),
    Memory.getLsbD_read, Nat.reduceMul]
  repeat' split
  all_goals try simp (disch := omega) only [decide_eq_true, Bool.true_and]
  all_goals exact getLsbD_mem_congr m (by bv_omega) (by omega)

/-- A 32-byte little-endian read as eight 4-byte words. -/
theorem read_bytes_32 (m : Memory) (a : BitVec 64) (h : mem_legal' a 32) :
    Memory.read_bytes 32 a m =
      Memory.read_bytes 4 (a + 28#64) m ++ Memory.read_bytes 4 (a + 24#64) m ++
        Memory.read_bytes 4 (a + 20#64) m ++ Memory.read_bytes 4 (a + 16#64) m ++
        Memory.read_bytes 4 (a + 12#64) m ++ Memory.read_bytes 4 (a + 8#64) m ++
        Memory.read_bytes 4 (a + 4#64) m ++ Memory.read_bytes 4 a m := by
  have ha := h.omega_def
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, Memory.getLsbD_read_bytes (show 32 ≤ 2 ^ 64 by decide),
    Memory.getLsbD_read_bytes (show 4 ≤ 2 ^ 64 by decide), Nat.reduceMul]
  repeat' split
  all_goals try simp (disch := omega) only [decide_eq_true, Bool.true_and]
  all_goals exact getLsbD_mem_congr m (by bv_omega) (by omega)

/-- The 64 little-endian words of `.rodata` are `Spec`'s round constants `K₀ … K₆₃`. -/
theorem rodata_words :
    ∀ t : Fin 64, rodata.getD (4 * t.val + 3) 0#8 ++ rodata.getD (4 * t.val + 2) 0#8 ++
        rodata.getD (4 * t.val + 1) 0#8 ++ rodata.getD (4 * t.val) 0#8 = SHA256.k t.val := by
  decide

/-! ## The epilogue's stores -/

/-- Read-back of a `[u32; 8]` written by four `stp wN, wM` in the order `rustc` chose for
`r4s_sha256_compress` (`+8`, `+16`, `+0`, `+24`). -/
theorem stp4_readback' (mem : Memory) (a : BitVec 64) (h : mem_legal' a 32)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    let m := Memory.write_bytes 8 (a + 24#64) (a7 ++ a6) (Memory.write_bytes 8 a (a1 ++ a0)
      (Memory.write_bytes 8 (a + 16#64) (a5 ++ a4)
        (Memory.write_bytes 8 (a + 8#64) (a3 ++ a2) mem)))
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
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_lo _ a (by mem_omega) a1 a0
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_hi _ a (by mem_omega) a1 a0
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_lo _ (a + 8#64) (by mem_omega) a3 a2
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega), e12]
    exact read4_write8_hi _ (a + 8#64) (by mem_omega) a3 a2
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_lo _ (a + 16#64) (by mem_omega) a5 a4
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega), e20]
    exact read4_write8_hi _ (a + 16#64) (by mem_omega) a5 a4
  · simp only [m]
    exact read4_write8_lo _ (a + 24#64) (by mem_omega) a7 a6
  · simp only [m]
    rw [e28]
    exact read4_write8_hi _ (a + 24#64) (by mem_omega) a7 a6

/-- The same four `stp` change no byte outside `[a, a + 32)`. -/
theorem stp4_frame' (mem : Memory) (a : BitVec 64)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n a 32) (v0 v1 v2 v3 : BitVec 64) :
    Memory.read_bytes n addr (Memory.write_bytes 8 (a + 24#64) v3 (Memory.write_bytes 8 a v0
      (Memory.write_bytes 8 (a + 16#64) v2 (Memory.write_bytes 8 (a + 8#64) v1 mem)))) =
    Memory.read_bytes n addr mem := by
  rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]

/-! ## Stack alignment (`sub sp, sp, #0xa0` / `add sp, sp, #0xa0`) -/

theorem aligned_sub_const (x c : BitVec 64) (hx : Aligned x 4) (hc : c.toNat % 16 = 0) :
    Aligned (x - c) 4 := by
  simp only [Aligned, BitVec.zero_eq] at *
  have hx' := congrArg BitVec.toNat hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  omega

theorem aligned_add_const (x c : BitVec 64) (hx : Aligned x 4) (hc : c.toNat % 16 = 0) :
    Aligned (x + c) 4 := by
  simp only [Aligned, BitVec.zero_eq] at *
  have hx' := congrArg BitVec.toNat hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

theorem sp_aligned_sub {s : ArmState} (h : CheckSPAlignment s) (c : BitVec 64)
    (hc : c.toNat % 16 = 0) : Aligned (r (.GPR 31#5) s - c) 4 := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] at h
  exact aligned_sub_const _ _ h hc

theorem sp_aligned_add {s : ArmState} (h : CheckSPAlignment s) (c : BitVec 64)
    (hc : c.toNat % 16 = 0) : Aligned (r (.GPR 31#5) s + c) 4 := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] at h
  exact aligned_add_const _ _ h hc

/-! ## The 160-byte stack frame `[F, F + 160)`

`[F, F + 64)` is the ring `w`, `[F + 64, F + 160)` the six saved register pairs. -/

theorem ring_slot_same (m : Memory) (F : BitVec 64) (hF : mem_legal' F 160) (k : Nat)
    (hk : k < 16) (v : BitVec 32) :
    Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * k))
      (Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * k)) v m) = v := by
  have := hF.omega_def
  exact read_bytes_write_bytes_same' _ _ 4 (by mem_omega) v

theorem ring_slot_other (m : Memory) (F : BitVec 64) (hF : mem_legal' F 160) (j k : Nat)
    (hj : j < 16) (hk : k < 16) (hne : j ≠ k) (v : BitVec 32) :
    Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * j))
      (Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * k)) v m) =
    Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * j)) m := by
  have := hF.omega_def
  rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]

theorem ring_slot_outside (m : Memory) (F : BitVec 64) (k : Nat) (hk : k < 16) (v : BitVec 32)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n F 160) :
    Memory.read_bytes n addr (Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * k)) v m) =
    Memory.read_bytes n addr m := by
  rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]

theorem ring_slot_saved (m : Memory) (F : BitVec 64) (hF : mem_legal' F 160) (k : Nat)
    (hk : k < 16) (v : BitVec 32) (o : BitVec 64) (ho₁ : 64 ≤ o.toNat) (ho₂ : o.toNat ≤ 144) :
    Memory.read_bytes 16 (F + o) (Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * k)) v m) =
    Memory.read_bytes 16 (F + o) m := by
  have := hF.omega_def
  rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]

/-- The prologue's ten 16-byte stores, innermost first: six register pairs at
`F + 64 .. F + 144`, then zeros at `F + 48, F + 32, F + 16, F`. -/
abbrev prologue_mem (m : Memory) (F : BitVec 64) (v1 v2 v3 v4 v5 v6 : BitVec 128) : Memory :=
  Memory.write_bytes 16 F 0#128 <| Memory.write_bytes 16 (F + 16#64) 0#128 <|
  Memory.write_bytes 16 (F + 32#64) 0#128 <| Memory.write_bytes 16 (F + 48#64) 0#128 <|
  Memory.write_bytes 16 (F + 144#64) v6 <| Memory.write_bytes 16 (F + 128#64) v5 <|
  Memory.write_bytes 16 (F + 112#64) v4 <| Memory.write_bytes 16 (F + 96#64) v3 <|
  Memory.write_bytes 16 (F + 80#64) v2 <| Memory.write_bytes 16 (F + 64#64) v1 m

/-- Skip a 16-byte store separate from the read. -/
macro "skip16" : tactic => `(tactic|
  rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)])

theorem prologue_saved (m : Memory) (F : BitVec 64) (hF : mem_legal' F 160)
    (v1 v2 v3 v4 v5 v6 : BitVec 128) :
    Memory.read_bytes 16 (F + 64#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v1 ∧
    Memory.read_bytes 16 (F + 80#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v2 ∧
    Memory.read_bytes 16 (F + 96#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v3 ∧
    Memory.read_bytes 16 (F + 112#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v4 ∧
    Memory.read_bytes 16 (F + 128#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v5 ∧
    Memory.read_bytes 16 (F + 144#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v6 := by
  have := hF.omega_def
  simp only [prologue_mem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · skip16; skip16; skip16; skip16; skip16; skip16; skip16; skip16; skip16
    exact read_bytes_write_bytes_same' _ _ 16 (by mem_omega) _
  · skip16; skip16; skip16; skip16; skip16; skip16; skip16; skip16
    exact read_bytes_write_bytes_same' _ _ 16 (by mem_omega) _
  · skip16; skip16; skip16; skip16; skip16; skip16; skip16
    exact read_bytes_write_bytes_same' _ _ 16 (by mem_omega) _
  · skip16; skip16; skip16; skip16; skip16; skip16
    exact read_bytes_write_bytes_same' _ _ 16 (by mem_omega) _
  · skip16; skip16; skip16; skip16; skip16
    exact read_bytes_write_bytes_same' _ _ 16 (by mem_omega) _
  · skip16; skip16; skip16; skip16
    exact read_bytes_write_bytes_same' _ _ 16 (by mem_omega) _

theorem prologue_outside (m : Memory) (F : BitVec 64) (v1 v2 v3 v4 v5 v6 : BitVec 128)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n F 160) :
    Memory.read_bytes n addr (prologue_mem m F v1 v2 v3 v4 v5 v6) = Memory.read_bytes n addr m := by
  simp only [prologue_mem]
  skip16; skip16; skip16; skip16; skip16; skip16; skip16; skip16; skip16; skip16

/-- A byte of the 64-byte block at `A` lies outside a region separate from the block. -/
theorem block_byte_sep {A F : BitVec 64} {n : Nat} (hsep : mem_separate' A 64 F n) (i c : Nat)
    (hi : i < 16) (hc : c < 4) :
    mem_separate' (A + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 c) 1 F n := by
  mem_omega

theorem block_byte_sep0 {A F : BitVec 64} {n : Nat} (hsep : mem_separate' A 64 F n) (i : Nat)
    (hi : i < 16) : mem_separate' (A + BitVec.ofNat 64 (4 * i)) 1 F n := by
  mem_omega

/-- `x9` (the block cursor, `+3` for `ldrb` offsets) after one loop-1 pass. -/
theorem x9_step (x : BitVec 64) (i : Nat) :
    x + BitVec.ofNat 64 (4 * i) + 3#64 + 4#64 = x + BitVec.ofNat 64 (4 * (i + 1)) + 3#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The four 8-byte `ldp`/`stp` slots of a 32-byte `[u32; 8]` are legal. -/
theorem legal_quarters {a : BitVec 64} (h : mem_legal' a 32) :
    mem_legal' a 8 ∧ mem_legal' (a + 8#64) 8 ∧ mem_legal' (a + 16#64) 8 ∧
      mem_legal' (a + 24#64) 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> mem_omega

/-- The words of a 32-byte region separate from `[F, F + n)` are separate from it. -/
theorem word_sep0 {a F : BitVec 64} {n : Nat} (h : mem_separate' a 32 F n) :
    mem_separate' a 4 F n := by
  mem_omega

theorem word_sep {a F : BitVec 64} {n : Nat} (h : mem_separate' a 32 F n) (o : BitVec 64)
    (ho : o.toNat + 4 ≤ 32) : mem_separate' (a + o) 4 F n := by
  mem_omega

/-- A `K` word (the first 256 bytes of `.rodata`) is separate from what `.rodata` is
separate from. -/
theorem rodata_word_sep {a F : BitVec 64} {m n : Nat} (h : mem_separate' a m F n)
    (hm : 256 ≤ m) (t : Nat) (ht : t < 64) :
    mem_separate' (a + BitVec.ofNat 64 (4 * t)) 4 F n := by
  mem_omega

/-- The saved-register slots `[F + o, F + o + 16)` are separate from the `*state` stores. -/
theorem saved_sep {X0 F : BitVec 64} (h : mem_separate' X0 32 F 160) (o k : BitVec 64)
    (ho₁ : 64 ≤ o.toNat) (ho₂ : o.toNat ≤ 144) (hk : k.toNat ≤ 24) :
    mem_separate' (F + o) 16 (X0 + k) 8 := by
  mem_omega

theorem saved_sep0 {X0 F : BitVec 64} (h : mem_separate' X0 32 F 160) (o : BitVec 64)
    (ho₁ : 64 ≤ o.toNat) (ho₂ : o.toNat ≤ 144) : mem_separate' (F + o) 16 X0 8 := by
  mem_omega

/-! ## Register lists -/

theorem not_mem_of_subset {l₁ l₂ : List StateField} (h : ∀ x ∈ l₁, x ∈ l₂) {f : StateField}
    (hf : f ∉ l₂) : f ∉ l₁ :=
  fun hm => hf (h f hm)

end SimplicityBin.SHA256
