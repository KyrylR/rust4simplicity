import Arm.Memory.SeparateAutomation

/-! # Memory lemmas for `[u32; 8]` buffers accessed with `ldp`/`stp wN`

Context-free facts about little-endian 4- and 8-byte accesses, plus the read-back
and frame lemmas for the four `stp` that `r4s_sha256_round` uses to write `*out`. -/

namespace SimplicityBin

open BitVec

theorem extractLsb'_append_lo32 (hi lo : BitVec 32) : extractLsb' 0 32 (hi ++ lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem extractLsb'_append_hi32 (hi lo : BitVec 32) : extractLsb' 32 32 (hi ++ lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

private theorem toNat_add4_sub (a : BitVec 64) (h : mem_legal' a 8) :
    (a + 4#64).toNat - a.toNat = 4 := by
  have := mem_legal'_def h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Reading back the low word of an `stp wLo, wHi, [a]`. -/
theorem read4_write8_lo (mem : Memory) (a : BitVec 64) (h : mem_legal' a 8) (hi lo : BitVec 32) :
    Memory.read_bytes 4 a (Memory.write_bytes 8 a (hi ++ lo) mem) = lo := by
  simp_mem
  simp only [Nat.sub_self, BitVec.extractLsBytes]
  exact extractLsb'_append_lo32 hi lo

/-- Reading back the high word of an `stp wLo, wHi, [a]`. -/
theorem read4_write8_hi (mem : Memory) (a : BitVec 64) (h : mem_legal' a 8) (hi lo : BitVec 32) :
    Memory.read_bytes 4 (a + 4#64) (Memory.write_bytes 8 a (hi ++ lo) mem) = hi := by
  simp_mem
  simp only [toNat_add4_sub a h, BitVec.extractLsBytes]
  exact extractLsb'_append_hi32 hi lo

/-- An `ldp wLo, wHi, [a]` reads two adjacent little-endian words. -/
theorem read8_lo (mem : Memory) (a : BitVec 64) (h : mem_legal' a 8) :
    extractLsb' 0 32 (Memory.read_bytes 8 a mem) = Memory.read_bytes 4 a mem := by
  generalize hv : Memory.read_bytes 8 a mem = v
  simp_mem
  simp only [Nat.sub_self, BitVec.extractLsBytes]

theorem read8_hi (mem : Memory) (a : BitVec 64) (h : mem_legal' a 8) :
    extractLsb' 32 32 (Memory.read_bytes 8 a mem) = Memory.read_bytes 4 (a + 4#64) mem := by
  generalize hv : Memory.read_bytes 8 a mem = v
  simp_mem
  simp only [toNat_add4_sub a h, BitVec.extractLsBytes]

private theorem add_add4 (a : BitVec 64) (k k4 : BitVec 64) (h : k + 4#64 = k4) :
    a + k4 = a + k + 4#64 := by rw [BitVec.add_assoc, h]

/-- Read-back of a `[u32; 8]` written by four `stp wN, wM` in the order `rustc` chose for
`r4s_sha256_round` (`+8`, `+24`, `+0`, `+16`). -/
theorem stp4_readback (mem : Memory) (a : BitVec 64) (h : mem_legal' a 32)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    let m := Memory.write_bytes 8 (a + 16#64) (a5 ++ a4) (Memory.write_bytes 8 a (a1 ++ a0)
      (Memory.write_bytes 8 (a + 24#64) (a7 ++ a6)
        (Memory.write_bytes 8 (a + 8#64) (a3 ++ a2) mem)))
    Memory.read_bytes 4 a m = a0 ∧ Memory.read_bytes 4 (a + 4#64) m = a1 ∧
    Memory.read_bytes 4 (a + 8#64) m = a2 ∧ Memory.read_bytes 4 (a + 12#64) m = a3 ∧
    Memory.read_bytes 4 (a + 16#64) m = a4 ∧ Memory.read_bytes 4 (a + 20#64) m = a5 ∧
    Memory.read_bytes 4 (a + 24#64) m = a6 ∧ Memory.read_bytes 4 (a + 28#64) m = a7 := by
  intro m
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
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        add_add4 a 8#64 12#64 rfl]
    exact read4_write8_hi _ (a + 8#64) (by mem_omega) a3 a2
  · simp only [m]
    exact read4_write8_lo _ (a + 16#64) (by mem_omega) a5 a4
  · simp only [m]
    rw [add_add4 a 16#64 20#64 rfl]
    exact read4_write8_hi _ (a + 16#64) (by mem_omega) a5 a4
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]
    exact read4_write8_lo _ (a + 24#64) (by mem_omega) a7 a6
  · simp only [m]
    rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
        add_add4 a 24#64 28#64 rfl]
    exact read4_write8_hi _ (a + 24#64) (by mem_omega) a7 a6

/-- The same four `stp` change no byte outside `[a, a + 32)`. -/
theorem stp4_frame (mem : Memory) (a : BitVec 64) (h : mem_legal' a 32)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n a 32) (v0 v1 v2 v3 : BitVec 64) :
    Memory.read_bytes n addr (Memory.write_bytes 8 (a + 16#64) v2 (Memory.write_bytes 8 a v0
      (Memory.write_bytes 8 (a + 24#64) v3 (Memory.write_bytes 8 (a + 8#64) v1 mem)))) =
    Memory.read_bytes n addr mem := by
  rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega),
      Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]

end SimplicityBin
