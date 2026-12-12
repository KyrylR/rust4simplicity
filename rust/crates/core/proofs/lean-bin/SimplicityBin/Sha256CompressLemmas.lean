import SimplicityBin.Sha256Round

/-! # Schedule ring and context-free lemmas for `r4s_sha256_compress`

Equivalence between the 16-word schedule ring and `Spec`'s `SHA256.compressLoop`,
plus kernel-checked facts about register-offset addressing, ring slots, `cmp`,
`rev`, `.rodata` round constants, and the 160-byte stack frame. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-! ## The 16-word schedule ring -/

def ringNext (t : Nat) (R : Nat → BitVec 32) : BitVec 32 :=
  SHA256.ssig1 (R ((t + 14) % 16)) + R ((t + 9) % 16) + SHA256.ssig0 (R ((t + 1) % 16)) +
    R (t % 16)

def ringUpd (t : Nat) (R : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  if j = t % 16 then ringNext t R else R j

def ringWindow (t : Nat) (R : Nat → BitVec 32) : List (BitVec 32) :=
  [R (t % 16), R ((t + 1) % 16), R ((t + 2) % 16), R ((t + 3) % 16),
   R ((t + 4) % 16), R ((t + 5) % 16), R ((t + 6) % 16), R ((t + 7) % 16),
   R ((t + 8) % 16), R ((t + 9) % 16), R ((t + 10) % 16), R ((t + 11) % 16),
   R ((t + 12) % 16), R ((t + 13) % 16), R ((t + 14) % 16), R ((t + 15) % 16)]

def ringLoop : Nat → Hash256 → (Nat → BitVec 32) → Hash256 × (Nat → BitVec 32)
  | 0, S, R => (S, R)
  | t + 1, S, R =>
    let p := ringLoop t S R
    (SHA256.round p.1 (SHA256.k t) (p.2 (t % 16)), ringUpd t p.2)

theorem kList_drop (t : Nat) (h : t < 64) :
    SHA256.kList.drop t = SHA256.k t :: SHA256.kList.drop (t + 1) := by
  have h' : t < SHA256.kList.length := by rw [SHA256.kList_length]; exact h
  rw [List.drop_eq_getElem_cons h', SHA256.k, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h', Option.getD_some]

theorem compressLoop_ring_step (t : Nat) (ks : List (BitVec 32)) (S : Hash256)
    (R : Nat → BitVec 32) :
    SHA256.compressLoop (SHA256.k t :: ks) (ringWindow t R) S =
      SHA256.compressLoop ks (ringWindow (t + 1) (ringUpd t R))
        (SHA256.round S (SHA256.k t) (R (t % 16))) := by
  simp only [ringWindow, SHA256.compressLoop]; congr 1
  simp only [ringUpd, ringNext, Nat.add_assoc, Nat.reduceAdd, Nat.add_mod_right,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    split <;> first | rfl | omega | exact absurd trivial ‹_›

theorem compressLoop_ringLoop (S : Hash256) (R : Nat → BitVec 32) :
    ∀ t, t ≤ 64 →
      SHA256.compressLoop (SHA256.kList.drop t) (ringWindow t (ringLoop t S R).2)
          (ringLoop t S R).1 =
        SHA256.compressLoop SHA256.kList (ringWindow 0 R) S
  | 0, _ => rfl
  | t + 1, h => by
    rw [← compressLoop_ringLoop S R t (by omega), kList_drop t (by omega),
      compressLoop_ring_step]; rfl

theorem compress_eq_ringLoop (H : Hash256) (R : Nat → BitVec 32) :
    SHA256.compress H (ringWindow 0 R) = SHA256.addState H (ringLoop 64 H R).1 := by
  have h := compressLoop_ringLoop H R 64 (Nat.le_refl 64)
  rw [show SHA256.kList.drop 64 = [] from rfl] at h
  rw [SHA256.compress, ← h]; simp only [SHA256.compressLoop]

/-! ## Register-offset addressing, ring indices, and `cmp` -/

theorem lsl2_eq (x : BitVec 64) : setWidth 64 (setWidth 62 x ++ 0#2) = x <<< 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, hi,
    decide_true, Bool.true_and]
  by_cases h : i < 2
  · simp [h]
  · simp [h, show i - 2 < 62 from by omega]

theorem ofNat_lsl2 (t : Nat) : BitVec.ofNat 64 t <<< 2 = BitVec.ofNat 64 (4 * t) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]; omega

theorem ofNat_succ (t : Nat) : BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega

theorem and15_lsl2 (x : BitVec 64) :
    (x &&& 15#64) <<< 2 = BitVec.ofNat 64 (4 * (x.toNat % 16)) := by
  have h15 : x.toNat &&& 15 = x.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reducePow, Nat.reduceMod, h15]; omega

theorem idx_t (t : Nat) (ht : t < 64) :
    (BitVec.ofNat 64 t &&& 15#64) <<< 2 = BitVec.ofNat 64 (4 * (t % 16)) := by
  rw [and15_lsl2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)]

theorem idx_succ (t : Nat) (ht : t < 64) :
    ((BitVec.ofNat 64 t + 1#64) &&& 15#64) <<< 2 = BitVec.ofNat 64 (4 * ((t + 1) % 16)) := by
  rw [and15_lsl2]; congr 3
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega

theorem idx_add32 (t c : Nat) (ht : t < 64) (hc : c < 16) :
    (setWidth 64 (setWidth 32 (BitVec.ofNat 64 t) + BitVec.ofNat 32 c) &&& 15#64) <<< 2 =
      BitVec.ofNat 64 (4 * ((t + c) % 16)) := by
  rw [and15_lsl2]; congr 3
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega

theorem cmp_z (n c : Nat) (y : BitVec 64) (hy : y.toNat + c + 1 = 2 ^ 64) (hn : n ≤ c) :
    (AddWithCarry (BitVec.ofNat 64 n) y 1#1).snd.z = if n = c then 1#1 else 0#1 := by
  have hy' := y.isLt
  rw [awc_z, BitVec.toNat_ofNat, show (1#1).toNat = 1 by rfl, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  split <;> split <;> first | rfl | omega

/-! ## Instruction bridges and multi-byte reads -/

theorem ssig0_32 (x : BitVec 32) :
    extractLsb' 7 32 (x ++ x) ^^^ x.rotateRight 18 ^^^ x.ushiftRight 3 = SHA256.ssig0 x := by
  simp only [SHA256.ssig0, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 7 < 32)]; rfl

theorem ssig1_32 (x : BitVec 32) :
    extractLsb' 17 32 (x ++ x) ^^^ x.rotateRight 19 ^^^ x.ushiftRight 10 = SHA256.ssig1 x := by
  simp only [SHA256.ssig1, SHA256.rotr, extr_self_eq_rotateRight _ _ (by decide : 17 < 32)]; rfl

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

abbrev extractLsb'_append_lo64 (hi lo : BitVec 64) := extractLsb'_append_lo hi lo
abbrev extractLsb'_append_hi64 (hi lo : BitVec 64) := extractLsb'_append_hi hi lo

private theorem getLsbD_mem_congr (m : Memory) {x y : BitVec 64} {i j : Nat} (hxy : x = y)
    (hij : i = j) : (m x).getLsbD i = (m y).getLsbD j := by
  subst hxy hij; rfl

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

theorem rodata_words :
    ∀ t : Fin 64, rodata.getD (4 * t.val + 3) 0#8 ++ rodata.getD (4 * t.val + 2) 0#8 ++
        rodata.getD (4 * t.val + 1) 0#8 ++ rodata.getD (4 * t.val) 0#8 = SHA256.k t.val := by
  decide

/-! ## Epilogue stores and the 160-byte stack frame -/

theorem stp4_readback' (mem : Memory) (a : BitVec 64) (h : mem_legal' a 32)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    let m := Memory.write_bytes 8 (a + 24#64) (a7 ++ a6) (Memory.write_bytes 8 a (a1 ++ a0)
      (Memory.write_bytes 8 (a + 16#64) (a5 ++ a4) (Memory.write_bytes 8 (a + 8#64) (a3 ++ a2) mem)))
    Memory.read_bytes 4 a m = a0 ∧ Memory.read_bytes 4 (a + 4#64) m = a1 ∧
    Memory.read_bytes 4 (a + 8#64) m = a2 ∧ Memory.read_bytes 4 (a + 12#64) m = a3 ∧
    Memory.read_bytes 4 (a + 16#64) m = a4 ∧ Memory.read_bytes 4 (a + 20#64) m = a5 ∧
    Memory.read_bytes 4 (a + 24#64) m = a6 ∧ Memory.read_bytes 4 (a + 28#64) m = a7 := by
  close_stp4_readback h

theorem stp4_frame' (mem : Memory) (a : BitVec 64)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n a 32) (v0 v1 v2 v3 : BitVec 64) :
    Memory.read_bytes n addr (Memory.write_bytes 8 (a + 24#64) v3 (Memory.write_bytes 8 a v0
      (Memory.write_bytes 8 (a + 16#64) v2 (Memory.write_bytes 8 (a + 8#64) v1 mem)))) =
    Memory.read_bytes n addr mem := by
  close_stp4_frame hsep

theorem ring_store (m : Memory) (F : BitVec 64) (hF : mem_legal' F 160) (t : Nat)
    (v : BitVec 32) (R : Nat → BitVec 32)
    (hR : ∀ j < 16, Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * j)) m = R j) :
    ∀ j < 16, Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * j))
        (Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * (t % 16))) v m) =
      if j = t % 16 then v else R j := by
  intro j hj; have := hF.omega_def
  split
  · subst j; exact read_bytes_write_bytes_self (by decide)
  · rw [Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (by mem_omega)]; exact hR j hj

theorem ring_slot_same (m : Memory) (F : BitVec 64) (k : Nat) (v : BitVec 32) :
    Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * k))
      (Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * k)) v m) = v :=
  read_bytes_write_bytes_self (by decide)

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

abbrev prologue_mem (m : Memory) (F : BitVec 64) (v1 v2 v3 v4 v5 v6 : BitVec 128) : Memory :=
  Memory.write_bytes 16 F 0#128 <| Memory.write_bytes 16 (F + 16#64) 0#128 <|
  Memory.write_bytes 16 (F + 32#64) 0#128 <| Memory.write_bytes 16 (F + 48#64) 0#128 <|
  Memory.write_bytes 16 (F + 144#64) v6 <| Memory.write_bytes 16 (F + 128#64) v5 <|
  Memory.write_bytes 16 (F + 112#64) v4 <| Memory.write_bytes 16 (F + 96#64) v3 <|
  Memory.write_bytes 16 (F + 80#64) v2 <| Memory.write_bytes 16 (F + 64#64) v1 m

theorem prologue_saved (m : Memory) (F : BitVec 64) (hF : mem_legal' F 160)
    (v1 v2 v3 v4 v5 v6 : BitVec 128) :
    Memory.read_bytes 16 (F + 64#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v1 ∧
    Memory.read_bytes 16 (F + 80#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v2 ∧
    Memory.read_bytes 16 (F + 96#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v3 ∧
    Memory.read_bytes 16 (F + 112#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v4 ∧
    Memory.read_bytes 16 (F + 128#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v5 ∧
    Memory.read_bytes 16 (F + 144#64) (prologue_mem m F v1 v2 v3 v4 v5 v6) = v6 := by
  mem_simp [prologue_mem, rdn_wr_disj hF, rdn_wr_disj_b hF, read_bytes_write_bytes_self, _root_.and_self]

theorem prologue_outside (m : Memory) (F : BitVec 64) (v1 v2 v3 v4 v5 v6 : BitVec 128)
    (n : Nat) (addr : BitVec 64) (hsep : mem_separate' addr n F 160) :
    Memory.read_bytes n addr (prologue_mem m F v1 v2 v3 v4 v5 v6) = Memory.read_bytes n addr m := by
  mem_simp [prologue_mem, rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, Nat.le_refl]

theorem block_byte_sep {A F : BitVec 64} {n : Nat} (hsep : mem_separate' A 64 F n) (i c : Nat)
    (hi : i < 16) (hc : c < 4) :
    mem_separate' (A + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 c) 1 F n := by mem_omega

theorem block_byte_sep0 {A F : BitVec 64} {n : Nat} (hsep : mem_separate' A 64 F n) (i : Nat)
    (hi : i < 16) : mem_separate' (A + BitVec.ofNat 64 (4 * i)) 1 F n := by mem_omega

theorem x9_step (x : BitVec 64) (i : Nat) :
    x + BitVec.ofNat 64 (4 * i) + 3#64 + 4#64 = x + BitVec.ofNat 64 (4 * (i + 1)) + 3#64 := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem word_sep0 {a F : BitVec 64} {n : Nat} (h : mem_separate' a 32 F n) :
    mem_separate' a 4 F n := by mem_omega

theorem word_sep {a F : BitVec 64} {n : Nat} (h : mem_separate' a 32 F n) (o : BitVec 64)
    (ho : o.toNat + 4 ≤ 32) : mem_separate' (a + o) 4 F n := by mem_omega

theorem rodata_word_sep {a F : BitVec 64} {m n : Nat} (h : mem_separate' a m F n)
    (hm : 256 ≤ m) (t : Nat) (ht : t < 64) :
    mem_separate' (a + BitVec.ofNat 64 (4 * t)) 4 F n := by mem_omega

end SimplicityBin.SHA256
