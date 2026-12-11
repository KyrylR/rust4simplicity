import SimplicityBin.Sha256Compress
import SimplicityBin.ByteMem

/-! # `compress_2x32_into` and `compress_half_into`

The `bin-abi` instances `simplicity_core::sha256::compress_2x32_into::<Linked>` (at
`0x102a4`) and `compress_half_into::<Linked>` (at `0x105f8`) each

1. allocate a 112-byte frame `[sp - 112, sp)`, save `x30` and `x19` at its top, copy the
   64-byte block `left || right` (or `[0; 32] || right`) into its bottom with `ldrb`/`strb`,
   and the `[u32; 8]` IV into `[sp - 48, sp - 16)` with `ldp`/`stp` (142, resp. 80,
   instructions, ending with `bl r4s_sha256_compress`);
2. run `r4s_sha256_compress` on that state and block: `compress_machine_code_correct`,
   reused as is (3586 instructions);
3. store the eight result words big-endian into `*out` with `rev`/`lsr`/`strb`, restore
   `x19`, `x30`, `sp`, and return (71 instructions).

Each straight-line segment is symbolically simulated once; the byte copies are resolved
with the read-over-write rules of `ByteMem`. A 32-byte Merkle hash is read as the eight
big-endian words `hash_at` (`bytes_to_state`), as `Spec`'s `Hash256`. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-! ## Specification-side views -/

/-- The `[u8; 32]` at `a` as the eight big-endian words of a `Hash256` (`bytes_to_state`). -/
def hash_at (a : BitVec 64) (s : ArmState) : Hash256 :=
  ⟨be32_at a s, be32_at (a + 4#64) s, be32_at (a + 8#64) s, be32_at (a + 12#64) s,
   be32_at (a + 16#64) s, be32_at (a + 20#64) s, be32_at (a + 24#64) s, be32_at (a + 28#64) s⟩

/-- The sixteen block words `Spec`'s `compress2x32` hashes after `iv`. -/
def blockWords (L R : Hash256) : List (BitVec 32) :=
  [L.w0, L.w1, L.w2, L.w3, L.w4, L.w5, L.w6, L.w7, R.w0, R.w1, R.w2, R.w3, R.w4, R.w5, R.w6, R.w7]

theorem compress2x32_eq (iv L R : Hash256) :
    SHA256.compress2x32 iv L R = SHA256.compress iv (blockWords L R) := rfl

theorem compressHalf_eq (iv R : Hash256) :
    SHA256.compressHalf iv R = SHA256.compress iv (blockWords Hash256.zero R) := rfl

/-- Base of the 112-byte frame of either function, below the entry `sp`. -/
abbrev frame112 (e : ArmState) : BitVec 64 := r (.GPR 31#5) e - 112#64

/-- `stp w`/`ldp w` of a `[u32; 8]` and its big-endian serialization by `rev`, `lsr #8`,
`lsr #16`, `lsr #24` and four `strb`: the four stored bytes, read back big-endian, are the
word. -/
theorem rev_ser (b0 b1 b2 b3 : BitVec 8) (h₀ h₁ h₂ h₃ h₄) :
    setWidth 8 (rev_vector 32 32 8 (b3 ++ b2 ++ b1 ++ b0) h₀ h₁ h₂ h₃ h₄) ++
        (setWidth 8 ((rev_vector 32 32 8 (b3 ++ b2 ++ b1 ++ b0) h₀ h₁ h₂ h₃ h₄).rotateRight 8) &&&
          255#8 &&& 255#8) ++
        (setWidth 8 ((rev_vector 32 32 8 (b3 ++ b2 ++ b1 ++ b0) h₀ h₁ h₂ h₃ h₄).rotateRight 16) &&&
          255#8 &&& 255#8) ++
        (setWidth 8 ((rev_vector 32 32 8 (b3 ++ b2 ++ b1 ++ b0) h₀ h₁ h₂ h₃ h₄).rotateRight 24) &&&
          255#8 &&& 255#8) =
      b3 ++ b2 ++ b1 ++ b0 := by
  unfold rev_vector
  simp (disch := decide) only [↓reduceDIte, rev_elems_step, rev_elems_base]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals first
    | omega
    | simp (config := {decide := true}) (disch := decide) only [Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceMod, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false,
        ite_true, ite_false, Nat.zero_add, BitVec.getLsbD_of_ge, BitVec.getLsbD_ofNat,
        Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd]
  all_goals simp


/-! ## Entry conditions -/

/-- Entry to a `bin-abi` hash function at `entry` that reads the 32-byte inputs at the
addresses `ins` and writes the 32 bytes at `out` and at most `stack` bytes below `sp`:
`.text` and `.rodata` are loaded; `*out`, the stack region, `.text` and `.rodata` are
pairwise disjoint; and every input is disjoint from `*out` and from the stack region. Inputs
may overlap each other, `.text` or `.rodata` (the Merkle IVs live in `.rodata`). -/
structure HashPre (entry : BitVec 64) (stack : Nat) (ins : List (BitVec 64)) (out : BitVec 64)
    (s : ArmState) : Prop extends Entry text_program entry s where
  rodata_loaded : RodataLoaded s
  writes : Memory.Region.pairwiseSeparate
    [(out, 32), (r (.GPR 31) s - BitVec.ofNat 64 stack, stack), (text_base, text_size),
     (rodata_base, rodata_size)]
  reads : ∀ a ∈ ins, mem_separate' a 32 out 32 ∧
    mem_separate' a 32 (r (.GPR 31) s - BitVec.ofNat 64 stack) stack

/-- Registers a hash function returns with changed values (caller-saved). -/
abbrev hash_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 8#5,
   .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .GPR 14#5, .GPR 15#5, .GPR 16#5,
   .GPR 17#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

/-! ## Segment 1 of `compress_2x32_into`: frame, block and IV copies, `bl` -/

abbrev pre_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 19#5, .GPR 30#5, .GPR 31#5, .PC]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pre2x32_body (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_compress_2x32_into)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0 - 112#64) 112)
    (hIV : mem_separate' (r (.GPR 0#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (hL : mem_separate' (r (.GPR 1#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (hR : mem_separate' (r (.GPR 2#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (h_run : sf = run 142 s0) :
    r .PC sf = entry_r4s_sha256_compress ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    CheckSPAlignment sf ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 - 112#64 ∧
    r (.GPR 0#5) sf = r (.GPR 31#5) s0 - 112#64 + 64#64 ∧
    r (.GPR 1#5) sf = r (.GPR 31#5) s0 - 112#64 ∧ r (.GPR 19#5) sf = r (.GPR 3#5) s0 ∧
    r (.GPR 30#5) sf = entry_compress_2x32_into + 568#64 ∧
    (∀ f, f ∉ pre_clobbers → r f sf = r f s0) ∧
    block_at (r (.GPR 31#5) s0 - 112#64) sf =
      blockWords (hash_at (r (.GPR 1#5) s0) s0) (hash_at (r (.GPR 2#5) s0) s0) ∧
    state_at (r (.GPR 31#5) s0 - 112#64 + 64#64) sf = state_at (r (.GPR 0#5) s0) s0 ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 112#64 + 96#64) sf =
      r (.GPR 19#5) s0 ++ r (.GPR 30#5) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 112#64) 112 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_compress_2x32_into] at h_s0_pc
  simp only [block_at, be32_at, hash_at, blockWords, state_at, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  sym_n 142
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 112#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17 h_step_18 h_step_19
    h_step_20 h_step_21 h_step_22 h_step_23 h_step_24 h_step_25 h_step_26 h_step_27 h_step_28
    h_step_29 h_step_30 h_step_31 h_step_32 h_step_33 h_step_34 h_step_35 h_step_36 h_step_37
    h_step_38 h_step_39 h_step_40 h_step_41 h_step_42 h_step_43 h_step_44 h_step_45 h_step_46
    h_step_47 h_step_48 h_step_49 h_step_50 h_step_51 h_step_52 h_step_53 h_step_54 h_step_55
    h_step_56 h_step_57 h_step_58 h_step_59 h_step_60 h_step_61 h_step_62 h_step_63 h_step_64
    h_step_65 h_step_66 h_step_67 h_step_68 h_step_69 h_step_70 h_step_71 h_step_72 h_step_73
    h_step_74 h_step_75 h_step_76 h_step_77 h_step_78 h_step_79 h_step_80 h_step_81 h_step_82
    h_step_83 h_step_84 h_step_85 h_step_86 h_step_87 h_step_88 h_step_89 h_step_90 h_step_91
    h_step_92 h_step_93 h_step_94 h_step_95 h_step_96 h_step_97 h_step_98 h_step_99 h_step_100
    h_step_101 h_step_102 h_step_103 h_step_104 h_step_105 h_step_106 h_step_107 h_step_108
    h_step_109 h_step_110 h_step_111 h_step_112 h_step_113 h_step_114 h_step_115 h_step_116
    h_step_117 h_step_118 h_step_119 h_step_120 h_step_121 h_step_122 h_step_123 h_step_124
    h_step_125 h_step_126 h_step_127 h_step_128 h_step_129 h_step_130 h_step_131 h_step_132
    h_step_133 h_step_134 h_step_135 h_step_136 h_step_137 h_step_138 h_step_139 h_step_140
    h_step_141 h_step_142
  refine ⟨?regs, ?block, ?state, ?saved, ?mem⟩
  case regs =>
    simp only [pre_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  case mem =>
    intro n a hsep
    simp only [memory_rules] at *
    simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  all_goals simp only [memory_rules] at *
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [
    read_write_off_off, read_write_base_off, read_write_base_base,
    read_write_sep hL, read_write_sep_a hL, read_write_sep_b hL,
    read_write_sep hR, read_write_sep_a hR, read_write_sep_b hR, read_write_sep_ab hR,
    rdn_wr_sep hIV, rdn_wr_sep_a hIV, rdn_wr_sep_b hIV, rdn_wr_sep_ab hIV,
    rdn_wr_disj hF, rdn_wr_disj_b hF,
    rd4_wr8_lo hF, rd4_wr8_hi hF, ldp_lo hIV.ha, ldp_lo_a hIV.ha, ldp_hi hIV.ha, ldp_hi_a hIV.ha,
    read_bytes_write_bytes_self,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff, ↓reduceIte,
    BitVec.extractLsb'_eq_self, read_bytes_4]

/-! ## Segment 1 of `compress_half_into`: zero left half, copies, `bl` -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prehalf_body (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_compress_half_into)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0 - 112#64) 112)
    (hIV : mem_separate' (r (.GPR 0#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (hR : mem_separate' (r (.GPR 1#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (h_run : sf = run 80 s0) :
    r .PC sf = entry_r4s_sha256_compress ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    CheckSPAlignment sf ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 - 112#64 ∧
    r (.GPR 0#5) sf = r (.GPR 31#5) s0 - 112#64 + 64#64 ∧
    r (.GPR 1#5) sf = r (.GPR 31#5) s0 - 112#64 ∧ r (.GPR 19#5) sf = r (.GPR 2#5) s0 ∧
    r (.GPR 30#5) sf = entry_compress_half_into + 320#64 ∧
    (∀ f, f ∉ pre_clobbers → r f sf = r f s0) ∧
    block_at (r (.GPR 31#5) s0 - 112#64) sf =
      blockWords Hash256.zero (hash_at (r (.GPR 1#5) s0) s0) ∧
    state_at (r (.GPR 31#5) s0 - 112#64 + 64#64) sf = state_at (r (.GPR 0#5) s0) s0 ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 112#64 + 96#64) sf =
      r (.GPR 19#5) s0 ++ r (.GPR 30#5) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 112#64) 112 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_compress_half_into] at h_s0_pc
  simp only [block_at, be32_at, hash_at, blockWords, Hash256.zero, state_at, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  sym_n 80
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 112#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17 h_step_18 h_step_19
    h_step_20 h_step_21 h_step_22 h_step_23 h_step_24 h_step_25 h_step_26 h_step_27 h_step_28
    h_step_29 h_step_30 h_step_31 h_step_32 h_step_33 h_step_34 h_step_35 h_step_36 h_step_37
    h_step_38 h_step_39 h_step_40 h_step_41 h_step_42 h_step_43 h_step_44 h_step_45 h_step_46
    h_step_47 h_step_48 h_step_49 h_step_50 h_step_51 h_step_52 h_step_53 h_step_54 h_step_55
    h_step_56 h_step_57 h_step_58 h_step_59 h_step_60 h_step_61 h_step_62 h_step_63 h_step_64
    h_step_65 h_step_66 h_step_67 h_step_68 h_step_69 h_step_70 h_step_71 h_step_72 h_step_73
    h_step_74 h_step_75 h_step_76 h_step_77 h_step_78 h_step_79 h_step_80
  refine ⟨?regs, ?block, ?state, ?saved, ?mem⟩
  case regs =>
    simp only [pre_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  case mem =>
    intro n a hsep
    simp only [memory_rules] at *
    simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  all_goals simp only [memory_rules] at *
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [
    read_write_off_off, read_write_off_base, read_write_base_off, read_write_base_base,
    read_write_sep hR, read_write_sep_a hR, 
    rdn_wr_sep hIV, rdn_wr_sep_a hIV, rdn_wr_sep_b hIV, 
    rdn_wr_disj hF, rdn_wr_disj_b hF,
    rd4_wr8_lo hF, rd4_wr8_hi hF, ldp_lo hIV.ha, ldp_lo_a hIV.ha, ldp_hi hIV.ha, ldp_hi_a hIV.ha,
    read_bytes_write_bytes_self,
    BitVec.reduceSub, BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff, ↓reduceIte,
    BitVec.extractLsb'_eq_self, read_bytes_4, BitVec.reduceAppend, BitVec.reduceExtractLsb'
    ]

/-! ## Segment 3: big-endian result serialization, restore, `ret` -/

/-- Registers the 71 instructions after the `bl` write. -/
abbrev post_clobbers : List StateField :=
  [.GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 19#5, .GPR 30#5, .GPR 31#5, .PC]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem post2x32_body (s0 sf : ArmState) (x19v x30v : BitVec 64) (h_s0_pc : r .PC s0 = entry_compress_2x32_into + 568#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0) 112)
    (hO : mem_separate' (r (.GPR 31#5) s0) 112 (r (.GPR 19#5) s0) 32)
    (hsv : read_mem_bytes 16 (r (.GPR 31#5) s0 + 96#64) s0 = x19v ++ x30v)
    (h_run : sf = run 71 s0) :
    r .PC sf = x30v ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 112#64 ∧ r (.GPR 19#5) sf = x19v ∧
    r (.GPR 30#5) sf = x30v ∧
    (∀ f, f ∉ post_clobbers → r f sf = r f s0) ∧
    hash_at (r (.GPR 19#5) s0) sf = state_at (r (.GPR 31#5) s0 + 64#64) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 19#5) s0) 32 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_compress_2x32_into, BitVec.reduceAdd] at h_s0_pc
  simp only [hash_at, be32_at, state_at, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [memory_rules] at hsv
  sym_n 71
  case h_s70_sp_aligned => exact sp_aligned_add h_s69_sp_aligned 112#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17 h_step_18 h_step_19
    h_step_20 h_step_21 h_step_22 h_step_23 h_step_24 h_step_25 h_step_26 h_step_27 h_step_28
    h_step_29 h_step_30 h_step_31 h_step_32 h_step_33 h_step_34 h_step_35 h_step_36 h_step_37
    h_step_38 h_step_39 h_step_40 h_step_41 h_step_42 h_step_43 h_step_44 h_step_45 h_step_46
    h_step_47 h_step_48 h_step_49 h_step_50 h_step_51 h_step_52 h_step_53 h_step_54 h_step_55
    h_step_56 h_step_57 h_step_58 h_step_59 h_step_60 h_step_61 h_step_62 h_step_63 h_step_64
    h_step_65 h_step_66 h_step_67 h_step_68 h_step_69 h_step_70 h_step_71
  simp only [memory_rules] at *
  refine ⟨?pc, ?x19, ?x30, ?regs, ?hash, ?mem⟩
  case regs =>
    simp only [post_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  case mem =>
    intro n a hsep
    simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [
    read_write_off_off, read_write_base_off, read_write_base_base,
    rdn_wr_sep hO, rdn_wr_sep_b hO,
    ldp_lo hF, ldp_hi hF, hsv,
    extractLsb'_append_lo64, extractLsb'_append_hi64,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff, ↓reduceIte,
    BitVec.extractLsb'_eq_self, read_bytes_4, BitVec.add_assoc]
  all_goals simp only [rev_ser]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem posthalf_body (s0 sf : ArmState) (x19v x30v : BitVec 64) (h_s0_pc : r .PC s0 = entry_compress_half_into + 320#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0) 112)
    (hO : mem_separate' (r (.GPR 31#5) s0) 112 (r (.GPR 19#5) s0) 32)
    (hsv : read_mem_bytes 16 (r (.GPR 31#5) s0 + 96#64) s0 = x19v ++ x30v)
    (h_run : sf = run 71 s0) :
    r .PC sf = x30v ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 112#64 ∧ r (.GPR 19#5) sf = x19v ∧
    r (.GPR 30#5) sf = x30v ∧
    (∀ f, f ∉ post_clobbers → r f sf = r f s0) ∧
    hash_at (r (.GPR 19#5) s0) sf = state_at (r (.GPR 31#5) s0 + 64#64) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 19#5) s0) 32 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_compress_half_into, BitVec.reduceAdd] at h_s0_pc
  simp only [hash_at, be32_at, state_at, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [memory_rules] at hsv
  sym_n 71
  case h_s70_sp_aligned => exact sp_aligned_add h_s69_sp_aligned 112#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17 h_step_18 h_step_19
    h_step_20 h_step_21 h_step_22 h_step_23 h_step_24 h_step_25 h_step_26 h_step_27 h_step_28
    h_step_29 h_step_30 h_step_31 h_step_32 h_step_33 h_step_34 h_step_35 h_step_36 h_step_37
    h_step_38 h_step_39 h_step_40 h_step_41 h_step_42 h_step_43 h_step_44 h_step_45 h_step_46
    h_step_47 h_step_48 h_step_49 h_step_50 h_step_51 h_step_52 h_step_53 h_step_54 h_step_55
    h_step_56 h_step_57 h_step_58 h_step_59 h_step_60 h_step_61 h_step_62 h_step_63 h_step_64
    h_step_65 h_step_66 h_step_67 h_step_68 h_step_69 h_step_70 h_step_71
  simp only [memory_rules] at *
  refine ⟨?pc, ?x19, ?x30, ?regs, ?hash, ?mem⟩
  case regs =>
    simp only [post_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  case mem =>
    intro n a hsep
    simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [
    read_write_off_off, read_write_base_off, read_write_base_base,
    rdn_wr_sep hO, rdn_wr_sep_b hO,
    ldp_lo hF, ldp_hi hF, hsv,
    extractLsb'_append_lo64, extractLsb'_append_hi64,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff, ↓reduceIte,
    BitVec.extractLsb'_eq_self, read_bytes_4, BitVec.add_assoc]
  all_goals simp only [rev_ser]

/-! ## Composition -/

/-- What a `bin-abi` hash function guarantees on return: it wrote `H` to the 32 bytes at
`out`, returned to `x30` with no error and the program in place, preserved every register
but the caller-saved ones (in particular `x19`–`x30` and `sp`), and changed no memory outside
`*out` and the `stack` bytes below `sp`. -/
structure HashPost (stack : Nat) (out : BitVec 64) (H : Hash256) (s0 sf : ArmState) :
    Prop where
  err : read_err sf = .None
  pc : read_pc sf = r (.GPR 30) s0
  program : sf.program = text_program
  sp_aligned : CheckSPAlignment sf
  hash : hash_at out sf = H
  regs : REGS_UNCHANGED_EXCEPT [.GPR 0, .GPR 1, .GPR 2, .GPR 3, .GPR 4, .GPR 5, .GPR 6, .GPR 7,
    .GPR 8, .GPR 9, .GPR 10, .GPR 11, .GPR 12, .GPR 13, .GPR 14, .GPR 15, .GPR 16, .GPR 17,
    .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0)
  mem : MEM_UNCHANGED_EXCEPT [(out, 32), (r (.GPR 31) s0 - BitVec.ofNat 64 stack, stack)]
    (sf, s0)

theorem sp_aligned_of_sp {s s' : ArmState} (h : r (.GPR 31#5) s = r (.GPR 31#5) s')
    (h' : CheckSPAlignment s') : CheckSPAlignment s := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq, h] at h' ⊢
  exact h'

theorem pairwiseSeparate_three {a b c : Memory.Region} (hab : mem_separate' a.1 a.2 b.1 b.2)
    (hac : mem_separate' a.1 a.2 c.1 c.2) (hbc : mem_separate' b.1 b.2 c.1 c.2) :
    Memory.Region.pairwiseSeparate [a, b, c] := by
  simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, hab, hac, hbc]

theorem pairwiseSeparate_five {a b c d e : Memory.Region}
    (hab : mem_separate' a.1 a.2 b.1 b.2) (hac : mem_separate' a.1 a.2 c.1 c.2)
    (had : mem_separate' a.1 a.2 d.1 d.2) (hae : mem_separate' a.1 a.2 e.1 e.2)
    (hbc : mem_separate' b.1 b.2 c.1 c.2) (hbd : mem_separate' b.1 b.2 d.1 d.2)
    (hbe : mem_separate' b.1 b.2 e.1 e.2) (hcd : mem_separate' c.1 c.2 d.1 d.2)
    (hce : mem_separate' c.1 c.2 e.1 e.2) (hde : mem_separate' d.1 d.2 e.1 e.2) :
    Memory.Region.pairwiseSeparate [a, b, c, d, e] := by
  simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, hab, hac, had, hae, hbc, hbd,
    hbe, hcd, hce, hde]

/-- The callee-saved registers the three segments save and restore. -/
abbrev into_saved : List StateField := [.GPR 19#5, .GPR 30#5, .GPR 31#5]

set_option maxHeartbeats 0 in
/-- Composition shared by `compress_2x32_into` and `compress_half_into`: their first
segment's facts at the `bl` (`s1`), `compress_machine_code_correct` for the call, and the
last segment (`hpost`, at the return address `ret`). -/
theorem into_compose {entry out ret : BitVec 64} {ins : List (BitVec 64)} {iv : Hash256}
    {blk : List (BitVec 32)} (s0 s1 : ArmState) (h_pre : HashPre entry 272 ins out s0)
    (h1pc : r .PC s1 = entry_r4s_sha256_compress) (h1err : r .ERR s1 = .None)
    (h1prog : s1.program = text_program) (h1spa : CheckSPAlignment s1)
    (h1sp : r (.GPR 31#5) s1 = r (.GPR 31#5) s0 - 112#64)
    (h1x0 : r (.GPR 0#5) s1 = r (.GPR 31#5) s0 - 112#64 + 64#64)
    (h1x1 : r (.GPR 1#5) s1 = r (.GPR 31#5) s0 - 112#64)
    (h1x19 : r (.GPR 19#5) s1 = out) (h1x30 : r (.GPR 30#5) s1 = ret)
    (h1regs : ∀ f, f ∉ pre_clobbers → r f s1 = r f s0)
    (h1block : block_at (r (.GPR 31#5) s0 - 112#64) s1 = blk)
    (h1state : state_at (r (.GPR 31#5) s0 - 112#64 + 64#64) s1 = iv)
    (h1saved : read_mem_bytes 16 (r (.GPR 31#5) s0 - 112#64 + 96#64) s1 =
      r (.GPR 19#5) s0 ++ r (.GPR 30#5) s0)
    (h1mem : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 112#64) 112 →
      read_mem_bytes n a s1 = read_mem_bytes n a s0)
    (hpost : ∀ (s2 : ArmState) (x19v x30v : BitVec 64), r .PC s2 = ret →
      s2.program = text_program → r .ERR s2 = .None → CheckSPAlignment s2 →
      mem_legal' (r (.GPR 31#5) s2) 112 →
      mem_separate' (r (.GPR 31#5) s2) 112 (r (.GPR 19#5) s2) 32 →
      read_mem_bytes 16 (r (.GPR 31#5) s2 + 96#64) s2 = x19v ++ x30v →
      r .PC (run 71 s2) = x30v ∧ r .ERR (run 71 s2) = .None ∧
      (run 71 s2).program = text_program ∧
      r (.GPR 31#5) (run 71 s2) = r (.GPR 31#5) s2 + 112#64 ∧
      r (.GPR 19#5) (run 71 s2) = x19v ∧ r (.GPR 30#5) (run 71 s2) = x30v ∧
      (∀ f, f ∉ post_clobbers → r f (run 71 s2) = r f s2) ∧
      hash_at (r (.GPR 19#5) s2) (run 71 s2) = state_at (r (.GPR 31#5) s2 + 64#64) s2 ∧
      (∀ n a, mem_separate' a n (r (.GPR 19#5) s2) 32 →
        read_mem_bytes n a (run 71 s2) = read_mem_bytes n a s2)) :
    HashPost 272 out (SHA256.compress iv blk) s0 (run 71 (run 3586 s1)) := by
  obtain ⟨⟨-, -, hspa, -⟩, hrod, hw, -⟩ := h_pre
  simp only [BitVec.ofNat_eq_ofNat] at hw
  have hOS : mem_separate' out 32 (r (.GPR 31#5) s0 - 272#64) 272 := hw.get 0 1
  have hSt : mem_separate' (r (.GPR 31#5) s0 - 272#64) 272 text_base text_size := hw.get 1 2
  have hSr : mem_separate' (r (.GPR 31#5) s0 - 272#64) 272 rodata_base rodata_size :=
    hw.get 1 3
  have htr : mem_separate' text_base text_size rodata_base rodata_size := hw.get 2 3
  simp only [text_base, text_size, rodata_base, rodata_size] at hSt hSr
  have hF : mem_legal' (r (.GPR 31#5) s0 - 112#64) 112 := by mem_omega with [hOS]
  have hFO : mem_separate' (r (.GPR 31#5) s0 - 112#64) 112 out 32 := by mem_omega with [hOS]
  -- `r4s_sha256_compress`'s precondition at the `bl`.
  have hcpre : CompressPre s1 := by
    refine ⟨⟨h1pc, h1prog, h1spa, h1err⟩, ?_, ?_⟩
    · intro i hi
      rw [h1mem 1 _ (by simp only [rodata_size, rodata_base] at hi ⊢; mem_omega with [hSr])]
      exact hrod i hi
    · simp only [BitVec.ofNat_eq_ofNat, h1x0, h1x1, h1sp]
      apply pairwiseSeparate_five <;> dsimp only
      all_goals first
        | exact htr
        | (try simp only [text_base, text_size, rodata_base, rodata_size])
          mem_omega with [hOS, hSt, hSr]
  have hc := compress_machine_code_correct s1 (run 3586 s1) hcpre rfl
  have hcprog := compress_program_preserved s1 hcpre
  simp only [BitVec.ofNat_eq_ofNat, h1x0, h1x1, h1sp, h1state, h1block] at hc
  obtain ⟨hc_err, hc_state, -, hc_pc, hc_regs, hc_mem⟩ := hc
  generalize run 3586 s1 = s2 at hc_err hc_state hc_pc hc_regs hc_mem hcprog
  have h2sp : r (.GPR 31#5) s2 = r (.GPR 31#5) s0 - 112#64 :=
    (hc_regs _ (by decide)).trans h1sp
  have h2x19 : r (.GPR 19#5) s2 = out := (hc_regs _ (by decide)).trans h1x19
  have h2saved : read_mem_bytes 16 (r (.GPR 31#5) s2 + 96#64) s2 =
      r (.GPR 19#5) s0 ++ r (.GPR 30#5) s0 := by
    rw [h2sp, hc_mem _ _ (by
      apply pairwiseSeparate_three <;> dsimp only <;> mem_omega with [hOS])]
    exact h1saved
  obtain ⟨p_pc, p_err, p_prog, p_sp, p_x19, p_x30, p_regs, p_hash, p_mem⟩ :=
    hpost s2 _ _ (hc_pc.trans h1x30) hcprog hc_err
      (sp_aligned_of_sp ((hc_regs _ (by decide)).trans h1sp |>.trans h1sp.symm) h1spa)
      (h2sp ▸ hF) (h2sp ▸ h2x19 ▸ hFO) h2saved
  rw [h2x19] at p_hash p_mem
  rw [h2sp] at p_hash p_sp
  have hsp3 : r (.GPR 31#5) (run 71 s2) = r (.GPR 31#5) s0 := by
    rw [p_sp, BitVec.sub_add_cancel]
  refine ⟨p_err, p_pc, p_prog, sp_aligned_of_sp hsp3 hspa, ?_, ?_, ?_⟩
  · rw [p_hash, hc_state]
  · intro f hf
    by_cases hs : f ∈ into_saved
    · simp only [into_saved, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact p_x19
      · exact p_x30
      · exact hsp3
    · have hf' : f ∉ hash_clobbers ++ into_saved := fun h => (List.mem_append.1 h).elim hf hs
      rw [p_regs f (not_mem_of_subset (by decide) hf'),
        hc_regs f (not_mem_of_subset (by decide) hf'),
        h1regs f (not_mem_of_subset (by decide) hf')]
  · intro n a hsep
    simp only [BitVec.ofNat_eq_ofNat] at hsep
    have ha0 : mem_separate' a n out 32 := hsep.get 0 1
    have ha1 : mem_separate' a n (r (.GPR 31#5) s0 - 272#64) 272 := hsep.get 0 2
    rw [p_mem n a ha0, hc_mem n a (by
      apply pairwiseSeparate_three <;> dsimp only <;> mem_omega with [hOS, ha1]),
      h1mem n a (by mem_omega with [hOS, ha1])]

/-! ## The whole functions -/

theorem compress_2x32_into_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_compress_2x32_into 272 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0)
    (h_run : sf = run 3799 s0) :
    HashPost 272 (r (.GPR 3) s0)
      (SHA256.compress2x32 (state_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
        (hash_at (r (.GPR 2) s0) s0)) s0 sf := by
  have hsplit : run 3799 s0 = run 71 (run 3586 (run 142 s0)) := by
    rw [← run_plus, ← run_plus]
  rw [hsplit] at h_run
  subst h_run
  rw [compress2x32_eq]
  have hrd := h_pre.reads
  simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hrd
  obtain ⟨⟨-, hS0⟩, ⟨-, hS1⟩, ⟨-, hS2⟩⟩ := hrd
  have hOS : mem_separate' (r (.GPR 3#5) s0) 32 (r (.GPR 31#5) s0 - 272#64) 272 :=
    h_pre.writes.get 0 1
  obtain ⟨h1pc, h1err, h1prog, h1spa, h1sp, h1x0, h1x1, h1x19, h1x30, h1regs, h1block, h1state,
      h1saved, h1mem⟩ :=
    pre2x32_body s0 (run 142 s0) h_pre.pc h_pre.program h_pre.err h_pre.sp_aligned
      (by mem_omega with [hOS]) (by mem_omega with [hS0]) (by mem_omega with [hS1])
      (by mem_omega with [hS2]) rfl
  exact into_compose s0 (run 142 s0) h_pre h1pc h1err h1prog h1spa h1sp h1x0 h1x1 h1x19 h1x30
    h1regs h1block h1state h1saved h1mem
    (fun s2 x19v x30v hpc hprog herr hspa hF hO hsv =>
      post2x32_body s2 (run 71 s2) x19v x30v hpc hprog herr hspa hF hO hsv rfl)

theorem compress_half_into_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_compress_half_into 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3737 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (SHA256.compressHalf (state_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  have hsplit : run 3737 s0 = run 71 (run 3586 (run 80 s0)) := by
    rw [← run_plus, ← run_plus]
  rw [hsplit] at h_run
  subst h_run
  rw [compressHalf_eq]
  have hrd := h_pre.reads
  simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hrd
  obtain ⟨⟨-, hS0⟩, ⟨-, hS1⟩⟩ := hrd
  have hOS : mem_separate' (r (.GPR 2#5) s0) 32 (r (.GPR 31#5) s0 - 272#64) 272 :=
    h_pre.writes.get 0 1
  obtain ⟨h1pc, h1err, h1prog, h1spa, h1sp, h1x0, h1x1, h1x19, h1x30, h1regs, h1block, h1state,
      h1saved, h1mem⟩ :=
    prehalf_body s0 (run 80 s0) h_pre.pc h_pre.program h_pre.err h_pre.sp_aligned
      (by mem_omega with [hOS]) (by mem_omega with [hS0]) (by mem_omega with [hS1]) rfl
  exact into_compose s0 (run 80 s0) h_pre h1pc h1err h1prog h1spa h1sp h1x0 h1x1 h1x19 h1x30
    h1regs h1block h1state h1saved h1mem
    (fun s2 x19v x30v hpc hprog herr hspa hF hO hsv =>
      posthalf_body s2 (run 71 s2) x19v x30v hpc hprog herr hspa hF hO hsv rfl)

end SimplicityBin.SHA256
