import SimplicityBin.Sha256Compress
import SimplicityBin.ByteMem

/-! # `compress_2x32_into` and `compress_half_into`

Each `bin-abi` instance allocates a 112-byte frame, copies the block and IV into
it, calls `r4s_sha256_compress` (reusing `compress_machine_code_correct`), then
serializes the 8 words big-endian to `*out`, restores `x19`/`x30`/`sp`, and returns. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-! ## Specification-side views and entry/exit contracts -/

def hash_at (a : BitVec 64) (s : ArmState) : Hash256 :=
  ⟨be32_at a s, be32_at (a + 4#64) s, be32_at (a + 8#64) s, be32_at (a + 12#64) s,
   be32_at (a + 16#64) s, be32_at (a + 20#64) s, be32_at (a + 24#64) s, be32_at (a + 28#64) s⟩

theorem hash_at_congr {s' s : ArmState} {A : BitVec 64}
    (h : ∀ k < 32, read_mem_bytes 1 (A + BitVec.ofNat 64 k) s' =
      read_mem_bytes 1 (A + BitVec.ofNat 64 k) s) : hash_at A s' = hash_at A s := by
  have h0 := h 0 (by decide); simp only [BitVec.add_zero] at h0
  simp only [hash_at, be32_at, BitVec.add_assoc, BitVec.reduceAdd, h0]; simp (disch := decide) only [h]

def blockWords (L R : Hash256) : List (BitVec 32) :=
  [L.w0, L.w1, L.w2, L.w3, L.w4, L.w5, L.w6, L.w7, R.w0, R.w1, R.w2, R.w3, R.w4, R.w5, R.w6, R.w7]

theorem compress2x32_eq (iv L R : Hash256) :
    SHA256.compress2x32 iv L R = SHA256.compress iv (blockWords L R) := rfl

theorem compressHalf_eq (iv R : Hash256) :
    SHA256.compressHalf iv R = SHA256.compress iv (blockWords Hash256.zero R) := rfl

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

structure HashPre (entry : BitVec 64) (stack : Nat) (ins : List (BitVec 64)) (out : BitVec 64)
    (s : ArmState) : Prop extends Entry text_program entry s where
  rodata_loaded : RodataLoaded s
  writes : Memory.Region.pairwiseSeparate
    [(out, 32), (r (.GPR 31) s - BitVec.ofNat 64 stack, stack), (text_base, text_size),
     (rodata_base, rodata_size)]
  reads : ∀ a ∈ ins, mem_separate' a 32 out 32 ∧
    mem_separate' a 32 (r (.GPR 31) s - BitVec.ofNat 64 stack) stack

abbrev hash_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 8#5,
   .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .GPR 14#5, .GPR 15#5, .GPR 16#5,
   .GPR 17#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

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

/-! ## Segments 1 and 3 -/

private abbrev pre_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 19#5, .GPR 30#5, .GPR 31#5, .PC]

private abbrev post_clobbers : List StateField :=
  [.GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 19#5, .GPR 30#5, .GPR 31#5, .PC]

private def PreResult (ret : BitVec 64) (out : BitVec 64) (blk : List (BitVec 32))
    (s0 sf : ArmState) : Prop :=
  r .PC sf = entry_r4s_sha256_compress ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
  CheckSPAlignment sf ∧ r (.GPR 31#5) sf = r (.GPR 31#5) s0 - 112#64 ∧
  r (.GPR 0#5) sf = r (.GPR 31#5) s0 - 112#64 + 64#64 ∧
  r (.GPR 1#5) sf = r (.GPR 31#5) s0 - 112#64 ∧ r (.GPR 19#5) sf = out ∧
  r (.GPR 30#5) sf = ret ∧ (∀ f, f ∉ pre_clobbers → r f sf = r f s0) ∧
  block_at (r (.GPR 31#5) s0 - 112#64) sf = blk ∧
  state_at (r (.GPR 31#5) s0 - 112#64 + 64#64) sf = state_at (r (.GPR 0#5) s0) s0 ∧
  read_mem_bytes 16 (r (.GPR 31#5) s0 - 112#64 + 96#64) sf =
    r (.GPR 19#5) s0 ++ r (.GPR 30#5) s0 ∧
  (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 112#64) 112 →
    read_mem_bytes n a sf = read_mem_bytes n a s0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pre2x32_body (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_compress_2x32_into)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0 - 112#64) 112)
    (hIV : mem_separate' (r (.GPR 0#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (hL : mem_separate' (r (.GPR 1#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (hR : mem_separate' (r (.GPR 2#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (h_run : sf = run 142 s0) :
    PreResult (entry_compress_2x32_into + 568#64) (r (.GPR 3#5) s0)
      (blockWords (hash_at (r (.GPR 1#5) s0) s0) (hash_at (r (.GPR 2#5) s0) s0)) s0 sf := by
  simp only [entry_compress_2x32_into] at h_s0_pc
  simp only [PreResult, block_at, be32_at, hash_at, blockWords, state_at, List.ofFn_succ,
    List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  have hIVa := hIV.ha
  sym_n 142
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 112#64 (by decide)
  refine ⟨?regs, ?block, ?state, ?saved, ?mem⟩
  case regs => sym_regs [pre_clobbers]
  case mem =>
    intro n a hsep
    mem_simp [rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, Nat.le_refl]
  all_goals
    mem_simp [read_write_off_off, read_write_base_off, read_write_base_base,
      read_write_sep hL, read_write_sep_a hL, read_write_sep_b hL,
      read_write_sep hR, read_write_sep_a hR, read_write_sep_b hR, read_write_sep_ab hR,
      rdn_wr_sep hIV, rdn_wr_sep_a hIV, rdn_wr_sep_b hIV, rdn_wr_sep_ab hIV,
      rdn_wr_disj hF, rdn_wr_disj_b hF, rd4_wr8_lo hF, rd4_wr8_hi hF,
      ldp_lo hIVa, ldp_lo_a hIVa, ldp_hi hIVa, ldp_hi_a hIVa, read_bytes_write_bytes_self,
      BitVec.reduceAdd, Nat.reduceLT, Nat.reduceMul, ↓reduceIte, BitVec.extractLsb'_eq_self, read_bytes_4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem prehalf_body (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_compress_half_into)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0 - 112#64) 112)
    (hIV : mem_separate' (r (.GPR 0#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (hR : mem_separate' (r (.GPR 1#5) s0) 32 (r (.GPR 31#5) s0 - 112#64) 112)
    (h_run : sf = run 80 s0) :
    PreResult (entry_compress_half_into + 320#64) (r (.GPR 2#5) s0)
      (blockWords Hash256.zero (hash_at (r (.GPR 1#5) s0) s0)) s0 sf := by
  simp only [entry_compress_half_into] at h_s0_pc
  simp only [PreResult, block_at, be32_at, hash_at, blockWords, Hash256.zero, state_at,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.reduceMul, Nat.reduceAdd,
    Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  have hIVa := hIV.ha
  sym_n 80
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 112#64 (by decide)
  refine ⟨?regs, ?block, ?state, ?saved, ?mem⟩
  case regs => sym_regs [pre_clobbers]
  case mem =>
    intro n a hsep
    mem_simp [rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, Nat.le_refl]
  all_goals
    mem_simp [read_write_off_off, read_write_off_base, read_write_base_off, read_write_base_base,
      read_write_sep hR, read_write_sep_a hR, rdn_wr_sep hIV, rdn_wr_sep_a hIV, rdn_wr_sep_b hIV,
      rdn_wr_disj hF, rdn_wr_disj_b hF, rd4_wr8_lo hF, rd4_wr8_hi hF,
      ldp_lo hIVa, ldp_lo_a hIVa, ldp_hi hIVa, ldp_hi_a hIVa, read_bytes_write_bytes_self,
      BitVec.reduceSub, BitVec.reduceAdd, Nat.reduceLT, Nat.reduceMul, ↓reduceIte,
      BitVec.extractLsb'_eq_self, read_bytes_4, BitVec.reduceAppend, BitVec.reduceExtractLsb']

private def PostBody (pc : BitVec 64) : Prop :=
  ∀ (s0 sf : ArmState) (x19v x30v : BitVec 64), r .PC s0 = pc → s0.program = text_program →
    r .ERR s0 = .None → CheckSPAlignment s0 → mem_legal' (r (.GPR 31#5) s0) 112 →
    mem_separate' (r (.GPR 31#5) s0) 112 (r (.GPR 19#5) s0) 32 →
    read_mem_bytes 16 (r (.GPR 31#5) s0 + 96#64) s0 = x19v ++ x30v → sf = run 71 s0 →
    r .PC sf = x30v ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 112#64 ∧ r (.GPR 19#5) sf = x19v ∧
    r (.GPR 30#5) sf = x30v ∧ (∀ f, f ∉ post_clobbers → r f sf = r f s0) ∧
    hash_at (r (.GPR 19#5) s0) sf = state_at (r (.GPR 31#5) s0 + 64#64) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 19#5) s0) 32 →
      read_mem_bytes n a sf = read_mem_bytes n a s0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem post_bodies :
    PostBody (entry_compress_2x32_into + 568#64) ∧ PostBody (entry_compress_half_into + 320#64) := by
  constructor <;>
    intro s0 sf x19v x30v h_s0_pc h_s0_program h_s0_err h_s0_sp_aligned hF hO hsv h_run
  all_goals
    simp only [entry_compress_2x32_into, entry_compress_half_into, BitVec.reduceAdd] at h_s0_pc
    simp only [hash_at, be32_at, state_at, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [memory_rules] at hsv
    sym_n 71
    case h_s70_sp_aligned => exact sp_aligned_add h_s69_sp_aligned 112#64 (by decide)
    refine ⟨?_, ?_, ?_, ?regs, ?_, ?mem⟩
    case regs => sym_regs [post_clobbers]
    case mem =>
      intro n a hsep
      mem_simp [rdn_wr_sep_a hsep, rdn_wr_sep_ab hsep, Nat.le_refl]
    all_goals mem_simp [read_write_off_off, read_write_base_off, read_write_base_base,
      rdn_wr_sep hO, rdn_wr_sep_b hO, ldp_lo hF, ldp_hi hF, hsv,
      extractLsb'_append_lo64, extractLsb'_append_hi64, BitVec.reduceAdd, Nat.reduceLT, Nat.reduceMul,
      ↓reduceIte, BitVec.extractLsb'_eq_self, read_bytes_4, BitVec.add_assoc]
    all_goals simp only [rev_ser]

/-! ## Composition and whole functions -/

private abbrev into_saved : List StateField := [.GPR 19#5, .GPR 30#5, .GPR 31#5]

set_option maxHeartbeats 0 in
private theorem into_compose {entry out ret : BitVec 64} {ins : List (BitVec 64)}
    {blk : List (BitVec 32)} (s0 s1 : ArmState) (h_pre : HashPre entry 272 ins out s0)
    (h1 : PreResult ret out blk s0 s1) (hpost : PostBody ret) :
    HashPost 272 out (SHA256.compress (state_at (r (.GPR 0#5) s0) s0) blk) s0
      (run 71 (run 3586 s1)) := by
  obtain ⟨⟨-, -, hspa, -⟩, hrod, hw, -⟩ := h_pre
  obtain ⟨h1pc, h1err, h1prog, h1spa, h1sp, h1x0, h1x1, h1x19, h1x30, h1regs, h1block, h1state,
      h1saved, h1mem⟩ := h1
  simp only [BitVec.ofNat_eq_ofNat] at hw
  have hOS : mem_separate' out 32 (r (.GPR 31#5) s0 - 272#64) 272 := hw.get 0 1
  have hSt : mem_separate' (r (.GPR 31#5) s0 - 272#64) 272 text_base text_size := hw.get 1 2
  have hSr : mem_separate' (r (.GPR 31#5) s0 - 272#64) 272 rodata_base rodata_size := hw.get 1 3
  have htr : mem_separate' text_base text_size rodata_base rodata_size := hw.get 2 3
  simp only [text_base, text_size, rodata_base, rodata_size] at hSt hSr
  have hF : mem_legal' (r (.GPR 31#5) s0 - 112#64) 112 := by mem_omega with [hOS]
  have hFO : mem_separate' (r (.GPR 31#5) s0 - 112#64) 112 out 32 := by mem_omega with [hOS]
  have hcpre : CompressPre s1 := by
    refine ⟨⟨h1pc, h1prog, h1spa, h1err⟩, fun i hi => ?_, ?_⟩
    · rw [h1mem 1 _ (by simp only [rodata_size, rodata_base] at hi ⊢; mem_omega with [hSr])]
      exact hrod i hi
    · simp only [BitVec.ofNat_eq_ofNat, h1x0, h1x1, h1sp]
      apply pairwiseSeparate_five <;> dsimp only
      all_goals first
        | exact htr
        | ((try simp only [text_base, text_size, rodata_base, rodata_size]); mem_omega with [hOS, hSt, hSr])
  have hc := compress_machine_code_correct s1 (run 3586 s1) hcpre rfl
  have hcprog := compress_program_preserved s1 hcpre
  simp only [BitVec.ofNat_eq_ofNat, h1x0, h1x1, h1sp, h1state, h1block] at hc
  obtain ⟨hc_err, hc_state, -, hc_pc, hc_regs, hc_mem⟩ := hc
  generalize run 3586 s1 = s2 at hc_err hc_state hc_pc hc_regs hc_mem hcprog
  have h2sp : r (.GPR 31#5) s2 = r (.GPR 31#5) s0 - 112#64 := (hc_regs _ (by decide)).trans h1sp
  have h2x19 : r (.GPR 19#5) s2 = out := (hc_regs _ (by decide)).trans h1x19
  have h2saved : read_mem_bytes 16 (r (.GPR 31#5) s2 + 96#64) s2 =
      r (.GPR 19#5) s0 ++ r (.GPR 30#5) s0 := by
    rw [h2sp, hc_mem _ _ (by apply pairwiseSeparate_three <;> dsimp only <;> mem_omega with [hOS])]
    exact h1saved
  obtain ⟨p_pc, p_err, p_prog, p_sp, p_x19, p_x30, p_regs, p_hash, p_mem⟩ :=
    hpost s2 _ _ _ (hc_pc.trans h1x30) hcprog hc_err
      (sp_aligned_of_sp (hc_regs _ (by decide)) h1spa) (h2sp ▸ hF) (h2sp ▸ h2x19 ▸ hFO) h2saved rfl
  rw [h2x19] at p_hash p_mem; rw [h2sp] at p_hash p_sp
  have hsp3 : r (.GPR 31#5) (run 71 s2) = r (.GPR 31#5) s0 := by rw [p_sp, BitVec.sub_add_cancel]
  refine ⟨p_err, p_pc, p_prog, sp_aligned_of_sp hsp3 hspa, by rw [p_hash, hc_state], ?_, ?_⟩
  · intro f hf
    by_cases hs : f ∈ into_saved
    · simp only [into_saved, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
    · have hf' : f ∉ hash_clobbers ++ into_saved := fun h => (List.mem_append.1 h).elim hf hs
      rw [p_regs f (not_mem_of_subset (by decide) hf'),
        hc_regs f (not_mem_of_subset (by decide) hf'),
        h1regs f (not_mem_of_subset (by decide) hf')]
  · intro n a hsep; simp only [BitVec.ofNat_eq_ofNat] at hsep
    have ha0 : mem_separate' a n out 32 := hsep.get 0 1
    have ha1 : mem_separate' a n (r (.GPR 31#5) s0 - 272#64) 272 := hsep.get 0 2
    rw [p_mem n a ha0, hc_mem n a (by apply pairwiseSeparate_three <;> dsimp only <;> mem_omega with [hOS, ha1]),
      h1mem n a (by mem_omega with [hOS, ha1])]

theorem compress_2x32_into_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_compress_2x32_into 272 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0) (h_run : sf = run 3799 s0) :
    HashPost 272 (r (.GPR 3) s0)
      (SHA256.compress2x32 (state_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
        (hash_at (r (.GPR 2) s0) s0)) s0 sf := by
  rw [show run 3799 s0 = run 71 (run 3586 (run 142 s0)) by rw [← run_plus, ← run_plus]] at h_run
  subst h_run; rw [compress2x32_eq]
  have hrd := h_pre.reads
  simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hrd
  obtain ⟨⟨-, hS0⟩, ⟨-, hS1⟩, ⟨-, hS2⟩⟩ := hrd
  have hOS : mem_separate' (r (.GPR 3#5) s0) 32 (r (.GPR 31#5) s0 - 272#64) 272 := h_pre.writes.get 0 1
  exact into_compose s0 (run 142 s0) h_pre
    (pre2x32_body s0 _ h_pre.pc h_pre.program h_pre.err h_pre.sp_aligned (by mem_omega with [hOS])
      (by mem_omega with [hS0]) (by mem_omega with [hS1]) (by mem_omega with [hS2]) rfl)
    post_bodies.1

theorem compress_half_into_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_compress_half_into 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3737 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (SHA256.compressHalf (state_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  rw [show run 3737 s0 = run 71 (run 3586 (run 80 s0)) by rw [← run_plus, ← run_plus]] at h_run
  subst h_run; rw [compressHalf_eq]
  have hrd := h_pre.reads
  simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hrd
  obtain ⟨⟨-, hS0⟩, ⟨-, hS1⟩⟩ := hrd
  have hOS : mem_separate' (r (.GPR 2#5) s0) 32 (r (.GPR 31#5) s0 - 272#64) 272 := h_pre.writes.get 0 1
  exact into_compose s0 (run 80 s0) h_pre
    (prehalf_body s0 _ h_pre.pc h_pre.program h_pre.err h_pre.sp_aligned (by mem_omega with [hOS])
      (by mem_omega with [hS0]) (by mem_omega with [hS1]) rfl)
    post_bodies.2

/-! ## Shared entry witness for the hash and block exports -/

def hashesMem (le0 : Bool) (hs : Nat → Hash256) : Memory := fun a =>
  if (a - 0x30000#64).toNat < 160 then
    extractLsb' (8 * (if le0 && (a - 0x30000#64).toNat < 32 then (a - 0x30000#64).toNat % 4
      else 3 - (a - 0x30000#64).toNat % 4)) 8
      (hashWord (hs ((a - 0x30000#64).toNat / 32)) ((a - 0x30000#64).toNat % 32 / 4))
  else rodataMem a

def hashesRegs (entry : BitVec 64) : ArmState :=
  w (.GPR 5) 0x300a0#64 <| argsRegs5 text_program entry 0x30000#64 0x30020#64 0x30040#64
    0x30060#64 0x30080#64 0x50000#64

theorem hashes_witness (entry : BitVec 64) (le0 : Bool) (hs : Nat → Hash256) : ∃ s0 : ArmState,
    Entry text_program entry s0 ∧ RodataLoaded s0 ∧
    r (.GPR 0) s0 = 0x30000#64 ∧ r (.GPR 1) s0 = 0x30020#64 ∧ r (.GPR 2) s0 = 0x30040#64 ∧
    r (.GPR 3) s0 = 0x30060#64 ∧ r (.GPR 4) s0 = 0x30080#64 ∧ r (.GPR 5) s0 = 0x300a0#64 ∧
    r (.GPR 31) s0 = 0x50000#64 ∧ r (.GPR 30) s0 = 0x100000#64 ∧
    (le0 = false → hash_at 0x30000#64 s0 = hs 0) ∧ (le0 = true → state_at 0x30000#64 s0 = hs 0) ∧
    hash_at 0x30020#64 s0 = hs 1 ∧ hash_at 0x30040#64 s0 = hs 2 ∧
    hash_at 0x30060#64 s0 = hs 3 ∧ hash_at 0x30080#64 s0 = hs 4 := by
  let s0 : ArmState := { hashesRegs entry with mem := hashesMem le0 hs }
  have hr : ∀ f, r f s0 = r f (hashesRegs entry) := fun f => by cases f <;> with_unfolding_all rfl
  have hmem : ∀ n a, read_mem_bytes n a s0 = Memory.read_bytes n a (hashesMem le0 hs) :=
    fun n a => by simp only [s0, memory_rules]
  refine ⟨s0, ⟨(hr .PC).trans (by with_unfolding_all rfl),
      by simp [s0, hashesRegs, argsRegs5, entryState, state_simp_rules, set_program],
      by have sp' : r (.GPR 31#5) s0 = 0x50000#64 := (hr _).trans (by with_unfolding_all rfl)
         simp only [CheckSPAlignment, Aligned, read_gpr, sp']; decide,
      (hr .ERR).trans (by with_unfolding_all rfl)⟩,
    ?rodata, (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    ?h0, ?s0, ?h1, ?h2, ?h3, ?h4⟩
  case rodata =>
    intro i hi; simp only [rodata_size] at hi; rw [hmem, Memory.read_bytes_one_eq]
    show hashesMem le0 hs (rodata_base + BitVec.ofNat 64 i) = _
    have h0 : ¬ (rodata_base + BitVec.ofNat 64 i - 0x30000#64).toNat < 160 := by
      simp only [rodata_base]; bv_omega
    have h2 : rodata_base + BitVec.ofNat 64 i - rodata_base = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have h3 : (BitVec.ofNat 64 i).toNat = i := by simp only [BitVec.toNat_ofNat]; omega
    simp only [hashesMem, rodataMem, h0, h2, h3, rodata_size, hi, ↓reduceIte]
  all_goals try (intro hle; subst hle)
  all_goals
    simp only [hash_at, be32_at, state_at, hmem, read_bytes_4, Memory.read_bytes_one_eq,
      Memory.read, read_store, hashesMem, BitVec.reduceAdd, BitVec.reduceSub,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
      Nat.reduceLT, Nat.reduceSub, Bool.and_false, Bool.and_true,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hashWord,
      Hash256.wordToBytes_roundtrip]
  all_goals rfl

end SimplicityBin.SHA256
