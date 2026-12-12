import SimplicityBin.CompressInto
import SimplicityCore.Spec.MerkleRoot

/-! # The Merkle-root exports of `bin-abi`

`r4s_compress_2x32` and `r4s_compress_half` tail-call `compress_2x32_into`/`compress_half_into`.
`r4s_tmr_sum`, `r4s_tmr_prod`, `r4s_cmr_comp` and `r4s_cmr_injl` shift pointer arguments, load
their `.rodata` `IV`, and tail-call the same. `r4s_ihr_finalize` and `r4s_amr_comp` hold
intermediate hashes on the stack and `bl` them two and three times. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

attribute [-state_simp_rules] read_mem_bytes_of_write_mem_bytes_same
  Memory.read_bytes_write_bytes_same
attribute [-memory_rules] read_mem_bytes_of_write_mem_bytes_same
attribute [local state_simp_rules] read_mem_bytes_write_mem_bytes_self read_bytes_write_bytes_self

/-! ## Prefix transport and `.rodata` IVs -/

theorem hash_at_of_mem_eq {s1 s0 : ArmState} (h : s1.mem = s0.mem) (a : BitVec 64) :
    hash_at a s1 = hash_at a s0 := by
  simp only [hash_at, be32_at, read_mem_bytes_of_mem_eq h]

def InRodata (a : BitVec 64) : Prop :=
  rodata_base.toNat ≤ a.toNat ∧ a.toNat + 32 ≤ rodata_base.toNat + rodata_size

private theorem HashPre.of_prefix {e e' : BitVec 64} {stack : Nat} {ins ins' : List (BitVec 64)}
    {out out' : BitVec 64} {s0 s1 : ArmState} (h : HashPre e stack ins out s0)
    (hpc : r .PC s1 = e') (herr : r .ERR s1 = .None) (hprog : s1.program = text_program)
    (hsp : r (.GPR 31#5) s1 = r (.GPR 31#5) s0) (hmem : s1.mem = s0.mem) (hout : out' = out)
    (hins : ∀ a ∈ ins', a ∈ ins ∨ InRodata a) : HashPre e' stack ins' out' s1 := by
  obtain ⟨⟨-, -, hspa, -⟩, hrod, hw, hrd⟩ := h
  have hsp' : r (.GPR 31) s1 = r (.GPR 31) s0 := hsp
  refine ⟨⟨hpc, hprog, sp_aligned_of_sp hsp hspa, herr⟩,
    fun i hi => (read_mem_bytes_of_mem_eq hmem 1 _).trans (hrod i hi),
    by rw [hsp', hout]; exact hw, fun a ha => ?_⟩
  rw [hsp', hout]
  rcases hins a ha with ha | ⟨ha1, ha2⟩
  · exact hrd a ha
  · have h03 : mem_separate' out 32 rodata_base rodata_size := hw.get 0 3
    have h13 : mem_separate' (r (.GPR 31) s0 - BitVec.ofNat 64 stack) stack rodata_base
        rodata_size := hw.get 1 3
    generalize r (.GPR 31) s0 - BitVec.ofNat 64 stack = S at h13 ⊢
    simp only [rodata_base, rodata_size] at h03 h13 ha1 ha2
    exact ⟨by sep_omega h03 ha1 ha2, by sep_omega h13 ha1 ha2⟩

private theorem HashPost.of_prefix {stack : Nat} {out : BitVec 64} {H : Hash256} {s0 s1 sf : ArmState}
    (h : HashPost stack out H s1 sf) (hregs : ∀ f, f ∉ hash_clobbers → r f s1 = r f s0)
    (hmem : s1.mem = s0.mem) : HashPost stack out H s0 sf := by
  have h31 : r (.GPR 31) s1 = r (.GPR 31) s0 := hregs _ (by decide)
  refine ⟨h.err, h.pc.trans (hregs _ (by decide)), h.program, h.sp_aligned, h.hash,
    fun f hf => (h.regs f hf).trans (hregs f hf), fun n a hsep => ?_⟩
  rw [← h31] at hsep; rw [h.mem n a hsep, read_mem_bytes_of_mem_eq hmem]

private theorem rodata_iv {addr : BitVec 64} {o : Nat} {H : Hash256} (s : ArmState)
    (h : RodataLoaded s) (ha : addr = rodata_base + BitVec.ofNat 64 o)
    (ho : o + 32 ≤ rodata_size) (hH : rodataHash o = H) : state_at addr s = H :=
  ha ▸ (rodata_state_at s h o ho).trans hH

/-! ## Tail-call exports -/

local macro "prove_pfx " s:ident pre:ident hr:ident e:ident n:num : tactic => `(tactic| (
  clear $hr:ident
  generalize h_run : run $n:num $s = s1
  replace h_run : s1 = run $n:num $s := h_run.symm
  have h_s0_pc : r .PC $s = $e := ($pre).pc
  have h_s0_program : ($s).program = text_program := ($pre).program
  have h_s0_err : r .ERR $s = .None := ($pre).err
  unfold $e at h_s0_pc
  sym_n $n:num
  sym_regs))

private theorem compose_tail6 {entry iv : BitVec 64} {o : Nat} {H : Hash256} {s0 sf : ArmState}
    (h_pre : HashPre entry 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) (ha : iv = rodata_base + BitVec.ofNat 64 o)
    (ho : o + 32 ≤ rodata_size) (hH : rodataHash o = H) (hrod : InRodata iv)
    (hpfx : let s1 := run 6 s0
      r .PC s1 = entry_compress_2x32_into ∧ r .ERR s1 = .None ∧ s1.program = text_program ∧
      r (.GPR 0#5) s1 = iv ∧ r (.GPR 1#5) s1 = r (.GPR 0#5) s0 ∧
      r (.GPR 2#5) s1 = r (.GPR 1#5) s0 ∧ r (.GPR 3#5) s1 = r (.GPR 2#5) s0 ∧
      (∀ f, f ∉ [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .PC] → r f s1 = r f s0) ∧
      s1.mem = s0.mem) :
    HashPost 272 (r (.GPR 2) s0)
      (SHA256.compress2x32 H (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  have hsplit : run 3805 s0 = run 3799 (run 6 s0) := by rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hx0, hx1, hx2, hx3, hregs, hmem⟩ := hpfx
  have hpre : HashPre entry_compress_2x32_into 272
      [r (.GPR 0) (run 6 s0), r (.GPR 1) (run 6 s0), r (.GPR 2) (run 6 s0)]
      (r (.GPR 3) (run 6 s0)) (run 6 s0) := by
    refine h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem hx3 fun a ha' => ?_
    simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false, hx0, hx1, hx2] at ha' ⊢
    rcases ha' with rfl | rfl | rfl
    · exact Or.inr hrod
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
  have h := compress_2x32_into_correct _ _ hpre rfl
  simp only [BitVec.ofNat_eq_ofNat, hx0, hx1, hx2, hx3, rodata_iv _ h_pre.rodata_loaded ha ho hH,
    state_at_of_mem_eq hmem, hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

local macro "forward_hash " s:ident pre:ident hr:ident entry:ident target:ident steps:num proof:ident : tactic => `(tactic| (
  have hpfx : r .PC (run 1 $s) = $target ∧ r .ERR (run 1 $s) = .None ∧
      (run 1 $s).program = text_program ∧ (∀ f, f ∉ [.PC] → r f (run 1 $s) = r f $s) ∧
      (run 1 $s).mem = ($s).mem := by prove_pfx $s $pre $hr $entry 1
  obtain ⟨hpc, herr, hprog, hregs, hmem⟩ := hpfx
  have arg (i : BitVec 5) : r (.GPR i) (run 1 $s) = r (.GPR i) $s := hregs _ (by simp)
  have h := $proof (run 1 $s) (run $steps (run 1 $s))
    (($pre).of_prefix hpc herr hprog (arg 31) hmem (arg _) fun a ha => by
      simp only [arg] at ha; exact Or.inl ha) rfl
  simp only [arg, state_at_of_mem_eq hmem, hash_at_of_mem_eq hmem, ← run_plus] at h
  rw [$hr:ident]
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem))

theorem r4s_compress_2x32_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_compress_2x32 272 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0) (h_run : sf = run 3800 s0) :
    HashPost 272 (r (.GPR 3) s0) (SHA256.compress2x32 (state_at (r (.GPR 0) s0) s0)
      (hash_at (r (.GPR 1) s0) s0) (hash_at (r (.GPR 2) s0) s0)) s0 sf := by
  forward_hash s0 h_pre h_run entry_r4s_compress_2x32 entry_compress_2x32_into 3799 compress_2x32_into_correct

theorem r4s_compress_half_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_compress_half 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3738 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (SHA256.compressHalf (state_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  forward_hash s0 h_pre h_run entry_r4s_compress_half entry_compress_half_into 3737 compress_half_into_correct

theorem r4s_tmr_sum_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_sum 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (Merkle.tmrSum (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  refine compose_tail6 (iv := iv_tmr_sum) (o := 256) h_pre h_run (by decide) (by decide)
    (by decide +kernel) ⟨by decide, by decide⟩ ?_
  prove_pfx s0 h_pre h_run entry_r4s_tmr_sum 6

theorem r4s_tmr_prod_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_prod 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (Merkle.tmrProd (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  refine compose_tail6 (iv := iv_tmr_prod) (o := 384) h_pre h_run (by decide) (by decide)
    (by decide +kernel) ⟨by decide, by decide⟩ ?_
  prove_pfx s0 h_pre h_run entry_r4s_tmr_prod 6

theorem r4s_cmr_comp_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_comp 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (Merkle.cmrComp (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  refine compose_tail6 (iv := iv_cmr_comp) (o := 320) h_pre h_run (by decide) (by decide)
    (by decide +kernel) ⟨by decide, by decide⟩ ?_
  prove_pfx s0 h_pre h_run entry_r4s_cmr_comp 6

theorem r4s_cmr_injl_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_injl 272 [r (.GPR 0) s0] (r (.GPR 1) s0) s0)
    (h_run : sf = run 3742 s0) :
    HashPost 272 (r (.GPR 1) s0) (Merkle.cmrInjl (hash_at (r (.GPR 0) s0) s0)) s0 sf := by
  have hpfx : r .PC (run 5 s0) = entry_compress_half_into ∧ r .ERR (run 5 s0) = .None ∧
      (run 5 s0).program = text_program ∧ r (.GPR 0#5) (run 5 s0) = iv_cmr_injl ∧
      r (.GPR 1#5) (run 5 s0) = r (.GPR 0#5) s0 ∧ r (.GPR 2#5) (run 5 s0) = r (.GPR 1#5) s0 ∧
      (∀ f, f ∉ [.GPR 0#5, .GPR 1#5, .GPR 2#5, .PC] → r f (run 5 s0) = r f s0) ∧
      (run 5 s0).mem = s0.mem := by prove_pfx s0 h_pre h_run entry_r4s_cmr_injl 5
  have hsplit : run 3742 s0 = run 3737 (run 5 s0) := by rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hx0, hx1, hx2, hregs, hmem⟩ := hpfx
  have hpre : HashPre entry_compress_half_into 272
      [r (.GPR 0) (run 5 s0), r (.GPR 1) (run 5 s0)] (r (.GPR 2) (run 5 s0)) (run 5 s0) := by
    refine h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem hx2 fun a ha => ?_
    simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false, hx0, hx1] at ha ⊢
    rcases ha with rfl | rfl
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inl rfl
  have h := compress_half_into_correct _ _ hpre rfl
  have hiv := rodata_iv (addr := iv_cmr_injl) (o := 352) (H := Merkle.cmrInjlIv) s0
    h_pre.rodata_loaded (by decide) (by decide) (by decide +kernel)
  simp only [BitVec.ofNat_eq_ofNat, hx0, hx1, hx2, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem, hiv] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

/-! ## `r4s_ihr_finalize` and `r4s_amr_comp`: segments -/

private theorem rev_bytes (b0 b1 b2 b3 : BitVec 8) (h₀ h₁ h₂ h₃ h₄) :
    rev_vector 32 32 8 (b3 ++ b2 ++ b1 ++ b0) h₀ h₁ h₂ h₃ h₄ = b0 ++ b1 ++ b2 ++ b3 := by
  unfold rev_vector
  simp (disch := decide) only [↓reduceDIte, rev_elems_step, rev_elems_base]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals first
    | omega
    | simp (config := {decide := true}) (disch := decide) only [Nat.reduceAdd, Nat.reduceSub,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false,
        ite_true, ite_false, Nat.zero_add, BitVec.getLsbD_of_ge]
  all_goals simp
  all_goals repeat (first | rfl | (rw [BitVec.getElem_append]; simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceDIte]))

private theorem HashPost.read_eq' {stack : Nat} {out S : BitVec 64} {H : Hash256} {s0 sf : ArmState}
    (h : HashPost stack out H s0 sf) (hS : r (.GPR 31#5) s0 - BitVec.ofNat 64 stack = S)
    (hos : mem_separate' out 32 S stack) {n : Nat} {a : BitVec 64}
    (h1 : mem_separate' a n out 32) (h2 : mem_separate' a n S stack) :
    read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  subst hS; exact h.mem n a (pairwiseSeparate_three h1 h2 hos)

private theorem sep_byte {A R : BitVec 64} {m k : Nat} (h : mem_separate' A 32 R m) (hk : k < 32) :
    mem_separate' (A + BitVec.ofNat 64 k) 1 R m := by sep_omega h

private abbrev mid_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 30#5, .PC]

local macro "prove_mid " pc:ident frame:ident e:ident "[" ex:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  unfold $e at $pc:ident
  simp only [BitVec.reduceAdd] at $pc:ident
  simp only [hash_at, be32_at, state_at, BitVec.add_assoc, BitVec.reduceAdd]
  sym_n 21
  refine ⟨?regs, ?state, ?mem⟩
  case regs => sym_regs [mid_clobbers]
  case mem => intro n a hsep; mem_simp [rdn_wr_sep_a hsep, Nat.le_refl]
  all_goals
    mem_simp [rdn_wr_disj $frame, rd4_wr8_lo $frame, rd4_wr8_hi $frame, ldp_lo $frame, ldp_hi $frame, $ex,*,
      BitVec.reduceAdd, read_bytes_4, BitVec.add_assoc, rev_bytes]))

-- All three transitions reverse a digest into the next compression state.
private def MerkleStage (pc lr : BitVec 64) (span : Nat) (left right : BitVec 5)
    (src iv out : ArmState → BitVec 64) : Prop :=
  ∀ (s0 sf : ArmState), r .PC s0 = pc → s0.program = text_program → r .ERR s0 = .None →
    CheckSPAlignment s0 → mem_legal' (r (.GPR 31#5) s0) span → sf = run 21 s0 →
    r .PC sf = entry_compress_2x32_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 0#5) sf = iv s0 ∧ r (.GPR 1#5) sf = r (.GPR left) s0 ∧
    r (.GPR 2#5) sf = r (.GPR right) s0 ∧ r (.GPR 3#5) sf = out s0 ∧ r (.GPR 30#5) sf = lr ∧
    (∀ f, f ∉ mid_clobbers → r f sf = r f s0) ∧ state_at (iv s0) sf = hash_at (src s0) s0 ∧
    ∀ n a, mem_separate' a n (r (.GPR 31#5) s0) span → read_mem_bytes n a sf = read_mem_bytes n a s0

section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem stages :
    MerkleStage (entry_r4s_ihr_finalize + 44#64) (entry_r4s_ihr_finalize + 128#64) 64 21 20
      (r (.GPR 31)) (fun s => r (.GPR 31) s + 32#64) (r (.GPR 19)) ∧
    MerkleStage (entry_r4s_amr_comp + 56#64) (entry_r4s_amr_comp + 140#64) 96 23 22
      (r (.GPR 31)) (fun s => r (.GPR 31) s + 64#64) (fun s => r (.GPR 31) s + 32#64) ∧
    MerkleStage (entry_r4s_amr_comp + 140#64) (entry_r4s_amr_comp + 224#64) 96 21 20
      (fun s => r (.GPR 31) s + 32#64) (fun s => r (.GPR 31) s + 64#64) (r (.GPR 19)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro s0 sf h_s0_pc h_s0_program h_s0_err h_s0_sp_aligned hF h_run
    simp only [BitVec.ofNat_eq_ofNat]
  · prove_mid h_s0_pc hF entry_r4s_ihr_finalize [ldp_lo_a hF, ldp_hi_a hF]
  · prove_mid h_s0_pc hF entry_r4s_amr_comp [ldp_lo_a hF, ldp_hi_a hF]
  · prove_mid h_s0_pc hF entry_r4s_amr_comp [BitVec.add_assoc]

private abbrev ihr_pro_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5, .PC]
private abbrev amr_pro_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5, .GPR 31#5, .PC]
private abbrev ihr_epi_clobbers : List StateField :=
  [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5, .PC]
private abbrev amr_epi_clobbers : List StateField :=
  [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5, .GPR 31#5, .PC]

private theorem ihr_pro (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_ihr_finalize)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0 - 96#64) 96) (h_run : sf = run 11 s0) :
    r .PC sf = entry_compress_half_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    CheckSPAlignment sf ∧ r (.GPR 31#5) sf = r (.GPR 31#5) s0 - 96#64 ∧
    r (.GPR 0#5) sf = iv_ihr_finalize ∧ r (.GPR 2#5) sf = r (.GPR 31#5) s0 - 96#64 ∧
    r (.GPR 1#5) sf = r (.GPR 0#5) s0 ∧ r (.GPR 19#5) sf = r (.GPR 3#5) s0 ∧
    r (.GPR 20#5) sf = r (.GPR 2#5) s0 ∧ r (.GPR 21#5) sf = r (.GPR 1#5) s0 ∧
    r (.GPR 30#5) sf = entry_r4s_ihr_finalize + 44#64 ∧
    (∀ f, f ∉ ihr_pro_clobbers → r f sf = r f s0) ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 96#64 + 64#64) sf = r (.GPR 21#5) s0 ++ r (.GPR 30#5) s0 ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 96#64 + 80#64) sf = r (.GPR 19#5) s0 ++ r (.GPR 20#5) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 96#64) 96 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_r4s_ihr_finalize] at h_s0_pc
  sym_n 11
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 96#64 (by decide)
  refine ⟨?regs, ?s1, ?mem⟩
  case regs => sym_regs [ihr_pro_clobbers]
  case mem => intro n a hsep; mem_simp [rdn_wr_sep_a hsep, Nat.le_refl]
  case s1 => mem_simp [rdn_wr_disj hF, read_bytes_write_bytes_self, Nat.le_refl, true_or]

private theorem amr_pro (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_amr_comp)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0 - 144#64) 144) (h_run : sf = run 14 s0) :
    r .PC sf = entry_compress_half_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    CheckSPAlignment sf ∧ r (.GPR 31#5) sf = r (.GPR 31#5) s0 - 144#64 ∧
    r (.GPR 0#5) sf = iv_amr_comp ∧ r (.GPR 2#5) sf = r (.GPR 31#5) s0 - 144#64 ∧
    r (.GPR 1#5) sf = r (.GPR 0#5) s0 ∧ r (.GPR 19#5) sf = r (.GPR 5#5) s0 ∧
    r (.GPR 20#5) sf = r (.GPR 4#5) s0 ∧ r (.GPR 21#5) sf = r (.GPR 3#5) s0 ∧
    r (.GPR 22#5) sf = r (.GPR 2#5) s0 ∧ r (.GPR 23#5) sf = r (.GPR 1#5) s0 ∧
    r (.GPR 30#5) sf = entry_r4s_amr_comp + 56#64 ∧
    (∀ f, f ∉ amr_pro_clobbers → r f sf = r f s0) ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + 96#64) sf = r (.GPR 23#5) s0 ++ r (.GPR 30#5) s0 ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + 112#64) sf = r (.GPR 21#5) s0 ++ r (.GPR 22#5) s0 ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + 128#64) sf = r (.GPR 19#5) s0 ++ r (.GPR 20#5) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 144#64) 144 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_r4s_amr_comp] at h_s0_pc
  sym_n 14
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 144#64 (by decide)
  refine ⟨?regs, ?s1, ?s2, ?mem⟩
  case regs => sym_regs [amr_pro_clobbers]
  case mem => intro n a hsep; mem_simp [rdn_wr_sep_a hsep, Nat.le_refl]
  all_goals
    mem_simp [rdn_wr_disj hF, read_bytes_write_bytes_self, Nat.le_refl, true_or]

private theorem ihr_epi (s0 sf : ArmState) (x19v x20v x21v x30v : BitVec 64)
    (h_s0_pc : r .PC s0 = entry_r4s_ihr_finalize + 128#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (h80 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 80#64) s0 = x19v ++ x20v)
    (h64 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 64#64) s0 = x21v ++ x30v)
    (h_run : sf = run 4 s0) :
    r .PC sf = x30v ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 96#64 ∧ r (.GPR 19#5) sf = x19v ∧
    r (.GPR 20#5) sf = x20v ∧ r (.GPR 21#5) sf = x21v ∧ r (.GPR 30#5) sf = x30v ∧
    (∀ f, f ∉ ihr_epi_clobbers → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_ihr_finalize, BitVec.reduceAdd] at h_s0_pc
  simp only [memory_rules] at h80 h64
  sym_n 4
  case h_s3_sp_aligned => exact sp_aligned_add h_s2_sp_aligned 96#64 (by decide)
  simp only [h80, h64, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  sym_regs [ihr_epi_clobbers]

private theorem amr_epi (s0 sf : ArmState) (x19v x20v x21v x22v x23v x30v : BitVec 64)
    (h_s0_pc : r .PC s0 = entry_r4s_amr_comp + 224#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (h128 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 128#64) s0 = x19v ++ x20v)
    (h112 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 112#64) s0 = x21v ++ x22v)
    (h96 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 96#64) s0 = x23v ++ x30v)
    (h_run : sf = run 5 s0) :
    r .PC sf = x30v ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 144#64 ∧ r (.GPR 19#5) sf = x19v ∧
    r (.GPR 20#5) sf = x20v ∧ r (.GPR 21#5) sf = x21v ∧ r (.GPR 22#5) sf = x22v ∧
    r (.GPR 23#5) sf = x23v ∧ r (.GPR 30#5) sf = x30v ∧
    (∀ f, f ∉ amr_epi_clobbers → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_amr_comp, BitVec.reduceAdd] at h_s0_pc
  simp only [memory_rules] at h128 h112 h96
  sym_n 5
  case h_s4_sp_aligned => exact sp_aligned_add h_s3_sp_aligned 144#64 (by decide)
  simp only [h128, h112, h96, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  sym_regs [amr_epi_clobbers]

/-! ## `r4s_ihr_finalize` and `r4s_amr_comp`: composition -/

private theorem frame_rodata {s0 s : ArmState} {N : Nat} (hrod : RodataLoaded s0)
    (hSr : mem_separate' (r (.GPR 31#5) s0 - BitVec.ofNat 64 N) N rodata_base rodata_size)
    (hf : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - BitVec.ofNat 64 N) N →
      read_mem_bytes n a s = read_mem_bytes n a s0) : RodataLoaded s := fun i hi => by
  rw [hf 1 _ (by simp only [rodata_size, rodata_base] at hi hSr ⊢; sep_omega hSr)]
  exact hrod i hi

private theorem frame_hash {s0 s : ArmState} {N : Nat}
    (hf : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - BitVec.ofNat 64 N) N →
      read_mem_bytes n a s = read_mem_bytes n a s0) {A : BitVec 64}
    (hA : mem_separate' A 32 (r (.GPR 31#5) s0 - BitVec.ofNat 64 N) N) :
    hash_at A s = hash_at A s0 :=
  hash_at_congr fun _ hk => hf 1 _ (sep_byte hA hk)

-- Each internal call uses the same 272-byte child frame and the caller's loaded image.
private theorem frame_seps {out sp : BitVec 64} {size : Nat}
    (hw : Memory.Region.pairwiseSeparate
      [(out, 32), (sp, size), (text_base, text_size), (rodata_base, rodata_size)]) :
    mem_separate' out 32 sp size ∧ mem_separate' text_base text_size rodata_base rodata_size ∧
    mem_separate' sp size text_base text_size ∧ mem_separate' sp size rodata_base rodata_size ∧
    mem_separate' out 32 text_base text_size ∧ mem_separate' out 32 rodata_base rodata_size :=
  ⟨hw.get 0 1, hw.get 2 3, hw.get 1 2, hw.get 1 3, hw.get 0 2, hw.get 0 3⟩

local macro "merkle_call " name:ident " := " proof:ident s:ident n:num
    "(" pc:ident pg:ident align:term:max err:ident rod:term:max ")"
    "[" out:Lean.Parser.Tactic.simpLemma "," sp:Lean.Parser.Tactic.simpLemma "," regs:Lean.Parser.Tactic.simpLemma,* "]"
    "using" tr:ident "[" frame:ident* "]" "[" hs:ident* "]" : tactic => `(tactic| (
  have $name := $proof $s (run $n $s)
    ⟨⟨$pc, $pg, $align, $err⟩, $rod, by
      simp only [BitVec.ofNat_eq_ofNat, $out, $sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first | exact $tr |
        ((try simp only [text_base, text_size, rodata_base, rodata_size]); sep_omega $frame*),
      by simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
           forall_eq_or_imp, forall_eq, $out, $sp, $regs,*]
         repeat' apply And.intro
         all_goals sep_omega $hs*⟩ rfl
  simp only [BitVec.ofNat_eq_ofNat, $out, $regs,*] at $name:ident))

theorem r4s_ihr_finalize_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_ihr_finalize 368 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0) (h_run : sf = run 7572 s0) :
    HashPost 368 (r (.GPR 3) s0)
      (Merkle.ihrFinalize (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
        (hash_at (r (.GPR 2) s0) s0)) s0 sf := by
  rw [show run 7572 s0 = run 4 (run 3799 (run 21 (run 3737 (run 11 s0)))) by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus]] at h_run; subst h_run
  obtain ⟨⟨hpc0, hprog0, hspa0, herr0⟩, hrod0, hw0, hrd0⟩ := h_pre
  simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hrd0 hw0
  obtain ⟨⟨-, hI_s⟩, ⟨hS_o, hS_s⟩, ⟨hT_o, hT_s⟩⟩ := hrd0
  obtain ⟨hOS, htr, hSt, hSr, hOt, hOr⟩ := frame_seps hw0
  have hSr' := hSr
  simp only [text_base, text_size, rodata_base, rodata_size] at hSt hSr hOt hOr
  have hFA : mem_separate' (r (.GPR 31#5) s0 - 96#64) 32 (r (.GPR 31#5) s0 - 96#64 - 272#64) 272 := by sep_omega hOS
  have hOF : mem_separate' (r (.GPR 3#5) s0) 32 (r (.GPR 31#5) s0 - 96#64 - 272#64) 272 := by sep_omega hOS
  obtain ⟨a_pc, a_err, a_prog, a_spa, a_sp, a_x0, a_x2, a_x1, a_x19, a_x20, a_x21, a_x30, a_regs,
      a_s64, a_s80, a_mem⟩ := ihr_pro s0 (run 11 s0) hpc0 hprog0 herr0 hspa0 (by sep_omega hOS) rfl
  generalize run 11 s0 = sA at *
  have fA : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 368#64) 368 →
      read_mem_bytes n a sA = read_mem_bytes n a s0 := fun n a h => a_mem n a (by sep_omega h hOS)
  have hSA : r (.GPR 31#5) sA - 272#64 = r (.GPR 31#5) s0 - 96#64 - 272#64 := by rw [a_sp]
  have hrodA := frame_rodata hrod0 hSr' fA
  merkle_call hB := compress_half_into_correct sA 3737
    (a_pc a_prog a_spa a_err hrodA)
    [a_x2, a_sp, a_x0, a_x1, iv_ihr_finalize]
    using htr [hOS hSt hSr hOt hOr] [hOS hSr hI_s]
  generalize run 3737 sA = sB at *
  have b_sp : r (.GPR 31#5) sB = r (.GPR 31#5) s0 - 96#64 := (hB.regs _ (by decide)).trans a_sp
  have b_x19 : r (.GPR 19#5) sB = r (.GPR 3#5) s0 := (hB.regs _ (by decide)).trans a_x19
  have b_x20 : r (.GPR 20#5) sB = r (.GPR 2#5) s0 := (hB.regs _ (by decide)).trans a_x20
  have b_x21 : r (.GPR 21#5) sB = r (.GPR 1#5) s0 := (hB.regs _ (by decide)).trans a_x21
  obtain ⟨c_pc, c_err, c_prog, c_x0, c_x1, c_x2, c_x3, c_x30, c_regs, c_state, c_mem⟩ :=
    stages.1 sB (run 21 sB) (hB.pc.trans a_x30) hB.program hB.err hB.sp_aligned (by rw [b_sp]; sep_omega hOS) rfl
  simp only [BitVec.ofNat_eq_ofNat] at c_x0 c_x1 c_x2 c_x3 c_state
  rw [b_sp] at c_x0 c_state c_mem; rw [b_x19] at c_x3; rw [b_x20] at c_x2; rw [b_x21] at c_x1
  generalize run 21 sB = sC at *
  have c_sp : r (.GPR 31#5) sC = r (.GPR 31#5) s0 - 96#64 := (c_regs _ (by decide)).trans b_sp
  have hSC : r (.GPR 31#5) sC - 272#64 = r (.GPR 31#5) s0 - 96#64 - 272#64 := by rw [c_sp]
  have fC : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 368#64) 368 →
      read_mem_bytes n a sC = read_mem_bytes n a s0 := fun n a h => by
    rw [c_mem n a (by sep_omega h hOS), hB.read_eq' hSA hFA (by sep_omega h hOS) (by sep_omega h hOS), fA n a h]
  merkle_call hD := compress_2x32_into_correct sC 3799
    (c_pc c_prog (sp_aligned_of_sp (c_regs _ (by decide)) hB.sp_aligned) c_err (frame_rodata hrod0 hSr' fC))
    [c_x3, c_sp, c_x0, c_x1, c_x2]
    using htr [hOS hSt hSr hOt hOr] [hOS hS_o hS_s hT_o hT_s]
  generalize run 3799 sC = sD at *
  have d_sp : r (.GPR 31#5) sD = r (.GPR 31#5) s0 - 96#64 := (hD.regs _ (by decide)).trans c_sp
  have hsaved : ∀ o : BitVec 64, 64 ≤ o.toNat → o.toNat + 16 ≤ 96 →
      read_mem_bytes 16 (r (.GPR 31#5) s0 - 96#64 + o) sD =
        read_mem_bytes 16 (r (.GPR 31#5) s0 - 96#64 + o) sA := fun o ho1 ho2 => by
    rw [hD.read_eq' hSC hOF (by sep_omega hOS) (by sep_omega hOS), c_mem 16 _ (by sep_omega hOS),
      hB.read_eq' hSA hFA (by sep_omega hOS) (by sep_omega hOS)]
  obtain ⟨e_pc, e_err, e_prog, e_sp, e_x19, e_x20, e_x21, e_x30, e_regs, e_mem⟩ :=
    ihr_epi sD (run 4 sD) (r (.GPR 19#5) s0) (r (.GPR 20#5) s0) (r (.GPR 21#5) s0)
      (r (.GPR 30#5) s0) (hD.pc.trans c_x30) hD.program hD.err hD.sp_aligned
      (by rw [d_sp, hsaved 80#64 (by decide) (by decide)]; exact a_s80)
      (by rw [d_sp, hsaved 64#64 (by decide) (by decide)]; exact a_s64) rfl
  generalize run 4 sD = sE at *
  have e_sp' : r (.GPR 31#5) sE = r (.GPR 31#5) s0 := by rw [e_sp, d_sp, BitVec.sub_add_cancel]
  refine ⟨e_err, e_pc, e_prog, sp_aligned_of_sp e_sp' hspa0, ?_, ?_, ?_⟩
  · simp only [BitVec.ofNat_eq_ofNat]
    rw [hash_at_of_mem_eq e_mem, hD.hash, c_state, hB.hash,
      rodata_iv (o := 416) (H := Merkle.identityIv) sA hrodA (by decide) (by decide) (by decide +kernel),
      frame_hash fA hI_s, frame_hash fC hS_s, frame_hash fC hT_s]; rfl
  · intro f hf
    by_cases hs : f ∈ [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
    · have hf' : f ∉ hash_clobbers ++ [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5] :=
        fun h => (List.mem_append.1 h).elim hf hs
      rw [e_regs f (not_mem_of_subset (by decide) hf'), hD.regs f (not_mem_of_subset (by decide) hf'),
        c_regs f (not_mem_of_subset (by decide) hf'), hB.regs f (not_mem_of_subset (by decide) hf'),
        a_regs f (not_mem_of_subset (by decide) hf')]
  · intro n a hsep
    have ha0 : mem_separate' a n (r (.GPR 3#5) s0) 32 := hsep.get 0 1
    have ha1 : mem_separate' a n (r (.GPR 31#5) s0 - 368#64) 368 := hsep.get 0 2
    rw [read_mem_bytes_of_mem_eq e_mem, hD.read_eq' hSC hOF ha0 (by sep_omega ha1 hOS), fC n a ha1]

theorem r4s_amr_comp_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_amr_comp 416 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0, r (.GPR 3) s0,
      r (.GPR 4) s0] (r (.GPR 5) s0) s0) (h_run : sf = run 11396 s0) :
    HashPost 416 (r (.GPR 5) s0)
      (Merkle.amrComp (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
        (hash_at (r (.GPR 2) s0) s0) (hash_at (r (.GPR 3) s0) s0) (hash_at (r (.GPR 4) s0) s0))
      s0 sf := by
  rw [show run 11396 s0 = run 5 (run 3799 (run 21 (run 3799 (run 21 (run 3737 (run 14 s0)))))) by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus, ← run_plus, ← run_plus]] at h_run; subst h_run
  obtain ⟨⟨hpc0, hprog0, hspa0, herr0⟩, hrod0, hw0, hrd0⟩ := h_pre
  simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hrd0 hw0
  obtain ⟨⟨-, hA_s⟩, ⟨-, hB_s⟩, ⟨-, hC_s⟩, ⟨hL_o, hL_s⟩, ⟨hR_o, hR_s⟩⟩ := hrd0
  obtain ⟨hOS, htr, hSt, hSr, hOt, hOr⟩ := frame_seps hw0
  have hSr' := hSr
  simp only [text_base, text_size, rodata_base, rodata_size] at hSt hSr hOt hOr
  have hFA : mem_separate' (r (.GPR 31#5) s0 - 144#64) 32 (r (.GPR 31#5) s0 - 144#64 - 272#64) 272 := by sep_omega hOS
  have hFD : mem_separate' (r (.GPR 31#5) s0 - 144#64 + 32#64) 32 (r (.GPR 31#5) s0 - 144#64 - 272#64) 272 := by sep_omega hOS
  have hOF : mem_separate' (r (.GPR 5#5) s0) 32 (r (.GPR 31#5) s0 - 144#64 - 272#64) 272 := by sep_omega hOS
  obtain ⟨a_pc, a_err, a_prog, a_spa, a_sp, a_x0, a_x2, a_x1, a_x19, a_x20, a_x21, a_x22, a_x23,
      a_x30, a_regs, a_s96, a_s112, a_s128, a_mem⟩ :=
    amr_pro s0 (run 14 s0) hpc0 hprog0 herr0 hspa0 (by sep_omega hOS) rfl
  generalize run 14 s0 = sA at *
  have fA : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sA = read_mem_bytes n a s0 := fun n a h => a_mem n a (by sep_omega h hOS)
  have hSA : r (.GPR 31#5) sA - 272#64 = r (.GPR 31#5) s0 - 144#64 - 272#64 := by rw [a_sp]
  have hrodA := frame_rodata hrod0 hSr' fA
  merkle_call hB := compress_half_into_correct sA 3737
    (a_pc a_prog a_spa a_err hrodA)
    [a_x2, a_sp, a_x0, a_x1, iv_amr_comp]
    using htr [hOS hSt hSr hOt hOr] [hOS hSr hA_s]
  generalize run 3737 sA = sB at *
  have fB : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sB = read_mem_bytes n a s0 := fun n a h => by
    rw [hB.read_eq' hSA hFA (by sep_omega h hOS) (by sep_omega h hOS), fA n a h]
  have b_sp : r (.GPR 31#5) sB = r (.GPR 31#5) s0 - 144#64 := (hB.regs _ (by decide)).trans a_sp
  have b_x19 : r (.GPR 19#5) sB = r (.GPR 5#5) s0 := (hB.regs _ (by decide)).trans a_x19
  have b_x20 : r (.GPR 20#5) sB = r (.GPR 4#5) s0 := (hB.regs _ (by decide)).trans a_x20
  have b_x21 : r (.GPR 21#5) sB = r (.GPR 3#5) s0 := (hB.regs _ (by decide)).trans a_x21
  have b_x22 : r (.GPR 22#5) sB = r (.GPR 2#5) s0 := (hB.regs _ (by decide)).trans a_x22
  have b_x23 : r (.GPR 23#5) sB = r (.GPR 1#5) s0 := (hB.regs _ (by decide)).trans a_x23
  obtain ⟨c_pc, c_err, c_prog, c_x0, c_x1, c_x2, c_x3, c_x30, c_regs, c_state, c_mem⟩ :=
    stages.2.1 sB (run 21 sB) (hB.pc.trans a_x30) hB.program hB.err hB.sp_aligned (by rw [b_sp]; sep_omega hOS) rfl
  simp only [BitVec.ofNat_eq_ofNat] at c_x0 c_x1 c_x2 c_x3 c_state
  rw [b_sp] at c_x0 c_x3 c_state c_mem; rw [b_x23] at c_x1; rw [b_x22] at c_x2
  generalize run 21 sB = sC at *
  have c_sp : r (.GPR 31#5) sC = r (.GPR 31#5) s0 - 144#64 := (c_regs _ (by decide)).trans b_sp
  have hSC : r (.GPR 31#5) sC - 272#64 = r (.GPR 31#5) s0 - 144#64 - 272#64 := by rw [c_sp]
  have fC : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sC = read_mem_bytes n a s0 := fun n a h => by
    rw [c_mem n a (by sep_omega h hOS), fB n a h]
  merkle_call hD := compress_2x32_into_correct sC 3799
    (c_pc c_prog (sp_aligned_of_sp (c_regs _ (by decide)) hB.sp_aligned) c_err (frame_rodata hrod0 hSr' fC))
    [c_x3, c_sp, c_x0, c_x1, c_x2]
    using htr [hOS hSt hSr hOt hOr] [hOS hB_s hC_s]
  generalize run 3799 sC = sD at *
  have fD : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sD = read_mem_bytes n a s0 := fun n a h => by
    rw [hD.read_eq' hSC hFD (by sep_omega h hOS) (by sep_omega h hOS), fC n a h]
  have d_sp : r (.GPR 31#5) sD = r (.GPR 31#5) s0 - 144#64 := (hD.regs _ (by decide)).trans c_sp
  have d_x19 : r (.GPR 19#5) sD = r (.GPR 5#5) s0 := ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x19
  have d_x20 : r (.GPR 20#5) sD = r (.GPR 4#5) s0 := ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x20
  have d_x21 : r (.GPR 21#5) sD = r (.GPR 3#5) s0 := ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x21
  obtain ⟨e_pc, e_err, e_prog, e_x0, e_x1, e_x2, e_x3, e_x30, e_regs, e_state, e_mem⟩ :=
    stages.2.2 sD (run 21 sD) (hD.pc.trans c_x30) hD.program hD.err hD.sp_aligned (by rw [d_sp]; sep_omega hOS) rfl
  simp only [BitVec.ofNat_eq_ofNat] at e_x0 e_x1 e_x2 e_x3 e_state
  rw [d_sp] at e_x0 e_state e_mem; rw [d_x21] at e_x1; rw [d_x20] at e_x2; rw [d_x19] at e_x3
  generalize run 21 sD = sE at *
  have e_sp : r (.GPR 31#5) sE = r (.GPR 31#5) s0 - 144#64 := (e_regs _ (by decide)).trans d_sp
  have hSE : r (.GPR 31#5) sE - 272#64 = r (.GPR 31#5) s0 - 144#64 - 272#64 := by rw [e_sp]
  have fE : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sE = read_mem_bytes n a s0 := fun n a h => by
    rw [e_mem n a (by sep_omega h hOS), fD n a h]
  merkle_call hG := compress_2x32_into_correct sE 3799
    (e_pc e_prog (sp_aligned_of_sp (e_regs _ (by decide)) hD.sp_aligned) e_err (frame_rodata hrod0 hSr' fE))
    [e_x3, e_sp, e_x0, e_x1, e_x2]
    using htr [hOS hSt hSr hOt hOr] [hOS hL_o hL_s hR_o hR_s]
  generalize run 3799 sE = sG at *
  have g_sp : r (.GPR 31#5) sG = r (.GPR 31#5) s0 - 144#64 := (hG.regs _ (by decide)).trans e_sp
  have hsaved : ∀ o : BitVec 64, 96 ≤ o.toNat → o.toNat + 16 ≤ 144 →
      read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + o) sG =
        read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + o) sA := fun o ho1 ho2 => by
    rw [hG.read_eq' hSE hOF (by sep_omega hOS) (by sep_omega hOS), e_mem 16 _ (by sep_omega hOS),
      hD.read_eq' hSC hFD (by sep_omega hOS) (by sep_omega hOS), c_mem 16 _ (by sep_omega hOS),
      hB.read_eq' hSA hFA (by sep_omega hOS) (by sep_omega hOS)]
  obtain ⟨z_pc, z_err, z_prog, z_sp, z_x19, z_x20, z_x21, z_x22, z_x23, z_x30, z_regs, z_mem⟩ :=
    amr_epi sG (run 5 sG) (r (.GPR 19#5) s0) (r (.GPR 20#5) s0) (r (.GPR 21#5) s0)
      (r (.GPR 22#5) s0) (r (.GPR 23#5) s0) (r (.GPR 30#5) s0) (hG.pc.trans e_x30) hG.program
      hG.err hG.sp_aligned
      (by rw [g_sp, hsaved 128#64 (by decide) (by decide)]; exact a_s128)
      (by rw [g_sp, hsaved 112#64 (by decide) (by decide)]; exact a_s112)
      (by rw [g_sp, hsaved 96#64 (by decide) (by decide)]; exact a_s96) rfl
  generalize run 5 sG = sZ at *
  have z_sp' : r (.GPR 31#5) sZ = r (.GPR 31#5) s0 := by rw [z_sp, g_sp, BitVec.sub_add_cancel]
  refine ⟨z_err, z_pc, z_prog, sp_aligned_of_sp z_sp' hspa0, ?_, ?_, ?_⟩
  · simp only [BitVec.ofNat_eq_ofNat]
    rw [hash_at_of_mem_eq z_mem, hG.hash, e_state, hD.hash, c_state, hB.hash,
      rodata_iv (o := 288) (H := Merkle.amrCompIv) sA hrodA (by decide) (by decide) (by decide +kernel),
      frame_hash fA hA_s, frame_hash fC hB_s, frame_hash fC hC_s, frame_hash fE hL_s, frame_hash fE hR_s]; rfl
  · intro f hf
    by_cases hs : f ∈ [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5, .GPR 31#5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · have hf' : f ∉ hash_clobbers ++
          [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5, .GPR 31#5] :=
        fun h => (List.mem_append.1 h).elim hf hs
      rw [z_regs f (not_mem_of_subset (by decide) hf'), hG.regs f (not_mem_of_subset (by decide) hf'),
        e_regs f (not_mem_of_subset (by decide) hf'), hD.regs f (not_mem_of_subset (by decide) hf'),
        c_regs f (not_mem_of_subset (by decide) hf'), hB.regs f (not_mem_of_subset (by decide) hf'),
        a_regs f (not_mem_of_subset (by decide) hf')]
  · intro n a hsep
    have ha0 : mem_separate' a n (r (.GPR 5#5) s0) 32 := hsep.get 0 1
    have ha1 : mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 := hsep.get 0 2
    rw [read_mem_bytes_of_mem_eq z_mem, hG.read_eq' hSE hOF ha0 (by sep_omega ha1 hOS), fE n a ha1]

end

/-! ## `Spec` corollaries -/

theorem r4s_tmr_sum_typeRoot (A B : Ty) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_sum 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) (hA : hash_at (r (.GPR 0) s0) s0 = Merkle.typeRoot A)
    (hB : hash_at (r (.GPR 1) s0) s0 = Merkle.typeRoot B) :
    hash_at (r (.GPR 2) s0) sf = Merkle.typeRoot (.sum A B) := by
  rw [(r4s_tmr_sum_correct s0 sf h_pre h_run).hash, hA, hB]; rfl

theorem r4s_tmr_prod_typeRoot (A B : Ty) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_prod 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) (hA : hash_at (r (.GPR 0) s0) s0 = Merkle.typeRoot A)
    (hB : hash_at (r (.GPR 1) s0) s0 = Merkle.typeRoot B) :
    hash_at (r (.GPR 2) s0) sf = Merkle.typeRoot (.prod A B) := by
  rw [(r4s_tmr_prod_correct s0 sf h_pre h_run).hash, hA, hB]; rfl

theorem r4s_cmr_comp_cmr {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) {A B C : Ty}
    (s : Term J A B) (t : Term J B C) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_comp 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) (hs : hash_at (r (.GPR 0) s0) s0 = Merkle.cmr jr s)
    (ht : hash_at (r (.GPR 1) s0) s0 = Merkle.cmr jr t) :
    hash_at (r (.GPR 2) s0) sf = Merkle.cmr jr (.comp s t) := by
  rw [(r4s_cmr_comp_correct s0 sf h_pre h_run).hash, hs, ht]; rfl

theorem r4s_cmr_injl_cmr {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) {A B C : Ty}
    (t : Term J A B) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_injl 272 [r (.GPR 0) s0] (r (.GPR 1) s0) s0)
    (h_run : sf = run 3742 s0) (ht : hash_at (r (.GPR 0) s0) s0 = Merkle.cmr jr t) :
    hash_at (r (.GPR 1) s0) sf = Merkle.cmr jr (Term.injl (C := C) t) := by
  rw [(r4s_cmr_injl_correct s0 sf h_pre h_run).hash, ht]; rfl

theorem r4s_ihr_finalize_ihr {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) {A B : Ty}
    (t : Term J A B) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_ihr_finalize 368 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0)
    (h_run : sf = run 7572 s0) (ht : hash_at (r (.GPR 0) s0) s0 = Merkle.imr jr t)
    (hA : hash_at (r (.GPR 1) s0) s0 = Merkle.typeRoot A)
    (hB : hash_at (r (.GPR 2) s0) s0 = Merkle.typeRoot B) :
    hash_at (r (.GPR 3) s0) sf = Merkle.ihr jr t := by
  rw [(r4s_ihr_finalize_correct s0 sf h_pre h_run).hash, ht, hA, hB]; rfl

theorem r4s_amr_comp_amr {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) {A B C : Ty}
    (s : Term J A B) (t : Term J B C) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_amr_comp 416 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0, r (.GPR 3) s0,
      r (.GPR 4) s0] (r (.GPR 5) s0) s0)
    (h_run : sf = run 11396 s0) (hA : hash_at (r (.GPR 0) s0) s0 = Merkle.typeRoot A)
    (hB : hash_at (r (.GPR 1) s0) s0 = Merkle.typeRoot B)
    (hC : hash_at (r (.GPR 2) s0) s0 = Merkle.typeRoot C)
    (hs : hash_at (r (.GPR 3) s0) s0 = Merkle.amr jr s)
    (ht : hash_at (r (.GPR 4) s0) s0 = Merkle.amr jr t) :
    hash_at (r (.GPR 5) s0) sf = Merkle.amr jr (.comp s t) := by
  rw [(r4s_amr_comp_correct s0 sf h_pre h_run).hash, hA, hB, hC, hs, ht]; rfl

/-! ## Non-vacuity -/

-- The same register assignment serves every arity. Only the IV uses little-endian encoding.
local macro "hash_witness " entry:ident le:term:max "[" xs:term,* "]" : tactic => `(tactic| (
  obtain ⟨s, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, iv, h1, h2, h3, h4⟩ :=
    hashes_witness $entry $le fun k => [$xs,*].getD k Hash256.zero
  refine ⟨s, ⟨he, hrod, ?_, ?_⟩, ?_⟩
  all_goals simp only [x0, x1, x2, x3, x4, x5, sp]
  · simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp [mem_separate'.iff_omega]
  · simp only [h0, iv, h1, h2, h3, h4, true_implies, true_and] <;> repeat' first | rfl | apply And.intro))

theorem r4s_compress_2x32_pre_satisfiable (iv left right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_compress_2x32 272 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0] (r (.GPR 3) s0) s0 ∧
    state_at (r (.GPR 0) s0) s0 = iv ∧ hash_at (r (.GPR 1) s0) s0 = left ∧ hash_at (r (.GPR 2) s0) s0 = right := by
  hash_witness entry_r4s_compress_2x32 true [iv, left, right]

theorem r4s_compress_half_pre_satisfiable (iv right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_compress_half 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    state_at (r (.GPR 0) s0) s0 = iv ∧ hash_at (r (.GPR 1) s0) s0 = right := by
  hash_witness entry_r4s_compress_half true [iv, right]

private theorem two_hash_pre_sat (entry : BitVec 64) (a b : Hash256) : ∃ s0 : ArmState,
    HashPre entry 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧ hash_at (r (.GPR 1) s0) s0 = b := by
  hash_witness entry false [a, b]

specialize_theorem r4s_tmr_sum_pre_satisfiable := two_hash_pre_sat entry_r4s_tmr_sum
specialize_theorem r4s_tmr_prod_pre_satisfiable := two_hash_pre_sat entry_r4s_tmr_prod
specialize_theorem r4s_cmr_comp_pre_satisfiable := two_hash_pre_sat entry_r4s_cmr_comp

theorem r4s_cmr_injl_pre_satisfiable (child : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_cmr_injl 272 [r (.GPR 0) s0] (r (.GPR 1) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = child := by
  hash_witness entry_r4s_cmr_injl false [child]

theorem r4s_ihr_finalize_pre_satisfiable (imr src tgt : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_ihr_finalize 368 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0] (r (.GPR 3) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = imr ∧ hash_at (r (.GPR 1) s0) s0 = src ∧ hash_at (r (.GPR 2) s0) s0 = tgt := by
  hash_witness entry_r4s_ihr_finalize false [imr, src, tgt]

theorem r4s_amr_comp_pre_satisfiable (a b c left right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_amr_comp 416 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0, r (.GPR 3) s0, r (.GPR 4) s0] (r (.GPR 5) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧ hash_at (r (.GPR 1) s0) s0 = b ∧ hash_at (r (.GPR 2) s0) s0 = c ∧
    hash_at (r (.GPR 3) s0) s0 = left ∧ hash_at (r (.GPR 4) s0) s0 = right := by
  hash_witness entry_r4s_amr_comp false [a, b, c, left, right]

end SimplicityBin.SHA256
