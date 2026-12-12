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

local macro "forward_hash " s:ident pre:ident hr:ident entry:ident
    target:ident steps:num proof:ident : tactic => `(tactic| (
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

private theorem HashPost.read_eq' {stack : Nat} {out S : BitVec 64} {H : Hash256} {s0 sf : ArmState}
    (h : HashPost stack out H s0 sf) (hS : r (.GPR 31#5) s0 - BitVec.ofNat 64 stack = S)
    (hos : mem_separate' out 32 S stack) {n : Nat} {a : BitVec 64}
    (h1 : mem_separate' a n out 32) (h2 : mem_separate' a n S stack) :
    read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  subst hS; exact h.mem n a (pairwiseSeparate_three h1 h2 hos)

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
private abbrev ihr_saved : List StateField :=
  [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5]
private abbrev amr_saved : List StateField :=
  [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5]
private abbrev ihr_epi_clobbers : List StateField := .GPR 31#5 :: .PC :: ihr_saved
private abbrev amr_epi_clobbers : List StateField := .GPR 31#5 :: .PC :: amr_saved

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
  all_goals mem_simp [rdn_wr_disj hF, read_bytes_write_bytes_self, Nat.le_refl, true_or]

local macro "prove_epi " pc:ident "(" entry:Lean.Parser.Tactic.simpLemma ")"
    "(" saved:Lean.Parser.Tactic.simpLemma ")" "(" clob:Lean.Parser.Tactic.simpLemma ")"
    n:num sz:term:max "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$entry, BitVec.reduceAdd] at $pc:ident
  simp only [memory_rules] at *
  simp only [$saved, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  sym_n $n:num
  all_goals first | exact sp_aligned_add (by assumption) $sz (by decide) | skip
  simp only [$hs,*, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  sym_regs [$clob, $saved]))

private theorem ihr_epi (e s0 sf : ArmState)
    (h_s0_pc : r .PC s0 = entry_r4s_ihr_finalize + 128#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (h80 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 80#64) s0 = r (.GPR 19#5) e ++ r (.GPR 20#5) e)
    (h64 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 64#64) s0 = r (.GPR 21#5) e ++ r (.GPR 30#5) e)
    (h_run : sf = run 4 s0) :
    r .PC sf = r (.GPR 30#5) e ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 96#64 ∧
    (∀ f ∈ ihr_saved, r f sf = r f e) ∧ (∀ f, f ∉ ihr_epi_clobbers → r f sf = r f s0) ∧
    sf.mem = s0.mem := by
  prove_epi h_s0_pc (entry_r4s_ihr_finalize) (ihr_saved) (ihr_epi_clobbers) 4 96#64 [h80, h64]

private theorem amr_epi (e s0 sf : ArmState)
    (h_s0_pc : r .PC s0 = entry_r4s_amr_comp + 224#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (h128 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 128#64) s0 = r (.GPR 19#5) e ++ r (.GPR 20#5) e)
    (h112 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 112#64) s0 = r (.GPR 21#5) e ++ r (.GPR 22#5) e)
    (h96 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 96#64) s0 = r (.GPR 23#5) e ++ r (.GPR 30#5) e)
    (h_run : sf = run 5 s0) :
    r .PC sf = r (.GPR 30#5) e ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 144#64 ∧
    (∀ f ∈ amr_saved, r f sf = r f e) ∧ (∀ f, f ∉ amr_epi_clobbers → r f sf = r f s0) ∧
    sf.mem = s0.mem := by
  prove_epi h_s0_pc (entry_r4s_amr_comp) (amr_saved) (amr_epi_clobbers) 5 144#64 [h128, h112, h96]

/-! ## `r4s_ihr_finalize` and `r4s_amr_comp`: stage composition -/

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
  hash_at_congr fun _ hk => hf 1 _ (by sep_omega hA)

private abbrev stackBase (s0 : ArmState) (loc : Nat) : BitVec 64 :=
  r (.GPR 31#5) s0 - BitVec.ofNat 64 (loc + 272)

private theorem frame_eq (s0 : ArmState) (loc : Nat) :
    r (.GPR 31#5) s0 - BitVec.ofNat 64 loc = stackBase s0 loc + 272#64 := by
  rw [stackBase, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

local syntax "stack_sep" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| stack_sep $hs*) => `(tactic| (
      simp only [mem_separate'.iff_omega, mem_legal'.iff_omega, BitVec.toNat_add,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at $hs* ⊢
      omega))

/-- Invariant threaded across the internal `compress_*_into` calls of `r4s_ihr_finalize`
and `r4s_amr_comp`: `sp = S + 272`, callee-saved registers match `sA`, saved stack slots
`[S + 272 + span .. S + 272 + loc)` match `sA`, and memory outside the stack (plus `out`
once `wroteOut = true`) matches `s0`. -/
private structure StageInv (loc span : Nat) (out : BitVec 64) (wroteOut : Bool)
    (s0 sA s : ArmState) (pc : BitVec 64) : Prop where
  pc_eq : r .PC s = pc
  err : r .ERR s = .None
  program : s.program = text_program
  sp_aligned : CheckSPAlignment s
  sp : r (.GPR 31#5) s = stackBase s0 loc + 272#64
  regs : ∀ f, f ∉ .GPR 30#5 :: hash_clobbers → r f s = r f sA
  saved : ∀ o : Nat, span ≤ o → o + 16 ≤ loc →
    read_mem_bytes 16 (stackBase s0 loc + 272#64 + BitVec.ofNat 64 o) s =
      read_mem_bytes 16 (stackBase s0 loc + 272#64 + BitVec.ofNat 64 o) sA
  frame : ∀ n a, (wroteOut = true → mem_separate' a n out 32) →
    mem_separate' a n (stackBase s0 loc) (loc + 272) →
    read_mem_bytes n a s = read_mem_bytes n a s0

private theorem StageInv.of_pro {loc span : Nat} {out pc : BitVec 64} {s0 sA : ArmState}
    (hpc : r .PC sA = pc) (herr : r .ERR sA = .None) (hprog : sA.program = text_program)
    (hspa : CheckSPAlignment sA) (hsp : r (.GPR 31#5) sA = r (.GPR 31#5) s0 - BitVec.ofNat 64 loc)
    (hmem : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - BitVec.ofNat 64 loc) loc →
      read_mem_bytes n a sA = read_mem_bytes n a s0)
    (hOS : mem_separate' out 32 (stackBase s0 loc) (loc + 272)) :
    StageInv loc span out false s0 sA sA pc :=
  ⟨hpc, herr, hprog, hspa, hsp.trans (frame_eq s0 loc), fun _ _ => rfl, fun _ _ _ => rfl,
   fun n a _ h => hmem n a (by rw [frame_eq]; stack_sep h hOS)⟩

private theorem StageInv.of_call {loc span : Nat} {out dst lr pc : BitVec 64} {wroteOut : Bool}
    {H : Hash256} {s0 sA sC sD : ArmState}
    (hinv : StageInv loc span out false s0 sA sC pc)
    (hOS : mem_separate' out 32 (stackBase s0 loc) (loc + 272))
    (hcall : HashPost 272 dst H sC sD) (hlr : r (.GPR 30#5) sC = lr)
    (hdst_stack : mem_separate' dst 32 (stackBase s0 loc) 272)
    (hdst_saved : ∀ o : Nat, span ≤ o → o + 16 ≤ loc →
      mem_separate' (stackBase s0 loc + 272#64 + BitVec.ofNat 64 o) 16 dst 32)
    (hdst_out : ∀ n a, (wroteOut = true → mem_separate' a n out 32) →
      mem_separate' a n (stackBase s0 loc) (loc + 272) → mem_separate' a n dst 32) :
    StageInv loc span out wroteOut s0 sA sD lr := by
  have hSC : r (.GPR 31#5) sC - 272#64 = stackBase s0 loc := by rw [hinv.sp, BitVec.add_sub_cancel]
  exact ⟨hcall.pc.trans hlr, hcall.err, hcall.program, hcall.sp_aligned,
    (hcall.regs _ (by decide)).trans hinv.sp,
    fun f hf => (hcall.regs f (not_mem_of_subset (by decide) hf)).trans (hinv.regs f hf),
    fun o ho1 ho2 => by
      rw [hcall.read_eq' hSC hdst_stack (hdst_saved o ho1 ho2) (by stack_sep hOS)]
      exact hinv.saved o ho1 ho2,
    fun n a ho ha' => by
      rw [hcall.read_eq' hSC hdst_stack (hdst_out n a ho ha') (by stack_sep ha')]
      exact hinv.frame n a (by simp) ha'⟩

private theorem StageInv.saved_at {loc span : Nat} {out pc : BitVec 64} {wroteOut : Bool}
    {s0 sA s : ArmState} (hinv : StageInv loc span out wroteOut s0 sA s pc)
    {v : BitVec 128} (o : Nat)
    (hA : read_mem_bytes 16 (r (.GPR 31#5) s0 - BitVec.ofNat 64 loc + BitVec.ofNat 64 o) sA = v)
    (ho1 : span ≤ o := by decide) (ho2 : o + 16 ≤ loc := by decide) :
    read_mem_bytes 16 (r (.GPR 31#5) s + BitVec.ofNat 64 o) s = v := by
  rw [hinv.sp, hinv.saved o ho1 ho2, ← frame_eq]
  exact hA

private theorem StageInv.finish {loc span : Nat} {out pc : BitVec 64} {H : Hash256}
    {savedRegs epiClob proClob : List StateField} {s0 sA sG sZ : ArmState}
    (hinv : StageInv loc span out true s0 sA sG pc) (hspa0 : CheckSPAlignment s0)
    (he_pc : r .PC sZ = r (.GPR 30#5) s0) (he_err : r .ERR sZ = .None)
    (he_prog : sZ.program = text_program)
    (he_sp : r (.GPR 31#5) sZ = r (.GPR 31#5) sG + BitVec.ofNat 64 loc)
    (he_saved : ∀ f ∈ savedRegs, r f sZ = r f s0)
    (he_regs : ∀ f, f ∉ epiClob → r f sZ = r f sG) (ha_regs : ∀ f, f ∉ proClob → r f sA = r f s0)
    (he_mem : sZ.mem = sG.mem) (hhash : hash_at out sG = H)
    (hsub_epi : ∀ x ∈ epiClob, x ∈ hash_clobbers ++ .GPR 31#5 :: savedRegs := by decide)
    (hsub_mid : ∀ x ∈ .GPR 30#5 :: hash_clobbers, x ∈ hash_clobbers ++ .GPR 31#5 :: savedRegs := by decide)
    (hsub_pro : ∀ x ∈ proClob, x ∈ hash_clobbers ++ .GPR 31#5 :: savedRegs := by decide) :
    HashPost (loc + 272) out H s0 sZ := by
  have hsp' : r (.GPR 31#5) sZ = r (.GPR 31#5) s0 := by
    rw [he_sp, hinv.sp, ← frame_eq, BitVec.sub_add_cancel]
  refine ⟨he_err, he_pc, he_prog, sp_aligned_of_sp hsp' hspa0,
    (hash_at_of_mem_eq he_mem out).trans hhash,
    regs_preserved_of_saved (saved := .GPR 31#5 :: savedRegs)
      (fun f hf => (List.mem_cons.1 hf).elim (fun h => h ▸ hsp') (he_saved f))
      (fun f hf =>
        (he_regs f (not_mem_of_subset hsub_epi hf)).trans
          ((hinv.regs f (not_mem_of_subset hsub_mid hf)).trans
            (ha_regs f (not_mem_of_subset hsub_pro hf)))),
    fun n a hsep => (read_mem_bytes_of_mem_eq he_mem n a).trans
      (hinv.frame n a (fun _ => hsep.get 0 1) (hsep.get 0 2))⟩

/-- Run the initial `compress_half_into` call (3737 steps), writing the first digest at `S + 272`. -/
private theorem stage_half {entry iv arg out ret : BitVec 64} {loc span o : Nat}
    {ins : List (BitVec 64)} {Hiv : Hash256} {s0 sA : ArmState}
    (h_pre : HashPre entry (loc + 272) ins out s0)
    (hinv : StageInv loc span out false s0 sA sA entry_compress_half_into)
    (hx0 : r (.GPR 0#5) sA = iv) (hx1 : r (.GPR 1#5) sA = arg)
    (hx2 : r (.GPR 2#5) sA = r (.GPR 31#5) s0 - BitVec.ofNat 64 loc) (hlr : r (.GPR 30#5) sA = ret)
    (ha : iv = rodata_base + BitVec.ofNat 64 o) (ho : o + 32 ≤ rodata_size)
    (hH : rodataHash o = Hiv) (harg : mem_separate' arg 32 (stackBase s0 loc) (loc + 272))
    (hspan : 32 ≤ span := by decide) (hloc : span ≤ loc := by decide) :
    StageInv loc span out false s0 sA (run 3737 sA) ret ∧
    hash_at (stackBase s0 loc + 272#64) (run 3737 sA) = SHA256.compressHalf Hiv (hash_at arg s0) := by
  have hOS : mem_separate' out 32 (stackBase s0 loc) (loc + 272) := h_pre.writes.get 0 1
  have hSt : mem_separate' (stackBase s0 loc) (loc + 272) text_base text_size := h_pre.writes.get 1 2
  have hSr : mem_separate' (stackBase s0 loc) (loc + 272) rodata_base rodata_size := h_pre.writes.get 1 3
  have hx2' : r (.GPR 2#5) sA = stackBase s0 loc + 272#64 := hx2.trans (frame_eq s0 loc)
  have hrodA := frame_rodata h_pre.rodata_loaded hSr fun n a h => hinv.frame n a (by simp) h
  have hspA : r (.GPR 31) sA - BitVec.ofNat 64 272 = stackBase s0 loc := by
    rw [show r (.GPR 31) sA = stackBase s0 loc + 272#64 from hinv.sp, BitVec.ofNat_eq_ofNat, BitVec.add_sub_cancel]
  have hcall := compress_half_into_correct sA (run 3737 sA)
    ⟨⟨hinv.pc_eq, hinv.program, hinv.sp_aligned, hinv.err⟩, hrodA, by
      rw [hspA, show r (.GPR 2) sA = stackBase s0 loc + 272#64 from hx2']
      exact pairwiseSeparate_four (by stack_sep hOS) (by stack_sep hSt) (by stack_sep hSr)
        (by stack_sep hSt) (by stack_sep hSr) (h_pre.writes.get 2 3),
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [hspA, show r (.GPR 0) sA = iv from hx0, show r (.GPR 1) sA = arg from hx1,
        show r (.GPR 2) sA = stackBase s0 loc + 272#64 from hx2', ha]
      exact ⟨⟨by stack_sep hSr, by stack_sep hSr⟩, by stack_sep harg, by stack_sep harg⟩⟩ rfl
  simp only [BitVec.ofNat_eq_ofNat, hx0, hx1, hx2'] at hcall
  refine ⟨hinv.of_call hOS hcall hlr (by stack_sep hOS) (fun _ _ _ => by stack_sep hOS)
    (fun _ _ _ ha' => by stack_sep ha'), ?_⟩
  rw [hcall.hash, rodata_iv sA hrodA ha ho hH, frame_hash (fun n a h => hinv.frame n a (by simp) h) harg]

private def stageDst (loc : Nat) (out : BitVec 64) (s0 : ArmState) : Option Nat → BitVec 64
  | some o => stackBase s0 loc + 272#64 + BitVec.ofNat 64 o
  | none => out

private def stageDstFn : Option Nat → ArmState → BitVec 64
  | some o => fun t => r (.GPR 31) t + BitVec.ofNat 64 o
  | none => r (.GPR 19)

/-- Run a 21-step `MerkleStage` reversal followed by `compress_2x32_into` (3799 steps),
writing either to a local stack slot (`some dstOff`) or to the caller's output buffer (`none`). -/
private theorem stage_2x32 {entry pc lr out left right : BitVec 64}
    {loc span ivOff : Nat} {lreg rreg : BitVec 5} {ins : List (BitVec 64)}
    {srcFn : ArmState → BitVec 64} {s0 sA s : ArmState} (dst : Option Nat)
    (h_pre : HashPre entry (loc + 272) ins out s0)
    (hstage : MerkleStage pc lr span lreg rreg srcFn
      (fun t => r (.GPR 31) t + BitVec.ofNat 64 ivOff) (stageDstFn dst))
    (hinv : StageInv loc span out false s0 sA s pc)
    (hl : r (.GPR lreg) sA = left) (hr : r (.GPR rreg) sA = right)
    (hl_s : mem_separate' left 32 (stackBase s0 loc) (loc + 272))
    (hr_s : mem_separate' right 32 (stackBase s0 loc) (loc + 272))
    (hdst : match dst with
      | some o => o + 32 ≤ span ∧ (o + 32 ≤ ivOff ∨ ivOff + 32 ≤ o)
      | none => r (.GPR 19#5) sA = out ∧ mem_separate' left 32 out 32 ∧
          mem_separate' right 32 out 32)
    (hl_cs : .GPR lreg ∉ .GPR 30#5 :: hash_clobbers := by decide)
    (hr_cs : .GPR rreg ∉ .GPR 30#5 :: hash_clobbers := by decide)
    (hiv_span : ivOff + 32 ≤ span := by decide) (hloc : span ≤ loc := by decide) :
    StageInv loc span out dst.isNone s0 sA (run 3799 (run 21 s)) lr ∧
    hash_at (stageDst loc out s0 dst) (run 3799 (run 21 s)) =
      SHA256.compress2x32 (hash_at (srcFn s) s) (hash_at left s0) (hash_at right s0) := by
  have hOS : mem_separate' out 32 (stackBase s0 loc) (loc + 272) := h_pre.writes.get 0 1
  have hSt : mem_separate' (stackBase s0 loc) (loc + 272) text_base text_size := h_pre.writes.get 1 2
  have hSr : mem_separate' (stackBase s0 loc) (loc + 272) rodata_base rodata_size := h_pre.writes.get 1 3
  have hOt : mem_separate' out 32 text_base text_size := h_pre.writes.get 0 2
  have hOr : mem_separate' out 32 rodata_base rodata_size := h_pre.writes.get 0 3
  obtain ⟨c_pc, c_err, c_prog, c_x0, c_x1, c_x2, c_x3, c_x30, c_regs, c_state, c_mem⟩ :=
    hstage s (run 21 s) hinv.pc_eq hinv.program hinv.err hinv.sp_aligned
      (by rw [hinv.sp]; stack_sep hOS) rfl
  simp only [BitVec.ofNat_eq_ofNat] at c_x0 c_x1 c_x2 c_x3 c_state
  rw [hinv.sp] at c_x0 c_state c_mem
  rw [(hinv.regs _ hl_cs).trans hl] at c_x1
  rw [(hinv.regs _ hr_cs).trans hr] at c_x2
  have hdst_eq : stageDstFn dst s = stageDst loc out s0 dst := by
    cases dst with
    | some _ => simp only [stageDstFn, stageDst, BitVec.ofNat_eq_ofNat, hinv.sp]
    | none => exact (hinv.regs (.GPR 19#5) (by decide)).trans hdst.1
  rw [hdst_eq] at c_x3
  generalize run 21 s = sC at *
  have hinvC : StageInv loc span out false s0 sA sC entry_compress_2x32_into :=
    ⟨c_pc, c_err, c_prog, sp_aligned_of_sp (c_regs _ (by decide)) hinv.sp_aligned,
     (c_regs _ (by decide)).trans hinv.sp,
     fun f hf => (c_regs f (not_mem_of_subset (by decide) hf)).trans (hinv.regs f hf),
     fun o ho1 ho2 => by rw [c_mem 16 _ (by stack_sep hOS)]; exact hinv.saved o ho1 ho2,
     fun n a _ h => by rw [c_mem n a (by stack_sep h hOS)]; exact hinv.frame n a (by simp) h⟩
  have hspC : r (.GPR 31) sC - BitVec.ofNat 64 272 = stackBase s0 loc := by
    rw [show r (.GPR 31) sC = stackBase s0 loc + 272#64 from hinvC.sp, BitVec.ofNat_eq_ofNat, BitVec.add_sub_cancel]
  have hcall := compress_2x32_into_correct sC (run 3799 sC)
    ⟨⟨hinvC.pc_eq, hinvC.program, hinvC.sp_aligned, hinvC.err⟩,
     frame_rodata h_pre.rodata_loaded hSr (fun n a h => hinvC.frame n a (by simp) h), by
      rw [hspC, show r (.GPR 3) sC = stageDst loc out s0 dst from c_x3]
      refine pairwiseSeparate_four ?_ ?_ ?_ (by stack_sep hSt) (by stack_sep hSr) (h_pre.writes.get 2 3)
      all_goals cases dst with
      | some o =>
        obtain ⟨_, _⟩ := hdst
        simp only [stageDst]
        stack_sep hOS hSt hSr
      | none =>
        simp only [stageDst]
        first | exact hOt | exact hOr | stack_sep hOS,
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [hspC, show r (.GPR 0) sC = stackBase s0 loc + 272#64 + BitVec.ofNat 64 ivOff from c_x0,
        show r (.GPR 1) sC = left from c_x1, show r (.GPR 2) sC = right from c_x2,
        show r (.GPR 3) sC = stageDst loc out s0 dst from c_x3]
      cases dst with
      | some o =>
        obtain ⟨_, _⟩ := hdst
        simp only [stageDst]
        exact ⟨⟨by stack_sep hOS, by stack_sep hOS⟩, ⟨by stack_sep hl_s, by stack_sep hl_s⟩,
          ⟨by stack_sep hr_s, by stack_sep hr_s⟩⟩
      | none =>
        obtain ⟨_, hl_o, hr_o⟩ := hdst
        simp only [stageDst]
        exact ⟨⟨by stack_sep hOS, by stack_sep hOS⟩, ⟨hl_o, by stack_sep hl_s⟩,
          ⟨hr_o, by stack_sep hr_s⟩⟩⟩ rfl
  simp only [BitVec.ofNat_eq_ofNat, c_x0, c_x1, c_x2, c_x3] at hcall
  refine ⟨hinvC.of_call hOS hcall c_x30
    (by
      cases dst with
      | some o =>
        obtain ⟨_, _⟩ := hdst
        simp only [stageDst]
        stack_sep hOS
      | none =>
        simp only [stageDst]
        stack_sep hOS)
    (fun o ho1 ho2 => by
      cases dst with
      | some d =>
        obtain ⟨_, _⟩ := hdst
        simp only [stageDst]
        stack_sep hOS
      | none =>
        simp only [stageDst]
        stack_sep hOS)
    (fun n a ho ha' => by
      cases dst with
      | some d =>
        obtain ⟨_, _⟩ := hdst
        simp only [stageDst]
        stack_sep ha' hOS
      | none => exact ho rfl), ?_⟩
  rw [hcall.hash, c_state, frame_hash (fun n a h => hinvC.frame n a (by simp) h) hl_s,
    frame_hash (fun n a h => hinvC.frame n a (by simp) h) hr_s]

theorem r4s_ihr_finalize_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_ihr_finalize 368 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0) (h_run : sf = run 7572 s0) :
    HashPost 368 (r (.GPR 3) s0)
      (Merkle.ihrFinalize (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
        (hash_at (r (.GPR 2) s0) s0)) s0 sf := by
  rw [show run 7572 s0 = run 4 (run 3799 (run 21 (run 3737 (run 11 s0)))) by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus]] at h_run
  subst h_run
  obtain ⟨⟨-, hI_s⟩, ⟨hS_o, hS_s⟩, ⟨hT_o, hT_s⟩⟩ := by
    simpa only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] using h_pre.reads
  have hOS : mem_separate' (r (.GPR 3#5) s0) 32 (stackBase s0 96) 368 := h_pre.writes.get 0 1
  -- Prologue (11 steps): allocate 96-byte local frame and save x19..x21, x30.
  obtain ⟨a_pc, a_err, a_prog, a_spa, a_sp, a_x0, a_x2, a_x1, a_x19, a_x20, a_x21, a_x30, a_regs,
      a_s64, a_s80, a_mem⟩ :=
    ihr_pro s0 (run 11 s0) h_pre.pc h_pre.program h_pre.err h_pre.sp_aligned (by sep_omega hOS) rfl
  generalize run 11 s0 = sA at *
  have hA : StageInv 96 64 (r (.GPR 3#5) s0) false s0 sA sA entry_compress_half_into :=
    StageInv.of_pro a_pc a_err a_prog a_spa a_sp a_mem hOS
  -- Compression 1 (3737 steps): H1 = compressHalf identityIv imr -> F[0..32).
  obtain ⟨hB, hH1⟩ := stage_half h_pre hA a_x0 a_x1 a_x2 a_x30
    (o := 416) (Hiv := Merkle.identityIv) (by decide) (by decide) (by decide +kernel) hI_s
  -- Compression 2 (21 + 3799 steps): H2 = compress2x32 H1 src tgt -> out.
  obtain ⟨hD, hH2⟩ := stage_2x32 none h_pre stages.1 hB a_x21 a_x20 hS_s hT_s ⟨a_x19, hS_o, hT_o⟩
  -- Epilogue (4 steps): restore x19..x21, x30 and return.
  obtain ⟨e_pc, e_err, e_prog, e_sp, e_saved, e_regs, e_mem⟩ :=
    ihr_epi s0 _ (run 4 _) hD.pc_eq hD.program hD.err hD.sp_aligned
      (hD.saved_at 80 a_s80) (hD.saved_at 64 a_s64) rfl
  refine hD.finish h_pre.sp_aligned e_pc e_err e_prog e_sp e_saved e_regs a_regs e_mem ?_
  simp only [stageDst, BitVec.ofNat_eq_ofNat, hB.sp] at hH2 ⊢
  rw [hH2, hH1]
  rfl

theorem r4s_amr_comp_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_amr_comp 416 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0, r (.GPR 3) s0,
      r (.GPR 4) s0] (r (.GPR 5) s0) s0) (h_run : sf = run 11396 s0) :
    HashPost 416 (r (.GPR 5) s0)
      (Merkle.amrComp (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
        (hash_at (r (.GPR 2) s0) s0) (hash_at (r (.GPR 3) s0) s0) (hash_at (r (.GPR 4) s0) s0))
      s0 sf := by
  rw [show run 11396 s0 = run 5 (run 3799 (run 21 (run 3799 (run 21 (run 3737 (run 14 s0)))))) by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus, ← run_plus, ← run_plus]] at h_run
  subst h_run
  obtain ⟨⟨-, hA_s⟩, ⟨-, hB_s⟩, ⟨-, hC_s⟩, ⟨hL_o, hL_s⟩, ⟨hR_o, hR_s⟩⟩ := by
    simpa only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] using h_pre.reads
  have hOS : mem_separate' (r (.GPR 5#5) s0) 32 (stackBase s0 144) 416 := h_pre.writes.get 0 1
  -- Prologue (14 steps): allocate 144-byte local frame and save x19..x23, x30.
  obtain ⟨a_pc, a_err, a_prog, a_spa, a_sp, a_x0, a_x2, a_x1, a_x19, a_x20, a_x21, a_x22, a_x23,
      a_x30, a_regs, a_s96, a_s112, a_s128, a_mem⟩ :=
    amr_pro s0 (run 14 s0) h_pre.pc h_pre.program h_pre.err h_pre.sp_aligned (by sep_omega hOS) rfl
  generalize run 14 s0 = sA at *
  have hA : StageInv 144 96 (r (.GPR 5#5) s0) false s0 sA sA entry_compress_half_into :=
    StageInv.of_pro a_pc a_err a_prog a_spa a_sp a_mem hOS
  -- Compression 1 (3737 steps): H1 = compressHalf amrCompIv A -> F[0..32).
  obtain ⟨hB, hH1⟩ := stage_half h_pre hA a_x0 a_x1 a_x2 a_x30
    (o := 288) (Hiv := Merkle.amrCompIv) (by decide) (by decide) (by decide +kernel) hA_s
  -- Compression 2 (21 + 3799 steps): H2 = compress2x32 H1 B C -> F[32..64).
  obtain ⟨hD, hH2⟩ := stage_2x32 (some 32) h_pre stages.2.1 hB a_x23 a_x22 hB_s hC_s
    ⟨by decide, by decide⟩
  -- Compression 3 (21 + 3799 steps): H3 = compress2x32 H2 L R -> out.
  obtain ⟨hG, hH3⟩ := stage_2x32 none h_pre stages.2.2 hD a_x21 a_x20 hL_s hR_s ⟨a_x19, hL_o, hR_o⟩
  -- Epilogue (5 steps): restore x19..x23, x30 and return.
  obtain ⟨z_pc, z_err, z_prog, z_sp, z_saved, z_regs, z_mem⟩ :=
    amr_epi s0 _ (run 5 _) hG.pc_eq hG.program hG.err hG.sp_aligned
      (hG.saved_at 128 a_s128) (hG.saved_at 112 a_s112) (hG.saved_at 96 a_s96) rfl
  refine hG.finish h_pre.sp_aligned z_pc z_err z_prog z_sp z_saved z_regs a_regs z_mem ?_
  simp only [stageDst, BitVec.ofNat_eq_ofNat, hB.sp, hD.sp] at hH2 hH3 ⊢
  rw [hH3, hH2, hH1]
  rfl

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
    HashPre entry_r4s_amr_comp 416
      [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0, r (.GPR 3) s0, r (.GPR 4) s0] (r (.GPR 5) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧ hash_at (r (.GPR 1) s0) s0 = b ∧ hash_at (r (.GPR 2) s0) s0 = c ∧
    hash_at (r (.GPR 3) s0) s0 = left ∧ hash_at (r (.GPR 4) s0) s0 = right := by
  hash_witness entry_r4s_amr_comp false [a, b, c, left, right]

end SimplicityBin.SHA256
