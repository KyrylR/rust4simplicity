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

theorem state_at_of_mem_eq {s1 s0 : ArmState} (h : s1.mem = s0.mem) (a : BitVec 64) :
    state_at a s1 = state_at a s0 := by
  simp only [state_at, read_mem_bytes_of_mem_eq h]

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

def rodataWord (o : Nat) : BitVec 32 :=
  rodata.getD (o + 3) 0#8 ++ rodata.getD (o + 2) 0#8 ++ rodata.getD (o + 1) 0#8 ++ rodata.getD o 0#8

def rodataHash (o : Nat) : Hash256 :=
  ⟨rodataWord o, rodataWord (o + 4), rodataWord (o + 8), rodataWord (o + 12),
   rodataWord (o + 16), rodataWord (o + 20), rodataWord (o + 24), rodataWord (o + 28)⟩

theorem rodata_word_at (s : ArmState) (h : RodataLoaded s) (o : Nat) (ho : o + 4 ≤ rodata_size) :
    read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 o) s = rodataWord o := by
  have hb : ∀ c < 4, Memory.read (rodata_base + BitVec.ofNat 64 (o + c)) s.mem =
      rodata.getD (o + c) 0#8 := fun c hc => by simpa only [memory_rules] using h (o + c) (by omega)
  simp only [memory_rules]; rw [read_bytes_4]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hb 3 (by omega), hb 2 (by omega), hb 1 (by omega), show o = o + 0 from rfl, hb 0 (by omega)]; rfl

theorem rodata_state_at (s : ArmState) (h : RodataLoaded s) (o : Nat)
    (ho : o + 32 ≤ rodata_size) : state_at (rodata_base + BitVec.ofNat 64 o) s = rodataHash o := by
  simp only [state_at, rodataHash, BitVec.add_assoc, ← BitVec.ofNat_add,
    rodata_word_at s h o (by omega), rodata_word_at s h (o + 4) (by omega),
    rodata_word_at s h (o + 8) (by omega), rodata_word_at s h (o + 12) (by omega),
    rodata_word_at s h (o + 16) (by omega), rodata_word_at s h (o + 20) (by omega),
    rodata_word_at s h (o + 24) (by omega), rodata_word_at s h (o + 28) (by omega)]

private theorem rodata_iv {addr : BitVec 64} {o : Nat} {H : Hash256} (s : ArmState)
    (h : RodataLoaded s) (ha : addr = rodata_base + BitVec.ofNat 64 o)
    (ho : o + 32 ≤ rodata_size) (hH : rodataHash o = H) : state_at addr s = H :=
  ha ▸ (rodata_state_at s h o ho).trans hH

/-! ## Tail-call exports -/

set_option hygiene false in
local macro "prove_pfx " e:ident n:num : tactic => `(tactic| (
  clear h_run
  generalize h_run : run $n:num s0 = s1
  replace h_run : s1 = run $n:num s0 := h_run.symm
  have h_s0_pc : r .PC s0 = $e := h_pre.pc
  have h_s0_program : s0.program = text_program := h_pre.program
  have h_s0_err : r .ERR s0 = .None := h_pre.err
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

theorem r4s_compress_2x32_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_compress_2x32 272 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0) (h_run : sf = run 3800 s0) :
    HashPost 272 (r (.GPR 3) s0) (SHA256.compress2x32 (state_at (r (.GPR 0) s0) s0)
      (hash_at (r (.GPR 1) s0) s0) (hash_at (r (.GPR 2) s0) s0)) s0 sf := by
  have hpfx : r .PC (run 1 s0) = entry_compress_2x32_into ∧ r .ERR (run 1 s0) = .None ∧
      (run 1 s0).program = text_program ∧ (∀ f, f ∉ [.PC] → r f (run 1 s0) = r f s0) ∧
      (run 1 s0).mem = s0.mem := by prove_pfx entry_r4s_compress_2x32 1
  have hsplit : run 3800 s0 = run 3799 (run 1 s0) := by rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hregs, hmem⟩ := hpfx
  have e0 : r (.GPR 0#5) (run 1 s0) = r (.GPR 0#5) s0 := hregs _ (by decide)
  have e1 : r (.GPR 1#5) (run 1 s0) = r (.GPR 1#5) s0 := hregs _ (by decide)
  have e2 : r (.GPR 2#5) (run 1 s0) = r (.GPR 2#5) s0 := hregs _ (by decide)
  have e3 : r (.GPR 3#5) (run 1 s0) = r (.GPR 3#5) s0 := hregs _ (by decide)
  have hpre : HashPre entry_compress_2x32_into 272
      [r (.GPR 0) (run 1 s0), r (.GPR 1) (run 1 s0), r (.GPR 2) (run 1 s0)]
      (r (.GPR 3) (run 1 s0)) (run 1 s0) :=
    h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem e3 fun a ha => by
      simp only [BitVec.ofNat_eq_ofNat, e0, e1, e2] at ha; exact Or.inl ha
  have h := compress_2x32_into_correct _ _ hpre rfl
  simp only [BitVec.ofNat_eq_ofNat, e0, e1, e2, e3, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

theorem r4s_compress_half_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_compress_half 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3738 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (SHA256.compressHalf (state_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  have hpfx : r .PC (run 1 s0) = entry_compress_half_into ∧ r .ERR (run 1 s0) = .None ∧
      (run 1 s0).program = text_program ∧ (∀ f, f ∉ [.PC] → r f (run 1 s0) = r f s0) ∧
      (run 1 s0).mem = s0.mem := by prove_pfx entry_r4s_compress_half 1
  have hsplit : run 3738 s0 = run 3737 (run 1 s0) := by rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hregs, hmem⟩ := hpfx
  have e0 : r (.GPR 0#5) (run 1 s0) = r (.GPR 0#5) s0 := hregs _ (by decide)
  have e1 : r (.GPR 1#5) (run 1 s0) = r (.GPR 1#5) s0 := hregs _ (by decide)
  have e2 : r (.GPR 2#5) (run 1 s0) = r (.GPR 2#5) s0 := hregs _ (by decide)
  have hpre : HashPre entry_compress_half_into 272
      [r (.GPR 0) (run 1 s0), r (.GPR 1) (run 1 s0)] (r (.GPR 2) (run 1 s0)) (run 1 s0) :=
    h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem e2 fun a ha => by
      simp only [BitVec.ofNat_eq_ofNat, e0, e1] at ha; exact Or.inl ha
  have h := compress_half_into_correct _ _ hpre rfl
  simp only [BitVec.ofNat_eq_ofNat, e0, e1, e2, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

theorem r4s_tmr_sum_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_sum 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (Merkle.tmrSum (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  refine compose_tail6 (iv := iv_tmr_sum) (o := 256) h_pre h_run (by decide) (by decide)
    (by decide +kernel) ⟨by decide, by decide⟩ ?_
  prove_pfx entry_r4s_tmr_sum 6

theorem r4s_tmr_prod_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_prod 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (Merkle.tmrProd (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  refine compose_tail6 (iv := iv_tmr_prod) (o := 384) h_pre h_run (by decide) (by decide)
    (by decide +kernel) ⟨by decide, by decide⟩ ?_
  prove_pfx entry_r4s_tmr_prod 6

theorem r4s_cmr_comp_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_comp 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0)
      (Merkle.cmrComp (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  refine compose_tail6 (iv := iv_cmr_comp) (o := 320) h_pre h_run (by decide) (by decide)
    (by decide +kernel) ⟨by decide, by decide⟩ ?_
  prove_pfx entry_r4s_cmr_comp 6

theorem r4s_cmr_injl_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_injl 272 [r (.GPR 0) s0] (r (.GPR 1) s0) s0)
    (h_run : sf = run 3742 s0) :
    HashPost 272 (r (.GPR 1) s0) (Merkle.cmrInjl (hash_at (r (.GPR 0) s0) s0)) s0 sf := by
  have hpfx : r .PC (run 5 s0) = entry_compress_half_into ∧ r .ERR (run 5 s0) = .None ∧
      (run 5 s0).program = text_program ∧ r (.GPR 0#5) (run 5 s0) = iv_cmr_injl ∧
      r (.GPR 1#5) (run 5 s0) = r (.GPR 0#5) s0 ∧ r (.GPR 2#5) (run 5 s0) = r (.GPR 1#5) s0 ∧
      (∀ f, f ∉ [.GPR 0#5, .GPR 1#5, .GPR 2#5, .PC] → r f (run 5 s0) = r f s0) ∧
      (run 5 s0).mem = s0.mem := by prove_pfx entry_r4s_cmr_injl 5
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

private theorem hash_at_congr {s' s : ArmState} {A : BitVec 64}
    (h : ∀ k < 32, read_mem_bytes 1 (A + BitVec.ofNat 64 k) s' =
      read_mem_bytes 1 (A + BitVec.ofNat 64 k) s) : hash_at A s' = hash_at A s := by
  have h0 := h 0 (by decide); simp only [BitVec.add_zero] at h0
  simp only [hash_at, be32_at, BitVec.add_assoc, BitVec.reduceAdd, h0]; simp (disch := decide) only [h]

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

set_option hygiene false in
local macro "prove_mid " e:ident "[" ex:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  unfold $e at h_s0_pc
  simp only [BitVec.reduceAdd] at h_s0_pc
  simp only [hash_at, be32_at, state_at, BitVec.add_assoc, BitVec.reduceAdd]
  sym_n 21
  refine ⟨?regs, ?state, ?mem⟩
  case regs => sym_regs [mid_clobbers]
  case mem => intro n a hsep; mem_simp [rdn_wr_sep_a hsep, Nat.le_refl]
  all_goals
    mem_simp [rdn_wr_disj hF, rd4_wr8_lo hF, rd4_wr8_hi hF, ldp_lo hF, ldp_hi hF, $ex,*,
      BitVec.reduceAdd, read_bytes_4, BitVec.add_assoc, rev_bytes]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ihr_mid (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_ihr_finalize + 44#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0) (hF : mem_legal' (r (.GPR 31#5) s0) 64)
    (h_run : sf = run 21 s0) :
    r .PC sf = entry_compress_2x32_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 0#5) sf = r (.GPR 31#5) s0 + 32#64 ∧ r (.GPR 1#5) sf = r (.GPR 21#5) s0 ∧
    r (.GPR 2#5) sf = r (.GPR 20#5) s0 ∧ r (.GPR 3#5) sf = r (.GPR 19#5) s0 ∧
    r (.GPR 30#5) sf = entry_r4s_ihr_finalize + 128#64 ∧
    (∀ f, f ∉ mid_clobbers → r f sf = r f s0) ∧
    state_at (r (.GPR 31#5) s0 + 32#64) sf = hash_at (r (.GPR 31#5) s0) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0) 64 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  prove_mid entry_r4s_ihr_finalize [ldp_lo_a hF, ldp_hi_a hF]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem amr_mid1 (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_amr_comp + 56#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0) (hF : mem_legal' (r (.GPR 31#5) s0) 96)
    (h_run : sf = run 21 s0) :
    r .PC sf = entry_compress_2x32_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 0#5) sf = r (.GPR 31#5) s0 + 64#64 ∧ r (.GPR 1#5) sf = r (.GPR 23#5) s0 ∧
    r (.GPR 2#5) sf = r (.GPR 22#5) s0 ∧ r (.GPR 3#5) sf = r (.GPR 31#5) s0 + 32#64 ∧
    r (.GPR 30#5) sf = entry_r4s_amr_comp + 140#64 ∧
    (∀ f, f ∉ mid_clobbers → r f sf = r f s0) ∧
    state_at (r (.GPR 31#5) s0 + 64#64) sf = hash_at (r (.GPR 31#5) s0) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0) 96 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  prove_mid entry_r4s_amr_comp [ldp_lo_a hF, ldp_hi_a hF]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem amr_mid2 (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_amr_comp + 140#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0) (hF : mem_legal' (r (.GPR 31#5) s0) 96)
    (h_run : sf = run 21 s0) :
    r .PC sf = entry_compress_2x32_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 0#5) sf = r (.GPR 31#5) s0 + 64#64 ∧ r (.GPR 1#5) sf = r (.GPR 21#5) s0 ∧
    r (.GPR 2#5) sf = r (.GPR 20#5) s0 ∧ r (.GPR 3#5) sf = r (.GPR 19#5) s0 ∧
    r (.GPR 30#5) sf = entry_r4s_amr_comp + 224#64 ∧
    (∀ f, f ∉ mid_clobbers → r f sf = r f s0) ∧
    state_at (r (.GPR 31#5) s0 + 64#64) sf = hash_at (r (.GPR 31#5) s0 + 32#64) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0) 96 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  prove_mid entry_r4s_amr_comp [BitVec.add_assoc]

private abbrev ihr_pro_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5, .PC]
private abbrev amr_pro_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5, .GPR 31#5, .PC]
private abbrev ihr_epi_clobbers : List StateField :=
  [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5, .PC]
private abbrev amr_epi_clobbers : List StateField :=
  [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5, .GPR 31#5, .PC]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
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

set_option maxHeartbeats 0 in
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

set_option maxHeartbeats 0 in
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

set_option maxHeartbeats 0 in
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
  have hOS : mem_separate' (r (.GPR 3#5) s0) 32 (r (.GPR 31#5) s0 - 368#64) 368 := hw0.get 0 1
  have htr : mem_separate' text_base text_size rodata_base rodata_size := hw0.get 2 3
  have hSt : mem_separate' (r (.GPR 31#5) s0 - 368#64) 368 text_base text_size := hw0.get 1 2
  have hSr : mem_separate' (r (.GPR 31#5) s0 - 368#64) 368 rodata_base rodata_size := hw0.get 1 3
  have hOt : mem_separate' (r (.GPR 3#5) s0) 32 text_base text_size := hw0.get 0 2
  have hOr : mem_separate' (r (.GPR 3#5) s0) 32 rodata_base rodata_size := hw0.get 0 3
  have hSr' := hSr; simp only [text_base, text_size, rodata_base, rodata_size] at hSt hSr hOt hOr
  have hFA : mem_separate' (r (.GPR 31#5) s0 - 96#64) 32 (r (.GPR 31#5) s0 - 96#64 - 272#64) 272 := by sep_omega hOS
  have hOF : mem_separate' (r (.GPR 3#5) s0) 32 (r (.GPR 31#5) s0 - 96#64 - 272#64) 272 := by sep_omega hOS
  obtain ⟨a_pc, a_err, a_prog, a_spa, a_sp, a_x0, a_x2, a_x1, a_x19, a_x20, a_x21, a_x30, a_regs,
      a_s64, a_s80, a_mem⟩ := ihr_pro s0 (run 11 s0) hpc0 hprog0 herr0 hspa0 (by sep_omega hOS) rfl
  generalize run 11 s0 = sA at *
  have fA : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 368#64) 368 →
      read_mem_bytes n a sA = read_mem_bytes n a s0 := fun n a h => a_mem n a (by sep_omega h hOS)
  have hSA : r (.GPR 31#5) sA - 272#64 = r (.GPR 31#5) s0 - 96#64 - 272#64 := by rw [a_sp]
  have hrodA := frame_rodata hrod0 hSr' fA
  have hB := compress_half_into_correct sA (run 3737 sA)
    ⟨⟨a_pc, a_prog, a_spa, a_err⟩, hrodA, by
      simp only [BitVec.ofNat_eq_ofNat, a_x2, a_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first | exact htr | ((try simp only [text_base, text_size, rodata_base, rodata_size]); sep_omega hOS hSt hSr),
      by simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, a_x0, a_x1, a_x2, a_sp, iv_ihr_finalize]
         refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩; all_goals sep_omega hOS hSr hI_s⟩ rfl
  simp only [BitVec.ofNat_eq_ofNat, a_x0, a_x1, a_x2] at hB
  generalize run 3737 sA = sB at *
  have b_sp : r (.GPR 31#5) sB = r (.GPR 31#5) s0 - 96#64 := (hB.regs _ (by decide)).trans a_sp
  have b_x19 : r (.GPR 19#5) sB = r (.GPR 3#5) s0 := (hB.regs _ (by decide)).trans a_x19
  have b_x20 : r (.GPR 20#5) sB = r (.GPR 2#5) s0 := (hB.regs _ (by decide)).trans a_x20
  have b_x21 : r (.GPR 21#5) sB = r (.GPR 1#5) s0 := (hB.regs _ (by decide)).trans a_x21
  obtain ⟨c_pc, c_err, c_prog, c_x0, c_x1, c_x2, c_x3, c_x30, c_regs, c_state, c_mem⟩ :=
    ihr_mid sB (run 21 sB) (hB.pc.trans a_x30) hB.program hB.err hB.sp_aligned (by rw [b_sp]; sep_omega hOS) rfl
  rw [b_sp] at c_x0 c_state c_mem; rw [b_x19] at c_x3; rw [b_x20] at c_x2; rw [b_x21] at c_x1
  generalize run 21 sB = sC at *
  have c_sp : r (.GPR 31#5) sC = r (.GPR 31#5) s0 - 96#64 := (c_regs _ (by decide)).trans b_sp
  have hSC : r (.GPR 31#5) sC - 272#64 = r (.GPR 31#5) s0 - 96#64 - 272#64 := by rw [c_sp]
  have fC : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 368#64) 368 →
      read_mem_bytes n a sC = read_mem_bytes n a s0 := fun n a h => by
    rw [c_mem n a (by sep_omega h hOS), hB.read_eq' hSA hFA (by sep_omega h hOS) (by sep_omega h hOS), fA n a h]
  have hD := compress_2x32_into_correct sC (run 3799 sC)
    ⟨⟨c_pc, c_prog, sp_aligned_of_sp (c_regs _ (by decide)) hB.sp_aligned, c_err⟩, frame_rodata hrod0 hSr' fC, by
      simp only [BitVec.ofNat_eq_ofNat, c_x3, c_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first | exact htr | ((try simp only [text_base, text_size, rodata_base, rodata_size]); sep_omega hOS hSt hSr hOt hOr),
      by simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, c_x0, c_x1, c_x2, c_x3, c_sp]
         refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩; all_goals sep_omega hOS hS_o hS_s hT_o hT_s⟩ rfl
  simp only [BitVec.ofNat_eq_ofNat, c_x0, c_x1, c_x2, c_x3] at hD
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

set_option maxHeartbeats 0 in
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
  have hOS : mem_separate' (r (.GPR 5#5) s0) 32 (r (.GPR 31#5) s0 - 416#64) 416 := hw0.get 0 1
  have htr : mem_separate' text_base text_size rodata_base rodata_size := hw0.get 2 3
  have hSt : mem_separate' (r (.GPR 31#5) s0 - 416#64) 416 text_base text_size := hw0.get 1 2
  have hSr : mem_separate' (r (.GPR 31#5) s0 - 416#64) 416 rodata_base rodata_size := hw0.get 1 3
  have hOt : mem_separate' (r (.GPR 5#5) s0) 32 text_base text_size := hw0.get 0 2
  have hOr : mem_separate' (r (.GPR 5#5) s0) 32 rodata_base rodata_size := hw0.get 0 3
  have hSr' := hSr; simp only [text_base, text_size, rodata_base, rodata_size] at hSt hSr hOt hOr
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
  have hB := compress_half_into_correct sA (run 3737 sA)
    ⟨⟨a_pc, a_prog, a_spa, a_err⟩, hrodA, by
      simp only [BitVec.ofNat_eq_ofNat, a_x2, a_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first | exact htr | ((try simp only [text_base, text_size, rodata_base, rodata_size]); sep_omega hOS hSt hSr),
      by simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, a_x0, a_x1, a_x2, a_sp, iv_amr_comp]
         refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩; all_goals sep_omega hOS hSr hA_s⟩ rfl
  simp only [BitVec.ofNat_eq_ofNat, a_x0, a_x1, a_x2] at hB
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
    amr_mid1 sB (run 21 sB) (hB.pc.trans a_x30) hB.program hB.err hB.sp_aligned (by rw [b_sp]; sep_omega hOS) rfl
  rw [b_sp] at c_x0 c_x3 c_state c_mem; rw [b_x23] at c_x1; rw [b_x22] at c_x2
  generalize run 21 sB = sC at *
  have c_sp : r (.GPR 31#5) sC = r (.GPR 31#5) s0 - 144#64 := (c_regs _ (by decide)).trans b_sp
  have hSC : r (.GPR 31#5) sC - 272#64 = r (.GPR 31#5) s0 - 144#64 - 272#64 := by rw [c_sp]
  have fC : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sC = read_mem_bytes n a s0 := fun n a h => by
    rw [c_mem n a (by sep_omega h hOS), fB n a h]
  have hD := compress_2x32_into_correct sC (run 3799 sC)
    ⟨⟨c_pc, c_prog, sp_aligned_of_sp (c_regs _ (by decide)) hB.sp_aligned, c_err⟩, frame_rodata hrod0 hSr' fC, by
      simp only [BitVec.ofNat_eq_ofNat, c_x3, c_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first | exact htr | ((try simp only [text_base, text_size, rodata_base, rodata_size]); sep_omega hOS hSt hSr),
      by simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, c_x0, c_x1, c_x2, c_x3, c_sp]
         refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩; all_goals sep_omega hOS hB_s hC_s⟩ rfl
  simp only [BitVec.ofNat_eq_ofNat, c_x0, c_x1, c_x2, c_x3] at hD
  generalize run 3799 sC = sD at *
  have fD : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sD = read_mem_bytes n a s0 := fun n a h => by
    rw [hD.read_eq' hSC hFD (by sep_omega h hOS) (by sep_omega h hOS), fC n a h]
  have d_sp : r (.GPR 31#5) sD = r (.GPR 31#5) s0 - 144#64 := (hD.regs _ (by decide)).trans c_sp
  have d_x19 : r (.GPR 19#5) sD = r (.GPR 5#5) s0 := ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x19
  have d_x20 : r (.GPR 20#5) sD = r (.GPR 4#5) s0 := ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x20
  have d_x21 : r (.GPR 21#5) sD = r (.GPR 3#5) s0 := ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x21
  obtain ⟨e_pc, e_err, e_prog, e_x0, e_x1, e_x2, e_x3, e_x30, e_regs, e_state, e_mem⟩ :=
    amr_mid2 sD (run 21 sD) (hD.pc.trans c_x30) hD.program hD.err hD.sp_aligned (by rw [d_sp]; sep_omega hOS) rfl
  rw [d_sp] at e_x0 e_state e_mem; rw [d_x21] at e_x1; rw [d_x20] at e_x2; rw [d_x19] at e_x3
  generalize run 21 sD = sE at *
  have e_sp : r (.GPR 31#5) sE = r (.GPR 31#5) s0 - 144#64 := (e_regs _ (by decide)).trans d_sp
  have hSE : r (.GPR 31#5) sE - 272#64 = r (.GPR 31#5) s0 - 144#64 - 272#64 := by rw [e_sp]
  have fE : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sE = read_mem_bytes n a s0 := fun n a h => by
    rw [e_mem n a (by sep_omega h hOS), fD n a h]
  have hG := compress_2x32_into_correct sE (run 3799 sE)
    ⟨⟨e_pc, e_prog, sp_aligned_of_sp (e_regs _ (by decide)) hD.sp_aligned, e_err⟩, frame_rodata hrod0 hSr' fE, by
      simp only [BitVec.ofNat_eq_ofNat, e_x3, e_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first | exact htr | ((try simp only [text_base, text_size, rodata_base, rodata_size]); sep_omega hOS hSt hSr hOt hOr),
      by simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, e_x0, e_x1, e_x2, e_x3, e_sp]
         refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩; all_goals sep_omega hOS hL_o hL_s hR_o hR_s⟩ rfl
  simp only [BitVec.ofNat_eq_ofNat, e_x0, e_x1, e_x2, e_x3] at hG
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

local macro "close_hash_pre" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  · simp only [$xs,*]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [$xs,*]; simp [mem_separate'.iff_omega]))

theorem r4s_compress_2x32_pre_satisfiable (iv left right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_compress_2x32 272 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0] (r (.GPR 3) s0) s0 ∧
    state_at (r (.GPR 0) s0) s0 = iv ∧ hash_at (r (.GPR 1) s0) s0 = left ∧ hash_at (r (.GPR 2) s0) s0 = right := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, -, -, sp, -, -, s0h, h1, h2, -, -⟩ :=
    hashes_witness entry_r4s_compress_2x32 true fun k => [iv, left, right].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩, by rw [x0]; exact s0h rfl, by rw [x1]; exact h1, by rw [x2]; exact h2⟩
  close_hash_pre [x0, x1, x2, x3, sp]

theorem r4s_compress_half_pre_satisfiable (iv right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_compress_half 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    state_at (r (.GPR 0) s0) s0 = iv ∧ hash_at (r (.GPR 1) s0) s0 = right := by
  obtain ⟨s0, he, hrod, x0, x1, x2, -, -, -, sp, -, -, s0h, h1, -, -, -⟩ :=
    hashes_witness entry_r4s_compress_half true fun k => [iv, right].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩, by rw [x0]; exact s0h rfl, by rw [x1]; exact h1⟩
  close_hash_pre [x0, x1, x2, sp]

private theorem two_hash_pre_sat (entry : BitVec 64) (a b : Hash256) : ∃ s0 : ArmState,
    HashPre entry 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧ hash_at (r (.GPR 1) s0) s0 = b := by
  obtain ⟨s0, he, hrod, x0, x1, x2, -, -, -, sp, -, h0, -, h1, -, -, -⟩ :=
    hashes_witness entry false fun k => [a, b].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩, by rw [x0]; exact h0 rfl, by rw [x1]; exact h1⟩
  close_hash_pre [x0, x1, x2, sp]

theorem r4s_tmr_sum_pre_satisfiable (a b : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_tmr_sum 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧ hash_at (r (.GPR 1) s0) s0 = b :=
  two_hash_pre_sat entry_r4s_tmr_sum a b

theorem r4s_tmr_prod_pre_satisfiable (a b : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_tmr_prod 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧ hash_at (r (.GPR 1) s0) s0 = b :=
  two_hash_pre_sat entry_r4s_tmr_prod a b

theorem r4s_cmr_comp_pre_satisfiable (left right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_cmr_comp 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = left ∧ hash_at (r (.GPR 1) s0) s0 = right :=
  two_hash_pre_sat entry_r4s_cmr_comp left right

theorem r4s_cmr_injl_pre_satisfiable (child : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_cmr_injl 272 [r (.GPR 0) s0] (r (.GPR 1) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = child := by
  obtain ⟨s0, he, hrod, x0, x1, -, -, -, -, sp, -, h0, -, -, -, -, -⟩ :=
    hashes_witness entry_r4s_cmr_injl false fun k => [child].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩, by rw [x0]; exact h0 rfl⟩
  close_hash_pre [x0, x1, sp]

theorem r4s_ihr_finalize_pre_satisfiable (imr src tgt : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_ihr_finalize 368 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0] (r (.GPR 3) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = imr ∧ hash_at (r (.GPR 1) s0) s0 = src ∧ hash_at (r (.GPR 2) s0) s0 = tgt := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, -, -, sp, -, h0, -, h1, h2, -, -⟩ :=
    hashes_witness entry_r4s_ihr_finalize false fun k => [imr, src, tgt].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩, by rw [x0]; exact h0 rfl, by rw [x1]; exact h1, by rw [x2]; exact h2⟩
  close_hash_pre [x0, x1, x2, x3, sp]

theorem r4s_amr_comp_pre_satisfiable (a b c left right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_amr_comp 416 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0, r (.GPR 3) s0, r (.GPR 4) s0] (r (.GPR 5) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧ hash_at (r (.GPR 1) s0) s0 = b ∧ hash_at (r (.GPR 2) s0) s0 = c ∧
    hash_at (r (.GPR 3) s0) s0 = left ∧ hash_at (r (.GPR 4) s0) s0 = right := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, -, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_amr_comp false fun k => [a, b, c, left, right].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩, by rw [x0]; exact h0 rfl, by rw [x1]; exact h1, by rw [x2]; exact h2,
    by rw [x3]; exact h3, by rw [x4]; exact h4⟩
  close_hash_pre [x0, x1, x2, x3, x4, x5, sp]

end SimplicityBin.SHA256
