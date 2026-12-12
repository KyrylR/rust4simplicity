import SimplicityBin.CompressInto
import SimplicityCore.Spec.MerkleRoot

/-! # The Merkle-root exports of `bin-abi`

`r4s_compress_2x32` and `r4s_compress_half` tail-call (`b`) `compress_2x32_into::<Linked>`
and `compress_half_into::<Linked>`. `r4s_tmr_sum`, `r4s_tmr_prod`, `r4s_cmr_comp` and
`r4s_cmr_injl` (`simplicity_core::merkle::*_into::<Linked>`, inlined) shift their pointer
arguments up one register, load the address of their `static IV` in `.rodata` with `adr`, and
tail-call the same. `r4s_ihr_finalize` and `r4s_amr_comp` keep the intermediate hashes in a
stack frame and `bl` the two functions two and three times.

Each theorem composes the per-instruction prefix (symbolically simulated) with
`compress_2x32_into_correct`/`compress_half_into_correct`, which themselves compose the `bl`
into `r4s_sha256_compress` with `compress_machine_code_correct`. The IVs are read from the
extracted `.rodata` bytes and compared with `Spec`'s literals by `decide`. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/- In this file only, read back stores through the kernel-checked `ByteMem` lemmas instead
of the corresponding LNSym lemmas, which rely on an external solver. -/
attribute [-state_simp_rules] read_mem_bytes_of_write_mem_bytes_same
  Memory.read_bytes_write_bytes_same
attribute [-memory_rules] read_mem_bytes_of_write_mem_bytes_same
attribute [local state_simp_rules] read_mem_bytes_write_mem_bytes_self read_bytes_write_bytes_self

/-! ## Moving `HashPre` and `HashPost` across register-only prefixes -/

theorem read_mem_bytes_of_mem_eq {s1 s0 : ArmState} (h : s1.mem = s0.mem) (n : Nat)
    (a : BitVec 64) : read_mem_bytes n a s1 = read_mem_bytes n a s0 := by
  simp only [memory_rules, h]

theorem hash_at_of_mem_eq {s1 s0 : ArmState} (h : s1.mem = s0.mem) (a : BitVec 64) :
    hash_at a s1 = hash_at a s0 := by
  simp only [hash_at, be32_at, read_mem_bytes_of_mem_eq h]

theorem state_at_of_mem_eq {s1 s0 : ArmState} (h : s1.mem = s0.mem) (a : BitVec 64) :
    state_at a s1 = state_at a s0 := by
  simp only [state_at, read_mem_bytes_of_mem_eq h]

/-- An address whose 32 bytes lie inside `.rodata`. -/
def InRodata (a : BitVec 64) : Prop :=
  rodata_base.toNat ≤ a.toNat ∧ a.toNat + 32 ≤ rodata_base.toNat + rodata_size

theorem HashPre.of_prefix {e e' : BitVec 64} {stack : Nat} {ins ins' : List (BitVec 64)}
    {out out' : BitVec 64} {s0 s1 : ArmState} (h : HashPre e stack ins out s0)
    (hpc : r .PC s1 = e') (herr : r .ERR s1 = .None) (hprog : s1.program = text_program)
    (hsp : r (.GPR 31#5) s1 = r (.GPR 31#5) s0) (hmem : s1.mem = s0.mem) (hout : out' = out)
    (hins : ∀ a ∈ ins', a ∈ ins ∨ InRodata a) : HashPre e' stack ins' out' s1 := by
  obtain ⟨⟨-, -, hspa, -⟩, hrod, hw, hrd⟩ := h
  have hsp' : r (.GPR 31) s1 = r (.GPR 31) s0 := hsp
  refine ⟨⟨hpc, hprog, sp_aligned_of_sp hsp hspa, herr⟩, ?_, ?_, ?_⟩
  · intro i hi
    rw [read_mem_bytes_of_mem_eq hmem]
    exact hrod i hi
  · rw [hsp', hout]
    exact hw
  · intro a ha
    rw [hsp', hout]
    rcases hins a ha with ha | ha
    · exact hrd a ha
    · have h03 : mem_separate' out 32 rodata_base rodata_size := hw.get 0 3
      have h13 : mem_separate' (r (.GPR 31) s0 - BitVec.ofNat 64 stack) stack rodata_base
          rodata_size := hw.get 1 3
      obtain ⟨ha1, ha2⟩ := ha
      generalize r (.GPR 31) s0 - BitVec.ofNat 64 stack = S at h13 ⊢
      rw [mem_separate'.iff_omega] at h03 h13
      rw [mem_separate'.iff_omega, mem_separate'.iff_omega]
      simp only [rodata_base, rodata_size, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        at h03 h13 ha1 ha2
      omega

theorem HashPost.of_prefix {stack : Nat} {out : BitVec 64} {H : Hash256} {s0 s1 sf : ArmState}
    (h : HashPost stack out H s1 sf) (hregs : ∀ f, f ∉ hash_clobbers → r f s1 = r f s0)
    (hmem : s1.mem = s0.mem) : HashPost stack out H s0 sf := by
  have h30 : r (.GPR 30) s1 = r (.GPR 30) s0 := hregs _ (by decide)
  have h31 : r (.GPR 31) s1 = r (.GPR 31) s0 := hregs _ (by decide)
  refine ⟨h.err, h.pc.trans h30, h.program, h.sp_aligned, h.hash, ?_, ?_⟩
  · intro f hf
    rw [h.regs f hf, hregs f hf]
  · intro n a hsep
    rw [← h31] at hsep
    rw [h.mem n a hsep, read_mem_bytes_of_mem_eq hmem]

/-! ## `.rodata` IVs -/

/-- The little-endian `u32` at byte offset `o` of the extracted `.rodata`. -/
def rodataWord (o : Nat) : BitVec 32 :=
  rodata.getD (o + 3) 0#8 ++ rodata.getD (o + 2) 0#8 ++ rodata.getD (o + 1) 0#8 ++
    rodata.getD o 0#8

/-- The `[u32; 8]` at byte offset `o` of the extracted `.rodata`. -/
def rodataHash (o : Nat) : Hash256 :=
  ⟨rodataWord o, rodataWord (o + 4), rodataWord (o + 8), rodataWord (o + 12),
   rodataWord (o + 16), rodataWord (o + 20), rodataWord (o + 24), rodataWord (o + 28)⟩

theorem rodata_word_at (s : ArmState) (h : RodataLoaded s) (o : Nat) (ho : o + 4 ≤ rodata_size) :
    read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 o) s = rodataWord o := by
  have hb : ∀ c < 4, Memory.read (rodata_base + BitVec.ofNat 64 (o + c)) s.mem =
      rodata.getD (o + c) 0#8 := by
    intro c hc
    have := h (o + c) (by omega)
    simpa only [memory_rules] using this
  simp only [memory_rules]
  rw [read_bytes_4]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hb 3 (by omega), hb 2 (by omega), hb 1 (by omega), show o = o + 0 from rfl,
    hb 0 (by omega)]
  rfl

theorem rodata_state_at (s : ArmState) (h : RodataLoaded s) (o : Nat)
    (ho : o + 32 ≤ rodata_size) : state_at (rodata_base + BitVec.ofNat 64 o) s = rodataHash o := by
  simp only [state_at, rodataHash, BitVec.add_assoc, ← BitVec.ofNat_add,
    rodata_word_at s h o (by omega), rodata_word_at s h (o + 4) (by omega),
    rodata_word_at s h (o + 8) (by omega), rodata_word_at s h (o + 12) (by omega),
    rodata_word_at s h (o + 16) (by omega), rodata_word_at s h (o + 20) (by omega),
    rodata_word_at s h (o + 24) (by omega), rodata_word_at s h (o + 28) (by omega)]

/-- `tmr_sum_into`'s `static IV` (at `0x20100`) is `Spec`'s `tmrSumIv`. -/
theorem tmr_sum_iv (s : ArmState) (h : RodataLoaded s) : state_at iv_tmr_sum s = Merkle.tmrSumIv := by
  rw [show iv_tmr_sum = rodata_base + BitVec.ofNat 64 256 by decide,
    rodata_state_at s h 256 (by decide)]
  decide +kernel

theorem tmr_sum_iv_in_rodata : InRodata iv_tmr_sum := ⟨by decide, by decide⟩

/-- `tmr_prod_into`'s `static IV` (at `0x20180`) is `Spec`'s `tmrProdIv`. -/
theorem tmr_prod_iv (s : ArmState) (h : RodataLoaded s) : state_at iv_tmr_prod s = Merkle.tmrProdIv := by
  rw [show iv_tmr_prod = rodata_base + BitVec.ofNat 64 384 by decide,
    rodata_state_at s h 384 (by decide)]
  decide +kernel

theorem tmr_prod_iv_in_rodata : InRodata iv_tmr_prod := ⟨by decide, by decide⟩

/-- `cmr_comp_into`'s `static IV` (at `0x20140`) is `Spec`'s `cmrCompIv`. -/
theorem cmr_comp_iv (s : ArmState) (h : RodataLoaded s) : state_at iv_cmr_comp s = Merkle.cmrCompIv := by
  rw [show iv_cmr_comp = rodata_base + BitVec.ofNat 64 320 by decide,
    rodata_state_at s h 320 (by decide)]
  decide +kernel

theorem cmr_comp_iv_in_rodata : InRodata iv_cmr_comp := ⟨by decide, by decide⟩

/-- `cmr_injl_into`'s `static IV` (at `0x20160`) is `Spec`'s `cmrInjlIv`. -/
theorem cmr_injl_iv (s : ArmState) (h : RodataLoaded s) : state_at iv_cmr_injl s = Merkle.cmrInjlIv := by
  rw [show iv_cmr_injl = rodata_base + BitVec.ofNat 64 352 by decide,
    rodata_state_at s h 352 (by decide)]
  decide +kernel

theorem cmr_injl_iv_in_rodata : InRodata iv_cmr_injl := ⟨by decide, by decide⟩

/-- `ihr_finalize_into`'s `static IV` (at `0x201a0`) is `Spec`'s `identityIv`. -/
theorem ihr_finalize_iv (s : ArmState) (h : RodataLoaded s) : state_at iv_ihr_finalize s = Merkle.identityIv := by
  rw [show iv_ihr_finalize = rodata_base + BitVec.ofNat 64 416 by decide,
    rodata_state_at s h 416 (by decide)]
  decide +kernel

theorem ihr_finalize_iv_in_rodata : InRodata iv_ihr_finalize := ⟨by decide, by decide⟩

/-- `amr_comp_into`'s `static IV` (at `0x20120`) is `Spec`'s `amrCompIv`. -/
theorem amr_comp_iv (s : ArmState) (h : RodataLoaded s) : state_at iv_amr_comp s = Merkle.amrCompIv := by
  rw [show iv_amr_comp = rodata_base + BitVec.ofNat 64 288 by decide,
    rodata_state_at s h 288 (by decide)]
  decide +kernel

theorem amr_comp_iv_in_rodata : InRodata iv_amr_comp := ⟨by decide, by decide⟩

/-! ## The register-move prefixes -/

/-- `r4s_compress_2x32`: `b compress_2x32_into`. -/
theorem r4s_compress_2x32_prefix (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_compress_2x32)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_run : sf = run 1 s0) :
    r .PC sf = entry_compress_2x32_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    (∀ f, f ∉ [.PC] → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_compress_2x32] at h_s0_pc
  sym_n 1
  simp only [List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
    true_implies] at *
  sym_aggregate

/-- `r4s_compress_half`: `b compress_half_into`. -/
theorem r4s_compress_half_prefix (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_compress_half)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_run : sf = run 1 s0) :
    r .PC sf = entry_compress_half_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    (∀ f, f ∉ [.PC] → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_compress_half] at h_s0_pc
  sym_n 1
  simp only [List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
    true_implies] at *
  sym_aggregate

/-- `r4s_tmr_sum`: `mov x3, x2; mov x2, x1; mov x1, x0; nop; adr x0, IV; b compress_2x32_into`. -/
theorem r4s_tmr_sum_prefix (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_tmr_sum)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_run : sf = run 6 s0) :
    r .PC sf = entry_compress_2x32_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 0#5) sf = iv_tmr_sum ∧
    r (.GPR 1#5) sf = r (.GPR 0#5) s0 ∧
    r (.GPR 2#5) sf = r (.GPR 1#5) s0 ∧
    r (.GPR 3#5) sf = r (.GPR 2#5) s0 ∧
    (∀ f, f ∉ [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .PC] → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_tmr_sum] at h_s0_pc
  sym_n 6
  simp only [List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
    true_implies] at *
  sym_aggregate

/-- `r4s_tmr_prod`: `mov x3, x2; mov x2, x1; mov x1, x0; nop; adr x0, IV; b compress_2x32_into`. -/
theorem r4s_tmr_prod_prefix (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_tmr_prod)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_run : sf = run 6 s0) :
    r .PC sf = entry_compress_2x32_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 0#5) sf = iv_tmr_prod ∧
    r (.GPR 1#5) sf = r (.GPR 0#5) s0 ∧
    r (.GPR 2#5) sf = r (.GPR 1#5) s0 ∧
    r (.GPR 3#5) sf = r (.GPR 2#5) s0 ∧
    (∀ f, f ∉ [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .PC] → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_tmr_prod] at h_s0_pc
  sym_n 6
  simp only [List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
    true_implies] at *
  sym_aggregate

/-- `r4s_cmr_comp`: `mov x3, x2; mov x2, x1; mov x1, x0; nop; adr x0, IV; b compress_2x32_into`. -/
theorem r4s_cmr_comp_prefix (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_cmr_comp)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_run : sf = run 6 s0) :
    r .PC sf = entry_compress_2x32_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 0#5) sf = iv_cmr_comp ∧
    r (.GPR 1#5) sf = r (.GPR 0#5) s0 ∧
    r (.GPR 2#5) sf = r (.GPR 1#5) s0 ∧
    r (.GPR 3#5) sf = r (.GPR 2#5) s0 ∧
    (∀ f, f ∉ [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .PC] → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_cmr_comp] at h_s0_pc
  sym_n 6
  simp only [List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
    true_implies] at *
  sym_aggregate

/-- `r4s_cmr_injl`: `mov x2, x1; mov x1, x0; nop; adr x0, IV; b compress_half_into`. -/
theorem r4s_cmr_injl_prefix (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_cmr_injl)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_run : sf = run 5 s0) :
    r .PC sf = entry_compress_half_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 0#5) sf = iv_cmr_injl ∧
    r (.GPR 1#5) sf = r (.GPR 0#5) s0 ∧
    r (.GPR 2#5) sf = r (.GPR 1#5) s0 ∧
    (∀ f, f ∉ [.GPR 0#5, .GPR 1#5, .GPR 2#5, .PC] → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_cmr_injl] at h_s0_pc
  sym_n 5
  simp only [List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
    true_implies] at *
  sym_aggregate

/-! ## The exports -/

/-- **`r4s_compress_2x32` computes `Spec`'s `compress2x32`** of the `[u32; 8]` IV at `x0` and the 32-byte hashes at `x1`, `x2`, into `*x3` (3800 instructions, two of them `bl`/`ret` pairs: the `bl r4s_sha256_compress` inside composes with `compress_machine_code_correct`). -/
theorem r4s_compress_2x32_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_compress_2x32 272 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0] (r (.GPR 3) s0) s0)
    (h_run : sf = run 3800 s0) :
    HashPost 272 (r (.GPR 3) s0) (SHA256.compress2x32 (state_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
      (hash_at (r (.GPR 2) s0) s0)) s0 sf := by
  have hsplit : run 3800 s0 = run 3799 (run 1 s0) := by
    rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hregs, hmem⟩ :=
    r4s_compress_2x32_prefix s0 (run 1 s0) h_pre.pc h_pre.program h_pre.err rfl
  have hpre : HashPre entry_compress_2x32_into 272 [r (.GPR 0) (run 1 s0), r (.GPR 1) (run 1 s0), r (.GPR 2) (run 1 s0)] (r (.GPR 3) (run 1 s0)) (run 1 s0) := by
    refine h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem (hregs _ (by decide)) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inl (by rw [show r (.GPR 0) (run 1 s0) = r (.GPR 0) s0 from hregs _ (by decide)]; simp)
    · exact Or.inl (by rw [show r (.GPR 1) (run 1 s0) = r (.GPR 1) s0 from hregs _ (by decide)]; simp)
    · exact Or.inl (by rw [show r (.GPR 2) (run 1 s0) = r (.GPR 2) s0 from hregs _ (by decide)]; simp)
  have h := compress_2x32_into_correct _ _ hpre rfl
  have e0 : r (.GPR 0#5) (run 1 s0) = r (.GPR 0#5) s0 := hregs _ (by decide)
  have e1 : r (.GPR 1#5) (run 1 s0) = r (.GPR 1#5) s0 := hregs _ (by decide)
  have e2 : r (.GPR 2#5) (run 1 s0) = r (.GPR 2#5) s0 := hregs _ (by decide)
  have e3 : r (.GPR 3#5) (run 1 s0) = r (.GPR 3#5) s0 := hregs _ (by decide)
  simp only [BitVec.ofNat_eq_ofNat, e0, e1, e2, e3, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

/-- **`r4s_compress_half` computes `Spec`'s `compressHalf`** of the `[u32; 8]` IV at `x0` and the 32-byte hash at `x1`, into `*x2` (3738 instructions). -/
theorem r4s_compress_half_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_compress_half 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3738 s0) :
    HashPost 272 (r (.GPR 2) s0) (SHA256.compressHalf (state_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  have hsplit : run 3738 s0 = run 3737 (run 1 s0) := by
    rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hregs, hmem⟩ :=
    r4s_compress_half_prefix s0 (run 1 s0) h_pre.pc h_pre.program h_pre.err rfl
  have hpre : HashPre entry_compress_half_into 272 [r (.GPR 0) (run 1 s0), r (.GPR 1) (run 1 s0)] (r (.GPR 2) (run 1 s0)) (run 1 s0) := by
    refine h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem (hregs _ (by decide)) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl (by rw [show r (.GPR 0) (run 1 s0) = r (.GPR 0) s0 from hregs _ (by decide)]; simp)
    · exact Or.inl (by rw [show r (.GPR 1) (run 1 s0) = r (.GPR 1) s0 from hregs _ (by decide)]; simp)
  have h := compress_half_into_correct _ _ hpre rfl
  have e0 : r (.GPR 0#5) (run 1 s0) = r (.GPR 0#5) s0 := hregs _ (by decide)
  have e1 : r (.GPR 1#5) (run 1 s0) = r (.GPR 1#5) s0 := hregs _ (by decide)
  have e2 : r (.GPR 2#5) (run 1 s0) = r (.GPR 2#5) s0 := hregs _ (by decide)
  simp only [BitVec.ofNat_eq_ofNat, e0, e1, e2, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

/-- **`r4s_tmr_sum` computes `Spec`'s `Merkle.tmrSum`** of the hashes at `x0`, `x1`, into `*x2`. -/
theorem r4s_tmr_sum_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_sum 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0) (Merkle.tmrSum (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  have hsplit : run 3805 s0 = run 3799 (run 6 s0) := by
    rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hx0, hx1, hx2, hx3, hregs, hmem⟩ :=
    r4s_tmr_sum_prefix s0 (run 6 s0) h_pre.pc h_pre.program h_pre.err rfl
  have hpre : HashPre entry_compress_2x32_into 272 [r (.GPR 0) (run 6 s0), r (.GPR 1) (run 6 s0), r (.GPR 2) (run 6 s0)] (r (.GPR 3) (run 6 s0)) (run 6 s0) := by
    refine h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem hx3 ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inr (by rw [show r (.GPR 0) (run 6 s0) = iv_tmr_sum from hx0]; exact tmr_sum_iv_in_rodata)
    · exact Or.inl (by rw [show r (.GPR 1) (run 6 s0) = r (.GPR 0) s0 from hx1]; simp)
    · exact Or.inl (by rw [show r (.GPR 2) (run 6 s0) = r (.GPR 1) s0 from hx2]; simp)
  have h := compress_2x32_into_correct _ _ hpre rfl
  simp only [BitVec.ofNat_eq_ofNat, hx1, hx2, hx3, hx0, tmr_sum_iv _ h_pre.rodata_loaded, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

/-- **`r4s_tmr_prod` computes `Spec`'s `Merkle.tmrProd`** of the hashes at `x0`, `x1`, into `*x2`. -/
theorem r4s_tmr_prod_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_prod 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0) (Merkle.tmrProd (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  have hsplit : run 3805 s0 = run 3799 (run 6 s0) := by
    rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hx0, hx1, hx2, hx3, hregs, hmem⟩ :=
    r4s_tmr_prod_prefix s0 (run 6 s0) h_pre.pc h_pre.program h_pre.err rfl
  have hpre : HashPre entry_compress_2x32_into 272 [r (.GPR 0) (run 6 s0), r (.GPR 1) (run 6 s0), r (.GPR 2) (run 6 s0)] (r (.GPR 3) (run 6 s0)) (run 6 s0) := by
    refine h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem hx3 ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inr (by rw [show r (.GPR 0) (run 6 s0) = iv_tmr_prod from hx0]; exact tmr_prod_iv_in_rodata)
    · exact Or.inl (by rw [show r (.GPR 1) (run 6 s0) = r (.GPR 0) s0 from hx1]; simp)
    · exact Or.inl (by rw [show r (.GPR 2) (run 6 s0) = r (.GPR 1) s0 from hx2]; simp)
  have h := compress_2x32_into_correct _ _ hpre rfl
  simp only [BitVec.ofNat_eq_ofNat, hx1, hx2, hx3, hx0, tmr_prod_iv _ h_pre.rodata_loaded, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

/-- **`r4s_cmr_comp` computes `Spec`'s `Merkle.cmrComp`** of the hashes at `x0`, `x1`, into `*x2`. -/
theorem r4s_cmr_comp_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_comp 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) :
    HashPost 272 (r (.GPR 2) s0) (Merkle.cmrComp (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)) s0 sf := by
  have hsplit : run 3805 s0 = run 3799 (run 6 s0) := by
    rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hx0, hx1, hx2, hx3, hregs, hmem⟩ :=
    r4s_cmr_comp_prefix s0 (run 6 s0) h_pre.pc h_pre.program h_pre.err rfl
  have hpre : HashPre entry_compress_2x32_into 272 [r (.GPR 0) (run 6 s0), r (.GPR 1) (run 6 s0), r (.GPR 2) (run 6 s0)] (r (.GPR 3) (run 6 s0)) (run 6 s0) := by
    refine h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem hx3 ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inr (by rw [show r (.GPR 0) (run 6 s0) = iv_cmr_comp from hx0]; exact cmr_comp_iv_in_rodata)
    · exact Or.inl (by rw [show r (.GPR 1) (run 6 s0) = r (.GPR 0) s0 from hx1]; simp)
    · exact Or.inl (by rw [show r (.GPR 2) (run 6 s0) = r (.GPR 1) s0 from hx2]; simp)
  have h := compress_2x32_into_correct _ _ hpre rfl
  simp only [BitVec.ofNat_eq_ofNat, hx1, hx2, hx3, hx0, cmr_comp_iv _ h_pre.rodata_loaded, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

/-- **`r4s_cmr_injl` computes `Spec`'s `Merkle.cmrInjl`** of the hash at `x0`, into `*x1`. -/
theorem r4s_cmr_injl_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_injl 272 [r (.GPR 0) s0] (r (.GPR 1) s0) s0)
    (h_run : sf = run 3742 s0) :
    HashPost 272 (r (.GPR 1) s0) (Merkle.cmrInjl (hash_at (r (.GPR 0) s0) s0)) s0 sf := by
  have hsplit : run 3742 s0 = run 3737 (run 5 s0) := by
    rw [← run_plus]
  rw [h_run, hsplit]
  obtain ⟨hpc, herr, hprog, hx0, hx1, hx2, hregs, hmem⟩ :=
    r4s_cmr_injl_prefix s0 (run 5 s0) h_pre.pc h_pre.program h_pre.err rfl
  have hpre : HashPre entry_compress_half_into 272 [r (.GPR 0) (run 5 s0), r (.GPR 1) (run 5 s0)] (r (.GPR 2) (run 5 s0)) (run 5 s0) := by
    refine h_pre.of_prefix hpc herr hprog (hregs _ (by decide)) hmem hx2 ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (by rw [show r (.GPR 0) (run 5 s0) = iv_cmr_injl from hx0]; exact cmr_injl_iv_in_rodata)
    · exact Or.inl (by rw [show r (.GPR 1) (run 5 s0) = r (.GPR 0) s0 from hx1]; simp)
  have h := compress_half_into_correct _ _ hpre rfl
  simp only [BitVec.ofNat_eq_ofNat, hx1, hx2, hx0, cmr_injl_iv _ h_pre.rodata_loaded, state_at_of_mem_eq hmem,
    hash_at_of_mem_eq hmem] at h
  exact h.of_prefix (fun f hf => hregs f (not_mem_of_subset (by decide) hf)) hmem

/-! ## `r4s_ihr_finalize` and `r4s_amr_comp`: segments between their `bl` -/

/-- `rev wD, wN` of a little-endian `ldr`: the big-endian word of the same four bytes. -/
theorem rev_bytes (b0 b1 b2 b3 : BitVec 8) (h₀ h₁ h₂ h₃ h₄) :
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
        ite_true, ite_false, Nat.zero_add, BitVec.getLsbD_of_ge
        ]
  all_goals simp
  all_goals
    repeat (first | rfl | (rw [BitVec.getElem_append]; simp only [Nat.reduceLT, Nat.reduceSub,
      ↓reduceDIte]))

/-- Closes a separation or legality goal by `omega` over the arithmetic meaning
(`mem_separate'.iff_omega`, `mem_legal'.iff_omega`, `toNat` of `+`, `-` and literals) of the
goal and the named hypotheses only: unlike `bv_omega`, it leaves the (large) rest of the
context alone. -/
syntax "sep_omega" (ppSpace colGt ident)* : tactic
macro_rules
  | `(tactic| sep_omega $hs*) =>
    `(tactic| (simp only [mem_separate'.iff_omega, mem_legal'.iff_omega, BitVec.toNat_add,
      BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at $hs* ⊢; omega))

theorem pairwiseSeparate_four {a b c d : Memory.Region}
    (hab : mem_separate' a.1 a.2 b.1 b.2) (hac : mem_separate' a.1 a.2 c.1 c.2)
    (had : mem_separate' a.1 a.2 d.1 d.2) (hbc : mem_separate' b.1 b.2 c.1 c.2)
    (hbd : mem_separate' b.1 b.2 d.1 d.2) (hcd : mem_separate' c.1 c.2 d.1 d.2) :
    Memory.Region.pairwiseSeparate [a, b, c, d] := by
  simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, hab, hac, had, hbc, hbd, hcd]

/-- `hash_at A` depends only on the 32 bytes at `A`. -/
theorem hash_at_congr {s' s : ArmState} {A : BitVec 64}
    (h : ∀ k : Nat, k < 32 →
      read_mem_bytes 1 (A + BitVec.ofNat 64 k) s' = read_mem_bytes 1 (A + BitVec.ofNat 64 k) s) :
    hash_at A s' = hash_at A s := by
  have h0 := h 0 (by decide)
  simp only [BitVec.add_zero] at h0
  simp only [hash_at, be32_at, BitVec.add_assoc, BitVec.reduceAdd, h0]
  simp (disch := decide) only [h]

/-- `state_at A` depends only on the 32 bytes at `A`. -/
theorem state_at_congr {s' s : ArmState} {A : BitVec 64}
    (h : ∀ k : Nat, k + 4 ≤ 32 →
      read_mem_bytes 4 (A + BitVec.ofNat 64 k) s' = read_mem_bytes 4 (A + BitVec.ofNat 64 k) s) :
    state_at A s' = state_at A s := by
  have h0 := h 0 (by decide)
  simp only [BitVec.add_zero] at h0
  simp only [state_at, h0]
  simp (disch := decide) only [h]

/-- Memory outside `*out` and the stack region is unchanged across a hash call. -/
theorem HashPost.read_eq {stack : Nat} {out : BitVec 64} {H : Hash256} {s0 sf : ArmState}
    (h : HashPost stack out H s0 sf)
    (hos : mem_separate' out 32 (r (.GPR 31#5) s0 - BitVec.ofNat 64 stack) stack) {n : Nat}
    {a : BitVec 64} (h1 : mem_separate' a n out 32)
    (h2 : mem_separate' a n (r (.GPR 31#5) s0 - BitVec.ofNat 64 stack) stack) :
    read_mem_bytes n a sf = read_mem_bytes n a s0 :=
  h.mem n a (pairwiseSeparate_three h1 h2 hos)

theorem HashPost.read_eq' {stack : Nat} {out : BitVec 64} {H : Hash256} {s0 sf : ArmState}
    (h : HashPost stack out H s0 sf) {S : BitVec 64}
    (hS : r (.GPR 31#5) s0 - BitVec.ofNat 64 stack = S) (hos : mem_separate' out 32 S stack)
    {n : Nat} {a : BitVec 64} (h1 : mem_separate' a n out 32) (h2 : mem_separate' a n S stack) :
    read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  subst hS
  exact h.read_eq hos h1 h2

theorem sep_byte {A R : BitVec 64} {m k : Nat} (h : mem_separate' A 32 R m) (hk : k < 32) :
    mem_separate' (A + BitVec.ofNat 64 k) 1 R m := by
  have := h.omega_def
  apply mem_separate'.of_omega
  bv_omega

/-- Registers `ihr_mid` writes. -/
abbrev mid_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5,
   .GPR 30#5, .PC]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `r4s_ihr_finalize` between its two `bl`: the half-hash at `sp` becomes the IV words at
`sp + 32` (`bytes_to_state`), and the arguments of `compress_2x32_into` are set. -/
theorem ihr_mid (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_ihr_finalize + 44#64)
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
  simp only [entry_r4s_ihr_finalize, BitVec.reduceAdd] at h_s0_pc
  simp only [hash_at, be32_at, state_at, BitVec.add_assoc, BitVec.reduceAdd]
  sym_n 21
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17 h_step_18 h_step_19
    h_step_20 h_step_21
  simp only [memory_rules] at *
  refine ⟨?regs, ?state, ?mem⟩
  case regs =>
    simp only [mid_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  case mem =>
    intro n a hsep
    simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [
    rdn_wr_disj hF, rd4_wr8_lo hF, rd4_wr8_hi hF,
    ldp_lo hF, ldp_lo_a hF, ldp_hi hF, ldp_hi_a hF,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLeDiff,
    read_bytes_4, BitVec.add_assoc, rev_bytes]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `r4s_amr_comp` between its first two `bl`: the half-hash at `sp` becomes the IV words at
`sp + 64`, and the arguments of the first `compress_2x32_into` are set. -/
theorem amr_mid1 (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_amr_comp + 56#64)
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
  simp only [entry_r4s_amr_comp, BitVec.reduceAdd] at h_s0_pc
  simp only [hash_at, be32_at, state_at, BitVec.add_assoc, BitVec.reduceAdd]
  sym_n 21
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17 h_step_18 h_step_19
    h_step_20 h_step_21
  simp only [memory_rules] at *
  refine ⟨?regs, ?state, ?mem⟩
  case regs =>
    simp only [mid_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  case mem =>
    intro n a hsep
    simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [
    rdn_wr_disj hF, rd4_wr8_lo hF, rd4_wr8_hi hF,
    ldp_lo hF, ldp_lo_a hF, ldp_hi hF, ldp_hi_a hF,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLeDiff,
    read_bytes_4, BitVec.add_assoc, rev_bytes]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `r4s_amr_comp` between its last two `bl`: the hash at `sp + 32` becomes the IV words at
`sp + 64`, and the arguments of the second `compress_2x32_into` are set. -/
theorem amr_mid2 (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_amr_comp + 140#64)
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
  simp only [entry_r4s_amr_comp, BitVec.reduceAdd] at h_s0_pc
  simp only [hash_at, be32_at, state_at, BitVec.add_assoc, BitVec.reduceAdd]
  sym_n 21
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17 h_step_18 h_step_19
    h_step_20 h_step_21
  simp only [memory_rules] at *
  refine ⟨?regs, ?state, ?mem⟩
  case regs =>
    simp only [mid_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  case mem =>
    intro n a hsep
    simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [
    rdn_wr_disj hF, rd4_wr8_lo hF, rd4_wr8_hi hF,
    ldp_lo hF, ldp_hi hF,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLeDiff,
    read_bytes_4, BitVec.add_assoc, rev_bytes]

/-- Registers the 11 instructions of `r4s_ihr_finalize` up to its first `bl` write. -/
abbrev ihr_pro_clobbers : List StateField := [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5, .PC]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ihr_pro (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_ihr_finalize)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0 - 96#64) 96) (h_run : sf = run 11 s0) :
    r .PC sf = entry_compress_half_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧ CheckSPAlignment sf ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 - 96#64 ∧
    r (.GPR 0#5) sf = iv_ihr_finalize ∧ r (.GPR 2#5) sf = r (.GPR 31#5) s0 - 96#64 ∧
    r (.GPR 1#5) sf = r (.GPR 0#5) s0 ∧
    r (.GPR 19#5) sf = r (.GPR 3#5) s0 ∧
    r (.GPR 20#5) sf = r (.GPR 2#5) s0 ∧
    r (.GPR 21#5) sf = r (.GPR 1#5) s0 ∧
    r (.GPR 30#5) sf = entry_r4s_ihr_finalize + 44#64 ∧
    (∀ f, f ∉ ihr_pro_clobbers → r f sf = r f s0) ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 96#64 + 64#64) sf =
      r (.GPR 21#5) s0 ++ r (.GPR 30#5) s0 ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 96#64 + 80#64) sf =
      r (.GPR 19#5) s0 ++ r (.GPR 20#5) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 96#64) 96 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_r4s_ihr_finalize] at h_s0_pc
  sym_n 11
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 96#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11
  simp only [memory_rules] at *
  refine ⟨?regs, ?_⟩
  case regs =>
    simp only [ihr_pro_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  refine ⟨?_, fun n a hsep => ?_⟩
  · simp (config := {maxSteps := 10000000, decide := true}) only [rdn_wr_disj hF,
      read_bytes_write_bytes_self, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceAdd, Nat.reduceLeDiff, Nat.le_refl, true_or
      ]
  · simp (config := {maxSteps := 10000000, decide := true}) only [
      rdn_wr_sep_a hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]

/-- Registers the 14 instructions of `r4s_amr_comp` up to its first `bl` write. -/
abbrev amr_pro_clobbers : List StateField := [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5, .GPR 31#5, .PC]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem amr_pro (s0 sf : ArmState) (h_s0_pc : r .PC s0 = entry_r4s_amr_comp)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (hF : mem_legal' (r (.GPR 31#5) s0 - 144#64) 144) (h_run : sf = run 14 s0) :
    r .PC sf = entry_compress_half_into ∧ r .ERR sf = .None ∧ sf.program = text_program ∧ CheckSPAlignment sf ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 - 144#64 ∧
    r (.GPR 0#5) sf = iv_amr_comp ∧ r (.GPR 2#5) sf = r (.GPR 31#5) s0 - 144#64 ∧
    r (.GPR 1#5) sf = r (.GPR 0#5) s0 ∧
    r (.GPR 19#5) sf = r (.GPR 5#5) s0 ∧
    r (.GPR 20#5) sf = r (.GPR 4#5) s0 ∧
    r (.GPR 21#5) sf = r (.GPR 3#5) s0 ∧
    r (.GPR 22#5) sf = r (.GPR 2#5) s0 ∧
    r (.GPR 23#5) sf = r (.GPR 1#5) s0 ∧
    r (.GPR 30#5) sf = entry_r4s_amr_comp + 56#64 ∧
    (∀ f, f ∉ amr_pro_clobbers → r f sf = r f s0) ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + 96#64) sf =
      r (.GPR 23#5) s0 ++ r (.GPR 30#5) s0 ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + 112#64) sf =
      r (.GPR 21#5) s0 ++ r (.GPR 22#5) s0 ∧
    read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + 128#64) sf =
      r (.GPR 19#5) s0 ++ r (.GPR 20#5) s0 ∧
    (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 144#64) 144 →
      read_mem_bytes n a sf = read_mem_bytes n a s0) := by
  simp only [entry_r4s_amr_comp] at h_s0_pc
  sym_n 14
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 144#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9 h_step_10
    h_step_11 h_step_12 h_step_13 h_step_14
  simp only [memory_rules] at *
  refine ⟨?regs, ?_⟩
  case regs =>
    simp only [amr_pro_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  repeat' apply And.intro
  all_goals first
    | (intro n a hsep
       simp (config := {maxSteps := 10000000, decide := true}) only [
        rdn_wr_sep_a hsep, Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff])
    | skip
  all_goals simp (config := {maxSteps := 10000000, decide := true}) only [rdn_wr_disj hF,
      read_bytes_write_bytes_self, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceAdd, Nat.reduceLeDiff, Nat.le_refl, true_or
      ]

abbrev ihr_epi_clobbers : List StateField := [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5, .PC]

set_option maxHeartbeats 0 in
theorem ihr_epi (s0 sf : ArmState) (x19v x20v x21v x30v : BitVec 64) (h_s0_pc : r .PC s0 = entry_r4s_ihr_finalize + 128#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (h80 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 80#64) s0 = x19v ++ x20v)
    (h64 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 64#64) s0 = x21v ++ x30v)
    (h_run : sf = run 4 s0) :
    r .PC sf = x30v ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 96#64 ∧ r (.GPR 19#5) sf = x19v ∧ r (.GPR 20#5) sf = x20v ∧ r (.GPR 21#5) sf = x21v ∧ r (.GPR 30#5) sf = x30v ∧
    (∀ f, f ∉ ihr_epi_clobbers → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_ihr_finalize, BitVec.reduceAdd] at h_s0_pc
  simp only [memory_rules] at h80 h64
  sym_n 4
  case h_s3_sp_aligned => exact sp_aligned_add h_s2_sp_aligned 96#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4
  simp only [memory_rules] at *
  simp only [h80, h64, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  simp only [ihr_epi_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
    not_false_eq_true, true_implies] at *
  sym_aggregate

abbrev amr_epi_clobbers : List StateField := [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5, .GPR 31#5, .PC]

set_option maxHeartbeats 0 in
theorem amr_epi (s0 sf : ArmState) (x19v x20v x21v x22v x23v x30v : BitVec 64) (h_s0_pc : r .PC s0 = entry_r4s_amr_comp + 224#64)
    (h_s0_program : s0.program = text_program) (h_s0_err : r .ERR s0 = .None)
    (h_s0_sp_aligned : CheckSPAlignment s0)
    (h128 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 128#64) s0 = x19v ++ x20v)
    (h112 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 112#64) s0 = x21v ++ x22v)
    (h96 : read_mem_bytes 16 (r (.GPR 31#5) s0 + 96#64) s0 = x23v ++ x30v)
    (h_run : sf = run 5 s0) :
    r .PC sf = x30v ∧ r .ERR sf = .None ∧ sf.program = text_program ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) s0 + 144#64 ∧ r (.GPR 19#5) sf = x19v ∧ r (.GPR 20#5) sf = x20v ∧ r (.GPR 21#5) sf = x21v ∧ r (.GPR 22#5) sf = x22v ∧ r (.GPR 23#5) sf = x23v ∧ r (.GPR 30#5) sf = x30v ∧
    (∀ f, f ∉ amr_epi_clobbers → r f sf = r f s0) ∧ sf.mem = s0.mem := by
  simp only [entry_r4s_amr_comp, BitVec.reduceAdd] at h_s0_pc
  simp only [memory_rules] at h128 h112 h96
  sym_n 5
  case h_s4_sp_aligned => exact sp_aligned_add h_s3_sp_aligned 144#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5
  simp only [memory_rules] at *
  simp only [h128, h112, h96, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  simp only [amr_epi_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
    not_false_eq_true, true_implies] at *
  sym_aggregate

/-! ## `r4s_ihr_finalize` and `r4s_amr_comp`: composition -/

set_option maxHeartbeats 0 in
/-- **`r4s_ihr_finalize` computes `Spec`'s `Merkle.ihrFinalize`** of the hashes at `x0`
(`imr`), `x1`, `x2` (source and target type roots), into `*x3`: 7572 instructions, of which
two `bl` (into `compress_half_into` and `compress_2x32_into`, each with its own `bl` into
`r4s_sha256_compress`). Uses at most 368 bytes below `sp`. -/
theorem r4s_ihr_finalize_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_ihr_finalize 368 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0)
    (h_run : sf = run 7572 s0) :
    HashPost 368 (r (.GPR 3) s0)
      (Merkle.ihrFinalize (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
        (hash_at (r (.GPR 2) s0) s0)) s0 sf := by
  have hsplit : run 7572 s0 = run 4 (run 3799 (run 21 (run 3737 (run 11 s0)))) := by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus]
  rw [h_run, hsplit]
  obtain ⟨⟨hpc0, hprog0, hspa0, herr0⟩, hrod0, hw0, hrd0⟩ := h_pre
  simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hrd0 hw0
  obtain ⟨⟨-, hI_s⟩, ⟨hS_o, hS_s⟩, ⟨hT_o, hT_s⟩⟩ := hrd0
  have hOS : mem_separate' (r (.GPR 3#5) s0) 32 (r (.GPR 31#5) s0 - 368#64) 368 := hw0.get 0 1
  have htr : mem_separate' text_base text_size rodata_base rodata_size := hw0.get 2 3
  have hSt : mem_separate' (r (.GPR 31#5) s0 - 368#64) 368 text_base text_size := hw0.get 1 2
  have hSr : mem_separate' (r (.GPR 31#5) s0 - 368#64) 368 rodata_base rodata_size :=
    hw0.get 1 3
  have hOt : mem_separate' (r (.GPR 3#5) s0) 32 text_base text_size := hw0.get 0 2
  have hOr : mem_separate' (r (.GPR 3#5) s0) 32 rodata_base rodata_size := hw0.get 0 3
  simp only [text_base, text_size, rodata_base, rodata_size] at hSt hSr hOt hOr
  have hFA : mem_separate' (r (.GPR 31#5) s0 - 96#64) 32 (r (.GPR 31#5) s0 - 96#64 - 272#64)
      272 := by sep_omega hOS
  have hOF : mem_separate' (r (.GPR 3#5) s0) 32 (r (.GPR 31#5) s0 - 96#64 - 272#64) 272 := by
    sep_omega hOS
  -- Prologue, up to the `bl` into `compress_half_into`.
  obtain ⟨a_pc, a_err, a_prog, a_spa, a_sp, a_x0, a_x2, a_x1, a_x19, a_x20, a_x21, a_x30, a_regs,
      a_s64, a_s80, a_mem⟩ :=
    ihr_pro s0 (run 11 s0) hpc0 hprog0 herr0 hspa0 (by sep_omega hOS) rfl
  generalize run 11 s0 = sA at *
  have hSA : r (.GPR 31#5) sA - 272#64 = r (.GPR 31#5) s0 - 96#64 - 272#64 := by rw [a_sp]
  have hrodA : RodataLoaded sA := fun i hi => by
    rw [a_mem 1 _ (by simp only [rodata_size, rodata_base] at hi ⊢; sep_omega hSr)]
    exact hrod0 i hi
  have hpreA : HashPre entry_compress_half_into 272 [r (.GPR 0) sA, r (.GPR 1) sA] (r (.GPR 2) sA) sA := by
    refine ⟨⟨a_pc, a_prog, a_spa, a_err⟩, hrodA, ?_, ?_⟩
    · simp only [BitVec.ofNat_eq_ofNat, a_x2, a_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first
        | exact htr
        | (try simp only [text_base, text_size, rodata_base, rodata_size])
          sep_omega hOS hSt hSr
    · simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, a_x0, a_x1, a_x2, a_sp, iv_ihr_finalize]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      all_goals sep_omega hOS hSr hI_s
  -- `compress_half_into identityIv imr` into `[sp, sp + 32)`.
  have hB := compress_half_into_correct sA (run 3737 sA) hpreA rfl
  simp only [BitVec.ofNat_eq_ofNat, a_x0, a_x1, a_x2] at hB
  generalize run 3737 sA = sB at *
  have b_sp : r (.GPR 31#5) sB = r (.GPR 31#5) s0 - 96#64 := (hB.regs _ (by decide)).trans a_sp
  have b_x19 : r (.GPR 19#5) sB = r (.GPR 3#5) s0 := (hB.regs _ (by decide)).trans a_x19
  have b_x20 : r (.GPR 20#5) sB = r (.GPR 2#5) s0 := (hB.regs _ (by decide)).trans a_x20
  have b_x21 : r (.GPR 21#5) sB = r (.GPR 1#5) s0 := (hB.regs _ (by decide)).trans a_x21
  -- Between the calls: `bytes_to_state` into `[sp + 32, sp + 64)`.
  obtain ⟨c_pc, c_err, c_prog, c_x0, c_x1, c_x2, c_x3, c_x30, c_regs, c_state, c_mem⟩ :=
    ihr_mid sB (run 21 sB) (hB.pc.trans a_x30) hB.program hB.err hB.sp_aligned
      (by rw [b_sp]; sep_omega hOS) rfl
  rw [b_sp] at c_x0 c_state c_mem
  rw [b_x19] at c_x3
  rw [b_x20] at c_x2
  rw [b_x21] at c_x1
  generalize run 21 sB = sC at *
  have c_sp : r (.GPR 31#5) sC = r (.GPR 31#5) s0 - 96#64 := (c_regs _ (by decide)).trans b_sp
  have hSC : r (.GPR 31#5) sC - 272#64 = r (.GPR 31#5) s0 - 96#64 - 272#64 := by rw [c_sp]
  have hrodC : RodataLoaded sC := fun i hi => by
    have h1 : mem_separate' (rodata_base + BitVec.ofNat 64 i) 1 (r (.GPR 31#5) s0 - 368#64)
        368 := by
      simp only [rodata_size, rodata_base] at hi ⊢; sep_omega hSr
    rw [c_mem 1 _ (by sep_omega h1 hOS),
      hB.read_eq' hSA hFA (by sep_omega h1 hOS) (by sep_omega h1 hOS),
      a_mem 1 _ (by sep_omega h1 hOS)]
    exact hrod0 i hi
  have hpreC : HashPre entry_compress_2x32_into 272 [r (.GPR 0) sC, r (.GPR 1) sC, r (.GPR 2) sC]
      (r (.GPR 3) sC) sC := by
    refine ⟨⟨c_pc, c_prog, sp_aligned_of_sp (c_regs _ (by decide)) hB.sp_aligned, c_err⟩,
      hrodC, ?_, ?_⟩
    · simp only [BitVec.ofNat_eq_ofNat, c_x3, c_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first
        | exact htr
        | (try simp only [text_base, text_size, rodata_base, rodata_size])
          sep_omega hOS hSt hSr hOt hOr
    · simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, c_x0, c_x1, c_x2, c_x3, c_sp]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      all_goals sep_omega hOS hS_o hS_s hT_o hT_s
  -- `compress_2x32_into` of that state and the two type roots, into `*out`.
  have hD := compress_2x32_into_correct sC (run 3799 sC) hpreC rfl
  simp only [BitVec.ofNat_eq_ofNat, c_x0, c_x1, c_x2, c_x3] at hD
  generalize run 3799 sC = sD at *
  have d_sp : r (.GPR 31#5) sD = r (.GPR 31#5) s0 - 96#64 := (hD.regs _ (by decide)).trans c_sp
  have hsaved : ∀ o : BitVec 64, 64 ≤ o.toNat → o.toNat + 16 ≤ 96 →
      read_mem_bytes 16 (r (.GPR 31#5) s0 - 96#64 + o) sD =
        read_mem_bytes 16 (r (.GPR 31#5) s0 - 96#64 + o) sA := by
    intro o ho1 ho2
    rw [hD.read_eq' hSC hOF (by sep_omega hOS) (by sep_omega hOS),
      c_mem 16 _ (by sep_omega hOS),
      hB.read_eq' hSA hFA (by sep_omega hOS) (by sep_omega hOS)]
  -- Epilogue.
  obtain ⟨e_pc, e_err, e_prog, e_sp, e_x19, e_x20, e_x21, e_x30, e_regs, e_mem⟩ :=
    ihr_epi sD (run 4 sD) (r (.GPR 19#5) s0) (r (.GPR 20#5) s0) (r (.GPR 21#5) s0)
      (r (.GPR 30#5) s0) (hD.pc.trans c_x30) hD.program hD.err hD.sp_aligned
      (by rw [d_sp, hsaved 80#64 (by decide) (by decide)]; exact a_s80)
      (by rw [d_sp, hsaved 64#64 (by decide) (by decide)]; exact a_s64) rfl
  generalize run 4 sD = sE at *
  have e_sp' : r (.GPR 31#5) sE = r (.GPR 31#5) s0 := by
    rw [e_sp, d_sp, BitVec.sub_add_cancel]
  refine ⟨e_err, e_pc, e_prog, sp_aligned_of_sp e_sp' hspa0, ?_, ?_, ?_⟩
  · -- the hash
    have hin : ∀ A, mem_separate' A 32 (r (.GPR 31#5) s0 - 368#64) 368 →
        hash_at A sC = hash_at A s0 := fun A hA => hash_at_congr fun k hk => by
      have h1 := sep_byte hA hk
      rw [c_mem 1 _ (by sep_omega h1 hOS),
        hB.read_eq' hSA hFA (by sep_omega h1 hOS) (by sep_omega h1 hOS),
        a_mem 1 _ (by sep_omega h1 hOS)]
    have himr : hash_at (r (.GPR 0#5) s0) sA = hash_at (r (.GPR 0#5) s0) s0 :=
      hash_at_congr fun k hk => by
        have h1 := sep_byte hI_s hk
        exact a_mem 1 _ (by sep_omega h1 hOS)
    simp only [BitVec.ofNat_eq_ofNat]
    rw [hash_at_of_mem_eq e_mem, hD.hash, c_state, hB.hash, ihr_finalize_iv sA hrodA, himr,
      hin _ hS_s, hin _ hT_s]
    rfl
  · intro f hf
    by_cases hs : f ∈ [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact e_x19
      · exact e_x20
      · exact e_x21
      · exact e_x30
      · exact e_sp'
    · have hf' : f ∉ hash_clobbers ++ [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 30#5, .GPR 31#5] :=
        fun h => (List.mem_append.1 h).elim hf hs
      rw [e_regs f (not_mem_of_subset (by decide) hf'),
        hD.regs f (not_mem_of_subset (by decide) hf'),
        c_regs f (not_mem_of_subset (by decide) hf'),
        hB.regs f (not_mem_of_subset (by decide) hf'),
        a_regs f (not_mem_of_subset (by decide) hf')]
  · intro n a hsep
    have ha0 : mem_separate' a n (r (.GPR 3#5) s0) 32 := hsep.get 0 1
    have ha1 : mem_separate' a n (r (.GPR 31#5) s0 - 368#64) 368 := hsep.get 0 2
    rw [read_mem_bytes_of_mem_eq e_mem, hD.read_eq' hSC hOF ha0 (by sep_omega ha1 hOS),
      c_mem n a (by sep_omega ha1 hOS),
      hB.read_eq' hSA hFA (by sep_omega ha1 hOS) (by sep_omega ha1 hOS),
      a_mem n a (by sep_omega ha1 hOS)]

set_option maxHeartbeats 0 in
/-- **`r4s_amr_comp` computes `Spec`'s `Merkle.amrComp`** of the hashes at `x0`, `x1`, `x2`
(type roots `A`, `B`, `C`), `x3`, `x4` (the children's AMRs), into `*x5`: 11396
instructions, of which three `bl` (into `compress_half_into` and twice into
`compress_2x32_into`, each with its own `bl` into `r4s_sha256_compress`). Uses at most 416
bytes below `sp`. -/
theorem r4s_amr_comp_correct (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_amr_comp 416 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0, r (.GPR 3) s0,
      r (.GPR 4) s0] (r (.GPR 5) s0) s0)
    (h_run : sf = run 11396 s0) :
    HashPost 416 (r (.GPR 5) s0)
      (Merkle.amrComp (hash_at (r (.GPR 0) s0) s0) (hash_at (r (.GPR 1) s0) s0)
        (hash_at (r (.GPR 2) s0) s0) (hash_at (r (.GPR 3) s0) s0) (hash_at (r (.GPR 4) s0) s0))
      s0 sf := by
  have hsplit : run 11396 s0 =
      run 5 (run 3799 (run 21 (run 3799 (run 21 (run 3737 (run 14 s0)))))) := by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus, ← run_plus, ← run_plus]
  rw [h_run, hsplit]
  obtain ⟨⟨hpc0, hprog0, hspa0, herr0⟩, hrod0, hw0, hrd0⟩ := h_pre
  simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hrd0 hw0
  obtain ⟨⟨-, hA_s⟩, ⟨hB_o, hB_s⟩, ⟨hC_o, hC_s⟩, ⟨hL_o, hL_s⟩, ⟨hR_o, hR_s⟩⟩ := hrd0
  have hOS : mem_separate' (r (.GPR 5#5) s0) 32 (r (.GPR 31#5) s0 - 416#64) 416 := hw0.get 0 1
  have htr : mem_separate' text_base text_size rodata_base rodata_size := hw0.get 2 3
  have hSt : mem_separate' (r (.GPR 31#5) s0 - 416#64) 416 text_base text_size := hw0.get 1 2
  have hSr : mem_separate' (r (.GPR 31#5) s0 - 416#64) 416 rodata_base rodata_size :=
    hw0.get 1 3
  have hOt : mem_separate' (r (.GPR 5#5) s0) 32 text_base text_size := hw0.get 0 2
  have hOr : mem_separate' (r (.GPR 5#5) s0) 32 rodata_base rodata_size := hw0.get 0 3
  simp only [text_base, text_size, rodata_base, rodata_size] at hSt hSr hOt hOr
  have hFA : mem_separate' (r (.GPR 31#5) s0 - 144#64) 32 (r (.GPR 31#5) s0 - 144#64 - 272#64)
      272 := by sep_omega hOS
  have hFD : mem_separate' (r (.GPR 31#5) s0 - 144#64 + 32#64) 32
      (r (.GPR 31#5) s0 - 144#64 - 272#64) 272 := by sep_omega hOS
  have hOF : mem_separate' (r (.GPR 5#5) s0) 32 (r (.GPR 31#5) s0 - 144#64 - 272#64) 272 := by
    sep_omega hOS
  have hrodX : ∀ s : ArmState,
      (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
        read_mem_bytes n a s = read_mem_bytes n a s0) → RodataLoaded s := fun s hs i hi => by
    have h1 : mem_separate' (rodata_base + BitVec.ofNat 64 i) 1 (r (.GPR 31#5) s0 - 416#64)
        416 := by
      simp only [rodata_size, rodata_base] at hi ⊢; sep_omega hSr
    rw [hs 1 _ h1]
    exact hrod0 i hi
  -- Prologue, up to the `bl` into `compress_half_into`.
  obtain ⟨a_pc, a_err, a_prog, a_spa, a_sp, a_x0, a_x2, a_x1, a_x19, a_x20, a_x21, a_x22, a_x23,
      a_x30, a_regs, a_s96, a_s112, a_s128, a_mem⟩ :=
    amr_pro s0 (run 14 s0) hpc0 hprog0 herr0 hspa0 (by sep_omega hOS) rfl
  generalize run 14 s0 = sA at *
  have fA : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sA = read_mem_bytes n a s0 := fun n a h =>
    a_mem n a (by sep_omega h hOS)
  have hSA : r (.GPR 31#5) sA - 272#64 = r (.GPR 31#5) s0 - 144#64 - 272#64 := by rw [a_sp]
  have hrodA := hrodX sA fA
  have hpreA : HashPre entry_compress_half_into 272 [r (.GPR 0) sA, r (.GPR 1) sA] (r (.GPR 2) sA) sA := by
    refine ⟨⟨a_pc, a_prog, a_spa, a_err⟩, hrodA, ?_, ?_⟩
    · simp only [BitVec.ofNat_eq_ofNat, a_x2, a_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first
        | exact htr
        | (try simp only [text_base, text_size, rodata_base, rodata_size])
          sep_omega hOS hSt hSr
    · simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, a_x0, a_x1, a_x2, a_sp, iv_amr_comp]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      all_goals sep_omega hOS hSr hA_s
  -- `compress_half_into amrCompIv a` into `[sp, sp + 32)`.
  have hB := compress_half_into_correct sA (run 3737 sA) hpreA rfl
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
  -- `bytes_to_state` into `[sp + 64, sp + 96)`; arguments of the first `compress_2x32_into`.
  obtain ⟨c_pc, c_err, c_prog, c_x0, c_x1, c_x2, c_x3, c_x30, c_regs, c_state, c_mem⟩ :=
    amr_mid1 sB (run 21 sB) (hB.pc.trans a_x30) hB.program hB.err hB.sp_aligned
      (by rw [b_sp]; sep_omega hOS) rfl
  rw [b_sp] at c_x0 c_x3 c_state c_mem
  rw [b_x23] at c_x1
  rw [b_x22] at c_x2
  generalize run 21 sB = sC at *
  have c_sp : r (.GPR 31#5) sC = r (.GPR 31#5) s0 - 144#64 := (c_regs _ (by decide)).trans b_sp
  have hSC : r (.GPR 31#5) sC - 272#64 = r (.GPR 31#5) s0 - 144#64 - 272#64 := by rw [c_sp]
  have fC : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sC = read_mem_bytes n a s0 := fun n a h => by
    rw [c_mem n a (by sep_omega h hOS), fB n a h]
  have hpreC : HashPre entry_compress_2x32_into 272 [r (.GPR 0) sC, r (.GPR 1) sC, r (.GPR 2) sC]
      (r (.GPR 3) sC) sC := by
    refine ⟨⟨c_pc, c_prog, sp_aligned_of_sp (c_regs _ (by decide)) hB.sp_aligned, c_err⟩,
      hrodX sC fC, ?_, ?_⟩
    · simp only [BitVec.ofNat_eq_ofNat, c_x3, c_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first
        | exact htr
        | (try simp only [text_base, text_size, rodata_base, rodata_size])
          sep_omega hOS hSt hSr
    · simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, c_x0, c_x1, c_x2, c_x3, c_sp]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      all_goals sep_omega hOS hB_s hC_s
  -- `compress_2x32_into` of that state, `b` and `c`, into `[sp + 32, sp + 64)`.
  have hD := compress_2x32_into_correct sC (run 3799 sC) hpreC rfl
  simp only [BitVec.ofNat_eq_ofNat, c_x0, c_x1, c_x2, c_x3] at hD
  generalize run 3799 sC = sD at *
  have fD : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sD = read_mem_bytes n a s0 := fun n a h => by
    rw [hD.read_eq' hSC hFD (by sep_omega h hOS) (by sep_omega h hOS), fC n a h]
  have d_sp : r (.GPR 31#5) sD = r (.GPR 31#5) s0 - 144#64 := (hD.regs _ (by decide)).trans c_sp
  have d_x19 : r (.GPR 19#5) sD = r (.GPR 5#5) s0 :=
    ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x19
  have d_x20 : r (.GPR 20#5) sD = r (.GPR 4#5) s0 :=
    ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x20
  have d_x21 : r (.GPR 21#5) sD = r (.GPR 3#5) s0 :=
    ((hD.regs _ (by decide)).trans (c_regs _ (by decide))).trans b_x21
  -- `bytes_to_state` of that hash; arguments of the second `compress_2x32_into`.
  obtain ⟨e_pc, e_err, e_prog, e_x0, e_x1, e_x2, e_x3, e_x30, e_regs, e_state, e_mem⟩ :=
    amr_mid2 sD (run 21 sD) (hD.pc.trans c_x30) hD.program hD.err hD.sp_aligned
      (by rw [d_sp]; sep_omega hOS) rfl
  rw [d_sp] at e_x0 e_state e_mem
  rw [d_x21] at e_x1
  rw [d_x20] at e_x2
  rw [d_x19] at e_x3
  generalize run 21 sD = sE at *
  have e_sp : r (.GPR 31#5) sE = r (.GPR 31#5) s0 - 144#64 := (e_regs _ (by decide)).trans d_sp
  have hSE : r (.GPR 31#5) sE - 272#64 = r (.GPR 31#5) s0 - 144#64 - 272#64 := by rw [e_sp]
  have fE : ∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
      read_mem_bytes n a sE = read_mem_bytes n a s0 := fun n a h => by
    rw [e_mem n a (by sep_omega h hOS), fD n a h]
  have hpreE : HashPre entry_compress_2x32_into 272 [r (.GPR 0) sE, r (.GPR 1) sE, r (.GPR 2) sE]
      (r (.GPR 3) sE) sE := by
    refine ⟨⟨e_pc, e_prog, sp_aligned_of_sp (e_regs _ (by decide)) hD.sp_aligned, e_err⟩,
      hrodX sE fE, ?_, ?_⟩
    · simp only [BitVec.ofNat_eq_ofNat, e_x3, e_sp]
      apply pairwiseSeparate_four <;> dsimp only
      all_goals first
        | exact htr
        | (try simp only [text_base, text_size, rodata_base, rodata_size])
          sep_omega hOS hSt hSr hOt hOr
    · simp only [BitVec.ofNat_eq_ofNat, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, e_x0, e_x1, e_x2, e_x3, e_sp]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      all_goals sep_omega hOS hL_o hL_s hR_o hR_s
  -- `compress_2x32_into` of that state and the children's AMRs, into `*out`.
  have hG := compress_2x32_into_correct sE (run 3799 sE) hpreE rfl
  simp only [BitVec.ofNat_eq_ofNat, e_x0, e_x1, e_x2, e_x3] at hG
  generalize run 3799 sE = sG at *
  have g_sp : r (.GPR 31#5) sG = r (.GPR 31#5) s0 - 144#64 := (hG.regs _ (by decide)).trans e_sp
  have hsaved : ∀ o : BitVec 64, 96 ≤ o.toNat → o.toNat + 16 ≤ 144 →
      read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + o) sG =
        read_mem_bytes 16 (r (.GPR 31#5) s0 - 144#64 + o) sA := by
    intro o ho1 ho2
    rw [hG.read_eq' hSE hOF (by sep_omega hOS) (by sep_omega hOS), e_mem 16 _ (by sep_omega hOS),
      hD.read_eq' hSC hFD (by sep_omega hOS) (by sep_omega hOS), c_mem 16 _ (by sep_omega hOS),
      hB.read_eq' hSA hFA (by sep_omega hOS) (by sep_omega hOS)]
  -- Epilogue.
  obtain ⟨z_pc, z_err, z_prog, z_sp, z_x19, z_x20, z_x21, z_x22, z_x23, z_x30, z_regs, z_mem⟩ :=
    amr_epi sG (run 5 sG) (r (.GPR 19#5) s0) (r (.GPR 20#5) s0) (r (.GPR 21#5) s0)
      (r (.GPR 22#5) s0) (r (.GPR 23#5) s0) (r (.GPR 30#5) s0) (hG.pc.trans e_x30) hG.program
      hG.err hG.sp_aligned
      (by rw [g_sp, hsaved 128#64 (by decide) (by decide)]; exact a_s128)
      (by rw [g_sp, hsaved 112#64 (by decide) (by decide)]; exact a_s112)
      (by rw [g_sp, hsaved 96#64 (by decide) (by decide)]; exact a_s96) rfl
  generalize run 5 sG = sZ at *
  have z_sp' : r (.GPR 31#5) sZ = r (.GPR 31#5) s0 := by
    rw [z_sp, g_sp, BitVec.sub_add_cancel]
  refine ⟨z_err, z_pc, z_prog, sp_aligned_of_sp z_sp' hspa0, ?_, ?_, ?_⟩
  · -- the hash
    have hin : ∀ (s : ArmState), (∀ n a, mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 →
        read_mem_bytes n a s = read_mem_bytes n a s0) → ∀ A,
        mem_separate' A 32 (r (.GPR 31#5) s0 - 416#64) 416 → hash_at A s = hash_at A s0 :=
      fun s hs A hA => hash_at_congr fun k hk => hs 1 _ (sep_byte hA hk)
    simp only [BitVec.ofNat_eq_ofNat]
    rw [hash_at_of_mem_eq z_mem, hG.hash, e_state, hD.hash, c_state, hB.hash,
      amr_comp_iv sA hrodA, hin sA fA _ hA_s, hin sC fC _ hB_s, hin sC fC _ hC_s,
      hin sE fE _ hL_s, hin sE fE _ hR_s]
    rfl
  · intro f hf
    by_cases hs : f ∈ [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 30#5,
        .GPR 31#5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact z_x19
      · exact z_x20
      · exact z_x21
      · exact z_x22
      · exact z_x23
      · exact z_x30
      · exact z_sp'
    · have hf' : f ∉ hash_clobbers ++ [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5,
          .GPR 30#5, .GPR 31#5] := fun h => (List.mem_append.1 h).elim hf hs
      rw [z_regs f (not_mem_of_subset (by decide) hf'),
        hG.regs f (not_mem_of_subset (by decide) hf'),
        e_regs f (not_mem_of_subset (by decide) hf'),
        hD.regs f (not_mem_of_subset (by decide) hf'),
        c_regs f (not_mem_of_subset (by decide) hf'),
        hB.regs f (not_mem_of_subset (by decide) hf'),
        a_regs f (not_mem_of_subset (by decide) hf')]
  · intro n a hsep
    have ha0 : mem_separate' a n (r (.GPR 5#5) s0) 32 := hsep.get 0 1
    have ha1 : mem_separate' a n (r (.GPR 31#5) s0 - 416#64) 416 := hsep.get 0 2
    rw [read_mem_bytes_of_mem_eq z_mem, hG.read_eq' hSE hOF ha0 (by sep_omega ha1 hOS),
      fE n a ha1]

/-! ## `Spec` corollaries: the Merkle roots of `Ty` and `Term` constructors -/

/-- `r4s_tmr_sum` computes `Spec`'s type Merkle root of `A + B` from those of `A` and `B`. -/
theorem r4s_tmr_sum_typeRoot (A B : Ty) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_sum 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) (hA : hash_at (r (.GPR 0) s0) s0 = Merkle.typeRoot A)
    (hB : hash_at (r (.GPR 1) s0) s0 = Merkle.typeRoot B) :
    hash_at (r (.GPR 2) s0) sf = Merkle.typeRoot (.sum A B) := by
  rw [(r4s_tmr_sum_correct s0 sf h_pre h_run).hash, hA, hB]
  rfl

/-- `r4s_tmr_prod` computes `Spec`'s type Merkle root of `A × B` from those of `A` and `B`. -/
theorem r4s_tmr_prod_typeRoot (A B : Ty) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_tmr_prod 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) (hA : hash_at (r (.GPR 0) s0) s0 = Merkle.typeRoot A)
    (hB : hash_at (r (.GPR 1) s0) s0 = Merkle.typeRoot B) :
    hash_at (r (.GPR 2) s0) sf = Merkle.typeRoot (.prod A B) := by
  rw [(r4s_tmr_prod_correct s0 sf h_pre h_run).hash, hA, hB]
  rfl

/-- `r4s_cmr_comp` computes `Spec`'s CMR of `comp s t` from those of `s` and `t`. -/
theorem r4s_cmr_comp_cmr {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) {A B C : Ty}
    (s : Term J A B) (t : Term J B C) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_comp 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0)
    (h_run : sf = run 3805 s0) (hs : hash_at (r (.GPR 0) s0) s0 = Merkle.cmr jr s)
    (ht : hash_at (r (.GPR 1) s0) s0 = Merkle.cmr jr t) :
    hash_at (r (.GPR 2) s0) sf = Merkle.cmr jr (.comp s t) := by
  rw [(r4s_cmr_comp_correct s0 sf h_pre h_run).hash, hs, ht]
  rfl

/-- `r4s_cmr_injl` computes `Spec`'s CMR of `injl t` from that of `t`. -/
theorem r4s_cmr_injl_cmr {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) {A B C : Ty}
    (t : Term J A B) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_cmr_injl 272 [r (.GPR 0) s0] (r (.GPR 1) s0) s0)
    (h_run : sf = run 3742 s0) (ht : hash_at (r (.GPR 0) s0) s0 = Merkle.cmr jr t) :
    hash_at (r (.GPR 1) s0) sf = Merkle.cmr jr (Term.injl (C := C) t) := by
  rw [(r4s_cmr_injl_correct s0 sf h_pre h_run).hash, ht]
  rfl

/-- `r4s_ihr_finalize` computes `Spec`'s IHR of `t : A → B` from its IMR and the type roots of
`A` and `B`. -/
theorem r4s_ihr_finalize_ihr {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) {A B : Ty}
    (t : Term J A B) (s0 sf : ArmState)
    (h_pre : HashPre entry_r4s_ihr_finalize 368 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0]
      (r (.GPR 3) s0) s0)
    (h_run : sf = run 7572 s0) (ht : hash_at (r (.GPR 0) s0) s0 = Merkle.imr jr t)
    (hA : hash_at (r (.GPR 1) s0) s0 = Merkle.typeRoot A)
    (hB : hash_at (r (.GPR 2) s0) s0 = Merkle.typeRoot B) :
    hash_at (r (.GPR 3) s0) sf = Merkle.ihr jr t := by
  rw [(r4s_ihr_finalize_correct s0 sf h_pre h_run).hash, ht, hA, hB]
  rfl

/-- `r4s_amr_comp` computes `Spec`'s AMR of `comp s t : A → C` (through `B`) from the type
roots of `A`, `B`, `C` and the AMRs of `s` and `t`. -/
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
  rw [(r4s_amr_comp_correct s0 sf h_pre h_run).hash, hA, hB, hC, hs, ht]
  rfl

/-! ## Non-vacuity -/

/-- `rodataMem` with five 32-byte hashes `hs 0`, …, `hs 4` at `0x30000 + 32 k`: big-endian
words (as `hash_at` reads them), except that with `le0` the first is a little-endian
`[u32; 8]` (as `state_at` reads an IV). -/
def hashesMem (le0 : Bool) (hs : Nat → Hash256) : Memory := fun a =>
  if (a - 0x30000#64).toNat < 160 then
    extractLsb' (8 * (if le0 && (a - 0x30000#64).toNat < 32 then (a - 0x30000#64).toNat % 4
      else 3 - (a - 0x30000#64).toNat % 4)) 8
      (hashWord (hs ((a - 0x30000#64).toNat / 32)) ((a - 0x30000#64).toNat % 32 / 4))
  else rodataMem a

/-- The witness registers: `x0`–`x5` at `0x30000 + 32 k`, `sp = 0x50000` (the stack below
it), return address `x30 = 0x100000`, `pc = entry`. -/
def hashesRegs (entry : BitVec 64) : ArmState :=
  w (.GPR 30) 0x100000#64 <| w (.GPR 31) 0x50000#64 <| w (.GPR 5) 0x300a0#64 <|
    w (.GPR 4) 0x30080#64 <| w (.GPR 3) 0x30060#64 <| w (.GPR 2) 0x30040#64 <|
    w (.GPR 1) 0x30020#64 <| w (.GPR 0) 0x30000#64 <| entryState text_program entry

theorem hashes_witness (entry : BitVec 64) (le0 : Bool) (hs : Nat → Hash256) : ∃ s0 : ArmState,
    Entry text_program entry s0 ∧ RodataLoaded s0 ∧
    r (.GPR 0) s0 = 0x30000#64 ∧ r (.GPR 1) s0 = 0x30020#64 ∧ r (.GPR 2) s0 = 0x30040#64 ∧
    r (.GPR 3) s0 = 0x30060#64 ∧ r (.GPR 4) s0 = 0x30080#64 ∧ r (.GPR 5) s0 = 0x300a0#64 ∧
    r (.GPR 31) s0 = 0x50000#64 ∧ r (.GPR 30) s0 = 0x100000#64 ∧
    (le0 = false → hash_at 0x30000#64 s0 = hs 0) ∧ (le0 = true → state_at 0x30000#64 s0 = hs 0) ∧
    hash_at 0x30020#64 s0 = hs 1 ∧ hash_at 0x30040#64 s0 = hs 2 ∧
    hash_at 0x30060#64 s0 = hs 3 ∧ hash_at 0x30080#64 s0 = hs 4 := by
  obtain ⟨s0, hs0⟩ : ∃ s : ArmState, s = { hashesRegs entry with mem := hashesMem le0 hs } :=
    ⟨_, rfl⟩
  have hr : ∀ f, r f s0 = r f (hashesRegs entry) := by
    intro f; subst hs0; cases f <;> with_unfolding_all rfl
  have hmem : ∀ n a, read_mem_bytes n a s0 = Memory.read_bytes n a (hashesMem le0 hs) := by
    intro n a
    subst hs0
    simp only [memory_rules]
  refine ⟨s0, ⟨?pc, ?program, ?sp, ?err⟩, ?rodata, (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), (hr _).trans (by with_unfolding_all rfl),
    (hr _).trans (by with_unfolding_all rfl), ?h0, ?s0, ?h1, ?h2, ?h3, ?h4⟩
  case pc => exact (hr .PC).trans (by with_unfolding_all rfl)
  case program => subst hs0; simp [hashesRegs, entryState, state_simp_rules, set_program]
  case sp =>
    have sp' : r (.GPR 31#5) s0 = 0x50000#64 := (hr _).trans (by with_unfolding_all rfl)
    simp only [CheckSPAlignment, Aligned, read_gpr, sp']
    decide
  case err => exact (hr .ERR).trans (by with_unfolding_all rfl)
  case rodata =>
    intro i hi
    simp only [rodata_size] at hi
    rw [hmem, Memory.read_bytes_one_eq]
    show hashesMem le0 hs (rodata_base + BitVec.ofNat 64 i) = _
    have h0 : ¬ (rodata_base + BitVec.ofNat 64 i - 0x30000#64).toNat < 160 := by
      simp only [rodata_base]; bv_omega
    have h2 : rodata_base + BitVec.ofNat 64 i - rodata_base = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have h3 : (BitVec.ofNat 64 i).toNat = i := by
      simp only [BitVec.toNat_ofNat]
      omega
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

/-- `r4s_compress_2x32`'s precondition holds for every input: any IV and hashes, here at
`0x30000 + 32 k`, with `*out` at `0x30000 + 32 · 3` and `sp = 0x50000`. -/
theorem r4s_compress_2x32_pre_satisfiable (iv left right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_compress_2x32 272 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0] (r (.GPR 3) s0) s0 ∧
    state_at (r (.GPR 0) s0) s0 = iv ∧
    hash_at (r (.GPR 1) s0) s0 = left ∧
    hash_at (r (.GPR 2) s0) s0 = right := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, s0h, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_compress_2x32 true fun k => [iv, left, right].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩,
    by rw [x0]; exact s0h rfl,
    by rw [x1]; exact h1,
    by rw [x2]; exact h2⟩
  · simp only [x3, sp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [x0, x1, x2, x3, sp]
    simp [mem_separate'.iff_omega]

/-- `r4s_compress_half`'s precondition holds for every input: any IV and hashes, here at
`0x30000 + 32 k`, with `*out` at `0x30000 + 32 · 2` and `sp = 0x50000`. -/
theorem r4s_compress_half_pre_satisfiable (iv right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_compress_half 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    state_at (r (.GPR 0) s0) s0 = iv ∧
    hash_at (r (.GPR 1) s0) s0 = right := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, s0h, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_compress_half true fun k => [iv, right].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩,
    by rw [x0]; exact s0h rfl,
    by rw [x1]; exact h1⟩
  · simp only [x2, sp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [x0, x1, x2, sp]
    simp [mem_separate'.iff_omega]

/-- `r4s_tmr_sum`'s precondition holds for every input: any hashes, here at
`0x30000 + 32 k`, with `*out` at `0x30000 + 32 · 2` and `sp = 0x50000`. -/
theorem r4s_tmr_sum_pre_satisfiable (a b : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_tmr_sum 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧
    hash_at (r (.GPR 1) s0) s0 = b := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, s0h, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_tmr_sum false fun k => [a, b].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩,
    by rw [x0]; exact h0 rfl,
    by rw [x1]; exact h1⟩
  · simp only [x2, sp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [x0, x1, x2, sp]
    simp [mem_separate'.iff_omega]

/-- `r4s_tmr_prod`'s precondition holds for every input: any hashes, here at
`0x30000 + 32 k`, with `*out` at `0x30000 + 32 · 2` and `sp = 0x50000`. -/
theorem r4s_tmr_prod_pre_satisfiable (a b : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_tmr_prod 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧
    hash_at (r (.GPR 1) s0) s0 = b := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, s0h, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_tmr_prod false fun k => [a, b].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩,
    by rw [x0]; exact h0 rfl,
    by rw [x1]; exact h1⟩
  · simp only [x2, sp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [x0, x1, x2, sp]
    simp [mem_separate'.iff_omega]

/-- `r4s_cmr_comp`'s precondition holds for every input: any hashes, here at
`0x30000 + 32 k`, with `*out` at `0x30000 + 32 · 2` and `sp = 0x50000`. -/
theorem r4s_cmr_comp_pre_satisfiable (left right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_cmr_comp 272 [r (.GPR 0) s0, r (.GPR 1) s0] (r (.GPR 2) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = left ∧
    hash_at (r (.GPR 1) s0) s0 = right := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, s0h, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_cmr_comp false fun k => [left, right].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩,
    by rw [x0]; exact h0 rfl,
    by rw [x1]; exact h1⟩
  · simp only [x2, sp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [x0, x1, x2, sp]
    simp [mem_separate'.iff_omega]

/-- `r4s_cmr_injl`'s precondition holds for every input: any hashes, here at
`0x30000 + 32 k`, with `*out` at `0x30000 + 32 · 1` and `sp = 0x50000`. -/
theorem r4s_cmr_injl_pre_satisfiable (child : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_cmr_injl 272 [r (.GPR 0) s0] (r (.GPR 1) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = child := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, s0h, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_cmr_injl false fun k => [child].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩,
    by rw [x0]; exact h0 rfl⟩
  · simp only [x1, sp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [x0, x1, sp]
    simp [mem_separate'.iff_omega]

/-- `r4s_ihr_finalize`'s precondition holds for every input: any hashes, here at
`0x30000 + 32 k`, with `*out` at `0x30000 + 32 · 3` and `sp = 0x50000`. -/
theorem r4s_ihr_finalize_pre_satisfiable (imr src tgt : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_ihr_finalize 368 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0] (r (.GPR 3) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = imr ∧
    hash_at (r (.GPR 1) s0) s0 = src ∧
    hash_at (r (.GPR 2) s0) s0 = tgt := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, s0h, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_ihr_finalize false fun k => [imr, src, tgt].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩,
    by rw [x0]; exact h0 rfl,
    by rw [x1]; exact h1,
    by rw [x2]; exact h2⟩
  · simp only [x3, sp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [x0, x1, x2, x3, sp]
    simp [mem_separate'.iff_omega]

/-- `r4s_amr_comp`'s precondition holds for every input: any hashes, here at
`0x30000 + 32 k`, with `*out` at `0x30000 + 32 · 5` and `sp = 0x50000`. -/
theorem r4s_amr_comp_pre_satisfiable (a b c left right : Hash256) : ∃ s0 : ArmState,
    HashPre entry_r4s_amr_comp 416 [r (.GPR 0) s0, r (.GPR 1) s0, r (.GPR 2) s0, r (.GPR 3) s0, r (.GPR 4) s0] (r (.GPR 5) s0) s0 ∧
    hash_at (r (.GPR 0) s0) s0 = a ∧
    hash_at (r (.GPR 1) s0) s0 = b ∧
    hash_at (r (.GPR 2) s0) s0 = c ∧
    hash_at (r (.GPR 3) s0) s0 = left ∧
    hash_at (r (.GPR 4) s0) s0 = right := by
  obtain ⟨s0, he, hrod, x0, x1, x2, x3, x4, x5, sp, -, h0, s0h, h1, h2, h3, h4⟩ :=
    hashes_witness entry_r4s_amr_comp false fun k => [a, b, c, left, right].getD k Hash256.zero
  refine ⟨s0, ⟨he, hrod, ?_, ?_⟩,
    by rw [x0]; exact h0 rfl,
    by rw [x1]; exact h1,
    by rw [x2]; exact h2,
    by rw [x3]; exact h3,
    by rw [x4]; exact h4⟩
  · simp only [x5, sp]
    simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega,
      text_base, text_size, rodata_base, rodata_size]
  · simp only [x0, x1, x2, x3, x4, x5, sp]
    simp [mem_separate'.iff_omega]

end SimplicityBin.SHA256
