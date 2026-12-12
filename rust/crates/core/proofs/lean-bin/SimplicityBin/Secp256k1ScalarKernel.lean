import SimplicityBin.Secp256k1ScalarRows

/-! # Scalar product and reduction modulo the secp256k1 group order

The Rust kernel uses the indirect result register x8. Its three 64-byte
workspaces occupy the first 192 bytes of the frame. The last 32 bytes
hold x19–x22. -/

namespace SimplicityBin.Secp256k1ScalarMul

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.SHA256
open SimplicityBin.Secp256k1Mul (scratch zero)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

-- The anonymous constant loaded by both reduction loops.
def cnAddr : A := 0x20280

def low (p : A) (m : Memory) := val (load p m)
def high (p : A) (m : Memory) := low (p + 32#64) m

private theorem zeros {p : A} (hp : mem_legal' p 224) (m : Memory) :
    load p (Memory.write_bytes 16 p 0#128 (Memory.write_bytes 16 (p + 16#64) 0#128 m)) = zero := by
  have read {a : A} (ha : mem_legal' a 16) (mem : Memory) (i : A) (hi : i.toNat + 4 ≤ 16) :
      Memory.read_bytes 4 (a + i) (Memory.write_bytes 16 a 0#128 mem) = 0#32 := by
    have h : mem_subset' (a + i) 4 a 16 := by
      have := ha.omega_def; constructor <;> (try simp only [mem_legal']) <;> bv_omega
    rw [Memory.read_bytes_write_bytes_eq_of_mem_subset' h]; simp [BitVec.extractLsBytes]
  have h0 : mem_legal' p 16 := by mem_omega
  have h1 : mem_legal' (p + 16#64) 16 := by mem_omega
  have hz {a : A} (ha : mem_legal' a 16) (mem : Memory) :
      Memory.read_bytes 4 a (Memory.write_bytes 16 a 0#128 mem) = 0#32 := by
    simpa only [BitVec.add_zero] using read ha mem 0#64 (by decide)
  mem_simp [load, zero, rdn_wr_disj_b hp, hz h0, read h0, hz h1]
  rw [show 20#64 = 16#64 + 4#64 by decide, show 24#64 = 16#64 + 8#64 by decide,
    show 28#64 = 16#64 + 12#64 by decide, ← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc,
    read h1 _ _ (by decide), read h1 _ _ (by decide), read h1 _ _ (by decide)]
  rfl

def Saved (e : ArmState) (m : Memory) : Prop :=
  Memory.read_bytes 16 (stack e 224 + 192#64) m = g 21 e ++ g 22 e ∧
  Memory.read_bytes 16 (stack e 224 + 208#64) m = g 19 e ++ g 20 e

def Prepared (c : Pass) (p q : A) (s : ArmState) :=
  r .PC s = c.start ∧ r .ERR s = .None ∧ s.program = text_program ∧
  g c.idx s = 0#64 ∧ g c.base s = p ∧ g c.src s = q ∧ Cached c p s

private theorem ready {c : Pass} {p q : A} {s : ArmState} {n : Nat}
    (h : Prepared c p q s) (ha : CheckSPAlignment s) (hn : 0 < n) (hc : c.count = n) :
    Ready c n p q s := by
  obtain ⟨pc, err, pg, idx, base, src, cache⟩ := h
  exact ⟨⟨by rw [ite_eq_right (Nat.ne_of_gt hn)]; exact pc, pg, ha, err⟩,
    by rw [hc, Nat.sub_self, Nat.mul_zero, idx],
    by rw [dest, base, idx, BitVec.add_zero], by rw [source, src, idx, BitVec.add_zero], cache⟩

private theorem start (s0 sf : ArmState) (hp : WritePre text_program entry_scalar_multiply 8 224 s0)
    (h_run : sf = run 13 s0) :
    Prepared product (stack s0 224) (g 1 s0) sf ∧ g 31 sf = stack s0 224 ∧ g 8 sf = g 8 s0 ∧
    product.left sf = load (g 0 s0) s0.mem ∧ load (stack s0 224) sf.mem = zero ∧
    (∀ f, f ∉ scratch → r f sf = r f s0) ∧ Saved s0 sf.mem ∧ Unchanged (stack s0 224) 224 s0 sf := by
  obtain ⟨⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩, hx, _⟩ := hp
  have h := hx.hb
  simp (config := {decide := true}) only [Cached, false_implies, and_true, Prepared, product, g, stack, read_pc, read_err, entry_scalar_multiply, w32,
    BitVec.ofNat_eq_ofNat, Saved, Unchanged] at h_s0_pc h_s0_err h hx ⊢
  sym_n 13
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
  simp only [memory_rules] at *
  mem_simp [zeros h, rdn_wr_disj h, rdn_wr_disj_b h, read_bytes_write_bytes_self, true_and,
    rdn_wr_sep hx, rdn_wr_sep_a hx, ldp_lo hx.ha, ldp_hi hx.ha, ldp_lo_a hx.ha, ldp_hi_a hx.ha,
    BitVec.reduceAdd]
  exact ⟨rfl, by sym_regs [scratch, volatile], fun _ _ hd => by
    mem_simp [rdn_wr_sep_a hd, rdn_wr_sep_ab hd, Nat.le_refl]⟩

def Prep (c : Pass) (pc i j : A) (n : Nat) : Prop :=
  ∀ s0 sf, Entry text_program pc s0 → mem_legal' (g 31 s0) 224 →
    (c = second → g 9 s0 = cnAddr) → sf = run n s0 →
    let a := g 31 s0
    Prepared c (a + j) cnAddr sf ∧ Stable s0 sf ∧
    c.left sf = load (a + i + 32#64) s0.mem ∧
    load (a + j) sf.mem = load (a + i) s0.mem ∧
    digits 3 (a + j + 52#64) sf.mem = 0 ∧ Unchanged a 192 s0 sf

set_option maxHeartbeats 2000000 in
private theorem preps : Prep first 0x12aac 0#64 64#64 20 ∧ Prep second 0x12b74 64#64 128#64 18 := by
  constructor <;> intro s0 sf hp ha hc h_run
  all_goals obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  case' left =>
    clear hc
    simp (config := {decide := true}) only [Cached, true_implies, Prepared, Stable, Unchanged, first, foldPass, g, w32, read_pc, read_err, cnAddr,
      BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ha ⊢
    sym_n 20
  case' right =>
    have h9 := hc rfl
    simp (config := {decide := true}) only [Cached, true_implies, Prepared, Stable, Unchanged, second, foldPass, g, w32, read_pc, read_err, cnAddr,
      BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ha h9 ⊢
    sym_n 18
    try simp only [h9]
  all_goals
    simp only [memory_rules] at *
    mem_simp [load, digits, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd,
      rdn_wr_disj ha, rdn_wr_disj_a ha, ldp_lo ha, ldp_hi ha, ldp_lo_a ha, ldp_hi_a ha,
      rd4_wr8_lo ha, rd4_wr8_hi ha, show 0#64 = 0#32 ++ 0#32 from rfl, BitVec.toNat_zero,
      Nat.mul_zero, Nat.zero_add, true_and]
    exact ⟨by sym_regs [scratch, volatile], fun _ _ hd => by
      mem_simp [rdn_wr_sep_a hd, Nat.le_refl]⟩

/-! ## The final fold and conditional subtraction -/

def finish (x : Limbs) (top : BitVec 32) : Limbs :=
  let z := addRow x CN top
  reduce CN z.1 z.2

private theorem reduce_top (x : Limbs) (top : A) :
    reduce CN x top = select (top ||| (plus x CN).2) x (plus x CN).1 := by rw [reduce, BitVec.or_comm]

private theorem add_first (x : BitVec 32) :
    801750719#64 + setWidth 64 x = setWidth 64 x + 801750719#64 := BitVec.add_comm _ _

set_option maxHeartbeats 2000000 in
private theorem tail (s0 sf : ArmState) (hp : Entry text_program 0x12c34 s0)
    (ho : mem_separate' (g 31 s0) 224 (g 8 s0) 32) (h_run : sf = run 80 s0) :
    let a := g 31 s0
    r .ERR sf = .None ∧ r .PC sf = g 30 s0 ∧ sf.program = s0.program ∧ g 31 sf = a + 224#64 ∧
    g 22 sf = extractLsb' 0 64 (Memory.read_bytes 16 (a + 192#64) s0.mem) ∧
    g 21 sf = extractLsb' 64 64 (Memory.read_bytes 16 (a + 192#64) s0.mem) ∧
    g 20 sf = extractLsb' 0 64 (Memory.read_bytes 16 (a + 208#64) s0.mem) ∧
    g 19 sf = extractLsb' 64 64 (Memory.read_bytes 16 (a + 208#64) s0.mem) ∧
    (∀ f, f ∉ scratch → r f sf = r f s0) ∧ Unchanged (g 8 s0) 32 s0 sf ∧
    load (g 8 s0) sf.mem = finish (load (a + 128#64) s0.mem) (Memory.read_bytes 4 (a + 160#64) s0.mem) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  simp only [g, Unchanged, read_pc, read_err, BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ho ⊢
  sym_n 80
  case h_s79_sp_aligned => exact sp_aligned_add h_s78_sp_aligned _ (by decide)
  simp only [memory_rules] at *
  mem_simp [rdn_wr_sep ho, rdn_wr_sep_b ho, true_and]
  refine ⟨by sym_regs [scratch, volatile],
    fun _ _ hd => by mem_simp [rdn_wr_sep_a hd, rdn_wr_sep_ab hd, Nat.le_refl], ?_⟩
  mem_simp [load_stores ho.hb, ldp_lo ho.ha, ldp_hi ho.ha, BitVec.reduceAdd, BitVec.not_not, lsr32]
  conv => rhs; simp only [load, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [finish, reduce_top]
  set_option backward.isDefEq.respectTransparency false in
  simp (config := {maxSteps := 1000000}) only [arm_shift, high_word, BitVec.append_zero_width,
    high_or, swap_mask, carry_first, select, blend, plus, addRow, BitVec.one_mul, CN,
    BitVec.mul_one, BitVec.mul_zero, BitVec.add_zero,
    BitVec.reduceSetWidth, BitVec.ofNat_eq_ofNat, add_first]
  rfl

def C : Nat := 0x14551231950b75fc4402da1732fc9bebf

private theorem fold_mod (l h : Nat) : (l + C * h) % secpN = (l + 2^256 * h) % secpN := by
  have he : 2^256 = C + secpN := by decide +kernel
  rw [he, Nat.add_mul, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

private theorem reduction (l h u v : Nat) (x y : Limbs)
    (hl : l < 2^256) (hh : h < 2^256) (hu : u < 2^256)
    (h₁ : u + 2^256 * v = l + C * h)
    (h₂ : val x + 2^256 * val y = u + C * v) :
    val (finish x y.a) = (l + 2^256 * h) % secpN := by
  have hv : v ≤ C := by unfold C at *; omega
  have ht : val y ≤ 2 := by unfold C at *; omega
  have hd : y.a.toNat = val y := by unfold val at *; omega
  have hw := (addRow_val x CN y.a).2
  rw [hd, show val CN = C from rfl, Nat.mul_comm (val y)] at hw
  have hx := val_lt x
  have hlt : val (addRow x CN y.a).1 + 2^256 * (addRow x CN y.a).2.toNat < 2 * secpN := by
    rw [hw]; unfold secpN C; omega
  have hc : (addRow x CN y.a).2.toNat ≤ 1 := by unfold secpN at hlt; omega
  rw [finish, reduce_val (show val CN + secpN = 2^256 by decide +kernel) _ _ hc hlt, hw,
    fold_mod, h₂, fold_mod, h₁, fold_mod]

variable {s t u : ArmState} {p : A} {n : Nat}

theorem Stable.trans (h : Stable s t) (k : Stable t u) : Stable s u :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, fun f hf => (k.2.2 f hf).trans (h.2.2 f hf)⟩

theorem Unchanged.trans (h : Unchanged p n s t) (k : Unchanged p n t u) : Unchanged p n s u :=
  fun l a ha => (k l a ha).trans (h l a ha)

private theorem extend (p : A) (m : Memory) (hz : digits 3 (p + 52#64) m = 0) :
    digits 5 (p + 32#64) m = high p m := by
  simp only [digits, high, low, val, load, BitVec.add_assoc, BitVec.reduceAdd] at hz ⊢
  omega

private theorem fold_result {c : Pass} {pc i j : A} (k : Kernel c) (prep : Prep c pc i j n)
    (hc : c.count = 5) (h9 : c.src = 9) (hj : j.toNat + 64 ≤ 192)
    (hp : Entry text_program pc s) (ha : mem_legal' (g 31 s) 224)
    (hs : mem_separate' cnAddr 20 (g 31 s) 192) (hd : digits 5 cnAddr s.mem = C)
    (hsrc : c = second → g 9 s = cnAddr) (hr : t = run (n + 150) s) :
    let a := g 31 s
    Entry text_program c.stop t ∧ Stable s t ∧ g 9 t = cnAddr ∧ Unchanged a 192 s t ∧
    low (a + j) t.mem + 2^256 * high (a + j) t.mem = low (a + i) s.mem + C * high (a + i) s.mem := by
  rw [run_plus] at hr
  obtain ⟨pr, st, lhs, seed, zeros, frame⟩ := prep s (run n s) hp ha hsrc rfl
  generalize run n s = v at pr st lhs seed zeros frame hr
  have hv := ready pr (sp_aligned_of_sp st.1 hp.sp_aligned) (by decide) hc
  have sep : mem_separate' cnAddr (4 * 5) (g 31 s + j) (32 + 4 * 5) := by sep_omega hs
  obtain ⟨he, st', src, fr, hz⟩ := rows k (n := 5) (by omega) hv sep hr
  have hz' : digits 3 (g 31 s + j + 52#64) t.mem = 0 := by
    rw [digits_frame fr (by sep_omega ha)]; exact zeros
  rw [digits_split, extend _ _ hz', seed, lhs, digits_frame frame hs, hd] at hz
  refine ⟨he, st.trans st', ?_, frame.trans (fun l a h => fr l a (by sep_omega h)), hz⟩
  rw [← h9, src]; exact pr.2.2.2.2.2.1

private theorem accumulate (s t : ArmState)
    (hp : WritePre text_program entry_scalar_multiply 8 224 s)
    (hy : mem_separate' (g 1 s) 32 (stack s 224) 224) (hr : t = run 253 s) :
    let p := stack s 224
    Entry text_program 0x12aac t ∧ g 31 t = p ∧ g 8 t = g 8 s ∧
    (∀ f, f ∉ scratch → r f t = r f s) ∧ Saved s t.mem ∧ Unchanged p 224 s t ∧
    low p t.mem + 2^256 * high p t.mem = arg s 0 * arg s 1 := by
  rw [show 253 = 13 + 240 by rfl, run_plus] at hr
  obtain ⟨pr, sp, out, left, init, regs, saved, frame⟩ := start s (run 13 s) hp rfl
  generalize run 13 s = v at pr sp out left init regs saved frame hr
  have hv : CheckSPAlignment v := by
    simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq]; rw [show r (.GPR 31#5) v = stack s 224 from sp]
    exact sp_aligned_sub hp.sp_aligned 224#64 (by decide)
  have rd := ready pr hv (n := 8) (by decide) rfl
  obtain ⟨he, st, _, fr, hz⟩ := rows kernels.1 (by decide) rd (by sep_omega hy) hr
  have ha := hp.x.hb
  rw [digits_split, digits_eight, init, left, digits_frame (n := 8) frame hy,
    digits_eight, show val zero = 0 by rfl, Nat.zero_add, Nat.mul_comm (val (load (g 1 s) s.mem))] at hz
  refine ⟨he, st.1.trans sp, st.2.1.trans out, fun f h => (st.2.2 f h).trans (regs f h), ?_,
    frame.trans fun l a hd => fr l a (by sep_omega hd), hz⟩
  rw [Saved, fr 16 _ (by sep_omega ha), fr 16 _ (by sep_omega ha)]
  exact saved

/-- The kernel has no data-dependent branches. The three loops take
240, 150 and 150 steps, including their final fall-through branches. -/
theorem scalar_multiply_correct (s t : ArmState)
    (hp : WritePre text_program entry_scalar_multiply 8 224 s)
    (hy : mem_separate' (g 1 s) 32 (stack s 224) 224)
    (hs : mem_separate' cnAddr 20 (stack s 224) 224)
    (hd : digits 5 cnAddr s.mem = C) (hr : t = run 671 s) :
    Returns s t ∧ low (g 8 s) t.mem = scMul (arg s 0) (arg s 1) ∧
    ∀ n a, mem_separate' a n (g 8 s) 32 → mem_separate' a n (stack s 224) 224 →
      Memory.read_bytes n a t.mem = Memory.read_bytes n a s.mem := by
  rw [show 671 = 253 + 170 + 168 + 80 by rfl, run_plus, run_plus, run_plus] at hr
  generalize ha : run 253 s = a at hr
  obtain ⟨ea, spa, oa, regs, saved, fa, product⟩ := accumulate s a hp hy ha.symm
  have leg := hp.x.hb
  have sep : mem_separate' cnAddr 20 (stack s 224) 192 := by sep_omega hs
  have da : digits 5 cnAddr a.mem = C := (digits_frame fa hs).trans hd
  generalize hb : run 170 a = b at hr
  obtain ⟨eb, sb, src, fb, firstVal⟩ := fold_result kernels.2.1 preps.1 rfl rfl (by decide)
    ea (spa.symm ▸ leg) (by rw [spa]; exact sep) da (by intro h; have := congrArg Pass.start h; contradiction) hb.symm
  rw [spa] at fb firstVal
  have spb := sb.1.trans spa
  generalize hc : run 168 b = c at hr
  obtain ⟨ec, sc, _, fc, secondVal⟩ := fold_result kernels.2.2 preps.2 rfl rfl (by decide)
    eb (by rw [spb]; exact leg) (by rw [spb]; exact sep) ((digits_frame fb sep).trans da) (fun _ => src) hc.symm
  rw [spb] at fc secondVal
  have spc := sc.1.trans spb
  have oc := (sb.trans sc).2.1.trans oa
  have keep (f : StateField) (hf : f ∉ scratch) : r f c = r f s :=
    ((sb.trans sc).2.2 f hf).trans (regs f hf)
  have fr := fb.trans fc
  obtain ⟨err, ret, pg, sp, h22, h21, h20, h19, rt, ft, loadOut⟩ :=
    tail c t ec (by rw [spc, oc]; exact hp.dest) hr
  have sv : Saved s c.mem := by
    rw [Saved, fr 16 _ (by sep_omega leg), fr 16 _ (by sep_omega leg)]; exact saved
  rw [spc, sv.1, extractLsb'_append_lo64] at h22
  rw [spc, sv.1, extractLsb'_append_hi64] at h21
  rw [spc, sv.2, extractLsb'_append_lo64] at h20
  rw [spc, sv.2, extractLsb'_append_hi64] at h19
  rw [spc, stack, show BitVec.ofNat 64 224 = 224#64 by rfl, BitVec.sub_add_cancel] at sp
  rw [oc] at ft; rw [oc, spc] at loadOut
  refine ⟨⟨err, ret.trans (keep _ (by decide)), pg.trans (ec.program.trans hp.program.symm), ?_⟩,
    ?_, fun n p hout hstack => (ft n p hout).trans ((fr n p (by sep_omega hstack)).trans (fa n p hstack))⟩
  · intro f hf
    by_cases h : f ∈ [StateField.GPR 19, .GPR 20, .GPR 21, .GPR 22, .GPR 31]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h' : f ∉ scratch := by simp only [scratch, List.mem_append, h, hf, _root_.or_self, not_false_eq_true]
    exact (rt f h').trans (keep f h')
  · simp only [low, high, BitVec.add_zero] at firstVal secondVal product
    rw [low, loadOut, scMul, scNorm, ← product]
    have hz := reduction _ _ _ _ _ _ (val_lt _) (val_lt _) (val_lt _) firstVal secondVal
    simpa only [load, BitVec.add_assoc, BitVec.reduceAdd] using hz

end SimplicityBin.Secp256k1ScalarMul
