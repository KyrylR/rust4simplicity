import SimplicityBin.Secp256k1ScalarKernel

/-! # Linked scalar multiplication, squaring and endomorphisms

The binary adapter copies both inputs into argument slots and returns the kernel's indirect result.
The three unary adapters tail-call a multiplier with a repeated pointer or a constant from the linked image. -/

namespace SimplicityBin.Secp256k1ScalarMul

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.SHA256

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def saves := [StateField.GPR 19, .GPR 30, .GPR 31] ++ volatile

private theorem marshal (s0 sf : ArmState) (hp : Entry text_program entry_r4s_scalar_multiply s0)
    (hx : mem_separate' (g 0 s0) 32 (stack s0 112) 112)
    (hy : mem_separate' (g 1 s0) 32 (stack s0 112) 112)
    (h_run : sf = run 23 s0) :
    let a := stack s0 112
    r .PC sf = entry_scalar_multiply ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    g 31 sf = a ∧ g 8 sf = a ∧ g 0 sf = a + 32#64 ∧ g 1 sf = a + 64#64 ∧
    g 19 sf = g 2 s0 ∧ g 30 sf = 0x12938#64 ∧
    load (a + 32#64) sf.mem = load (g 0 s0) s0.mem ∧ load (a + 64#64) sf.mem = load (g 1 s0) s0.mem ∧
    Memory.read_bytes 16 (a + 96#64) sf.mem = g 19 s0 ++ g 30 s0 ∧
    (∀ f, f ∉ saves → r f sf = r f s0) ∧ Unchanged a 112 s0 sf := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  simp only [g, stack, Unchanged, read_pc, read_err, entry_r4s_scalar_multiply, entry_scalar_multiply,
    BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err hx hy ⊢
  have ha := hx.hb

  sym_n 23
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)

  simp only [memory_rules] at *
  mem_simp [load, rdn_wr_sep hx, rdn_wr_sep_a hx, rdn_wr_sep hy, rdn_wr_sep_a hy,
    BitVec.add_assoc, BitVec.reduceAdd, ldp_lo hx.ha, ldp_lo_a hx.ha, ldp_hi hx.ha, ldp_hi_a hx.ha,
    ldp_lo hy.ha, ldp_lo_a hy.ha, ldp_hi hy.ha, ldp_hi_a hy.ha, rdn_wr_disj ha, rd4_wr8_lo ha,
    rd4_wr8_hi ha, read_bytes_write_bytes_self, true_and]
  exact ⟨by sym_regs [saves, volatile], fun _ _ hd => by mem_simp [rdn_wr_sep_a hd, Nat.le_refl]⟩

private theorem unmarshal (s0 sf : ArmState) (hp : Entry text_program 0x12938 s0)
    (ho : mem_separate' (g 31 s0) 112 (g 19 s0) 32) (h_run : sf = run 11 s0) :
    let a := g 31 s0
    r .ERR sf = .None ∧ r .PC sf = g 30 sf ∧ sf.program = s0.program ∧ g 31 sf = a + 112#64 ∧
    g 30 sf = extractLsb' 0 64 (Memory.read_bytes 16 (a + 96#64) s0.mem) ∧
    g 19 sf = extractLsb' 64 64 (Memory.read_bytes 16 (a + 96#64) s0.mem) ∧
    (∀ f, f ∉ saves → r f sf = r f s0) ∧ Unchanged (g 19 s0) 32 s0 sf ∧
    load (g 19 s0) sf.mem = load a s0.mem := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  simp only [g, Unchanged, read_pc, read_err, BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ho ⊢

  sym_n 11
  case h_s10_sp_aligned => exact sp_aligned_add h_s9_sp_aligned _ (by decide)

  simp only [memory_rules] at *
  mem_simp [rdn_wr_sep ho, rdn_wr_sep_b ho, load_stores ho.hb, ldp_lo ho.ha,
    ldp_hi ho.ha, ldp_lo_a ho.ha, ldp_hi_a ho.ha, BitVec.reduceAdd, true_and]
  exact ⟨by sym_regs [saves, volatile], fun _ _ hd => by
    mem_simp [rdn_wr_sep_a hd, rdn_wr_sep_ab hd, Nat.le_refl], rfl⟩

def limbs (x : Hash256) : Limbs := ⟨x.w0, x.w1, x.w2, x.w3, x.w4, x.w5, x.w6, x.w7⟩

private theorem literal {s : ArmState} (h : RodataLoaded s) (o : Nat) (ho : o + 32 ≤ rodata_size) :
    load (rodata_base + BitVec.ofNat 64 o) s.mem = limbs (rodataHash o) := by
  rw [← rodata_state_at s h o ho]
  simp only [state_at, memory_rules]
  rfl

private theorem loaded {s : ArmState} (h : RodataLoaded s) :
    load cnAddr s.mem = CN ∧ low beta s.mem = secpBeta ∧ low lambda s.mem = secpLambda := by
  refine ⟨(literal h 640 (by decide)).trans ?_, (congrArg val (literal h 576 (by decide))).trans ?_,
    (congrArg val (literal h 608 (by decide))).trans ?_⟩
  · simp only [limbs, CN, Limbs.mk.injEq]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem r4s_scalar_multiply_correct (s t : ArmState)
    (hp : WritePre text_program entry_r4s_scalar_multiply 2 336 s)
    (he : Exclusive s 2 336) (hi : RodataLoaded s) (hr : t = run 705 s) :
    WordResult s t 2 336 (scMul (arg s 0) (arg s 1))
      (SecpJet.eval .scalarMultiply (SecpJet.write (arg s 0), SecpJet.write (arg s 1))) ∧
    Preserved s t 2 := by
  rw [show 705 = 23 + 671 + 11 by rfl, run_plus, run_plus] at hr
  generalize ha : run 23 s = a at hr
  generalize hb : run 671 a = b at hr
  have localAddr : stack s 112 = stack s 336 + 224#64 := by
    unfold stack
    bv_omega
  have locals {p : A} {n : Nat} (h : mem_separate' p n (stack s 336) 336) :
      mem_separate' p n (stack s 112) 112 := by
    rw [localAddr]
    sep_omega h

  obtain ⟨pc, err, pg, sp, out, x, y, dest, lr, lx, ly, saved, regs, fa⟩ :=
    marshal s a hp.toEntry (locals hp.x) (locals (he.y rfl).2) ha.symm
  have align := stack_aligned sp hp.sp_aligned
  have stackEq : stack a 224 = stack s 336 := by
    change g 31 a - 224#64 = _
    rw [sp, localAddr, BitVec.add_sub_cancel]
  have leg := hp.x.hb

  have pre : WritePre text_program entry_scalar_multiply 8 224 a := by
    refine ⟨⟨pc, pg.trans hp.program, align, err⟩, ?_, ?_⟩
    · rw [stackEq, ← g, x, localAddr]
      sep_omega leg
    · rw [stackEq, ← g, out, localAddr]
      sep_omega leg
  have hc := mem_separate'_of_mem_separate'_of_mem_subset' he.rodataStack
    (show mem_subset' cnAddr 20 rodata_base rodata_size by decide)
  have lit : digits 5 cnAddr s.mem = C := by
    have h := (loaded hi).1
    simp only [load, CN, Limbs.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4, _⟩ := h
    simp only [digits, BitVec.add_assoc, BitVec.reduceAdd, h0, h1, h2, h3, h4]
    rfl

  obtain ⟨⟨ok, ret, pg', keep⟩, hv, fb⟩ := scalar_multiply_correct a b pre
    (by
      rw [stackEq, y, localAddr]
      sep_omega leg)
    (by
      rw [stackEq]
      sep_omega hc)
    ((digits_frame fa (locals hc)).trans lit) hb.symm

  have sp' : g 31 b = stack s 112 := (keep _ (by decide)).trans sp
  have dst : g 19 b = g 2 s := (keep _ (by decide)).trans dest
  obtain ⟨et, rt, pt, st, r30, r19, kt, ft, ht⟩ := unmarshal b t
    ⟨ret.trans lr, pg'.trans (pg.trans hp.program), sp_aligned_of_sp (keep _ (by decide)) align, ok⟩
    (by
      rw [sp', dst]
      exact (locals hp.dest.symm).symm) hr

  rw [stackEq, out] at fb
  have sv : Memory.read_bytes 16 (stack s 112 + 96#64) b.mem = g 19 s ++ g 30 s := by
    refine (fb _ _ ?_ ?_).trans saved
    all_goals
      rw [localAddr]
      sep_omega leg
  simp only [sp', sv, extractLsb'_append_lo64, extractLsb'_append_hi64] at r30 r19
  rw [sp', stack, show BitVec.ofNat 64 112 = 112#64 from rfl, BitVec.sub_add_cancel] at st
  rw [dst] at ft
  rw [dst, sp'] at ht
  change val (load (g 8 a) b.mem) = scMul (val (load (g 0 a) a.mem)) (val (load (g 1 a) a.mem)) at hv
  rw [out, x, y, lx, ly] at hv

  have hrtn : Returns s t := by
    refine ⟨et, rt.trans r30, pt.trans (pg'.trans pg), ?_⟩
    close_saved_regs volatile [.GPR 19, .GPR 30, .GPR 31] via [kt, keep, regs]
  have hf : MEM_UNCHANGED_EXCEPT [(g 2 s, 32), (stack s 336, 336)] (t,s) := by
    intro n p h
    simp only [memory_rules]
    have hs : mem_separate' p n (stack s 336) 336 := h.get 0 2
    have l : mem_separate' p n (stack s 112) 112 := locals hs
    exact (ft n p (h.get 0 1)).trans ((fb n p (by sep_omega l) (by sep_omega hs)).trans (fa n p l))
  have hw := word_result (s := s) (sf := t) (out := 2) (n := 336) (z := load (stack s 112) b.mem)
    (jet := SecpJet.eval .scalarMultiply (SecpJet.write (arg s 0), SecpJet.write (arg s 1)))
    (expected := scMul (arg s 0) (arg s 1)) ⟨hrtn, ht, hf⟩ hv (by simp only [SecpJet.eval, read_arg])
  exact ⟨hw, hw.preserved hp he⟩

def Adapter (pc target : A) (n : Nat) (y : ArmState → A) : Prop :=
  ∀ s0 sf, Entry text_program pc s0 → sf = run n s0 →
    r .PC sf = target ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    g 0 sf = g 0 s0 ∧ g 1 sf = y s0 ∧ g 2 sf = g 1 s0 ∧
    sf.mem = s0.mem ∧ (∀ f, f ∉ volatile → r f sf = r f s0)

private theorem adapters :
    Adapter entry_r4s_fe_multiply_beta entry_r4s_fe_multiply 4 (fun _ => beta) ∧
    Adapter entry_r4s_scalar_square entry_r4s_scalar_multiply 3 (g 0) ∧
    Adapter entry_r4s_scalar_multiply_lambda entry_r4s_scalar_multiply 4 (fun _ => lambda) := by
  refine ⟨?betaCall, ?square, ?lambdaCall⟩
  all_goals
    intro s0 sf hp h_run
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
    simp only [g, read_pc, read_err, entry_r4s_fe_multiply_beta, entry_r4s_fe_multiply,
      entry_r4s_scalar_square, entry_r4s_scalar_multiply_lambda, entry_r4s_scalar_multiply,
      beta, lambda, BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ⊢

  case' betaCall => sym_n 4
  case' square => sym_n 3
  case' lambdaCall => sym_n 4

  all_goals sym_regs [volatile]

private theorem unary {pc target : A} {n depth steps : Nat} {y : ArmState → A}
    {s t : ArmState} {op : Nat → Nat → Nat} {jet : (Ty.word 8).Sem} {callJet : ArmState → (Ty.word 8).Sem}
    (ad : Adapter pc target n y) (hp : WritePre text_program pc 1 depth s)
    (he : Exclusive s 1 depth) (hi : RodataLoaded s)
    (hy : mem_separate' (y s) 32 (g 1 s) 32 ∧ mem_separate' (y s) 32 (stack s depth) depth)
    (call : ∀ a, WritePre text_program target 2 depth a → Exclusive a 2 depth → RodataLoaded a →
      t = run steps a → WordResult a t 2 depth (op (arg a 0) (arg a 1)) (callJet a))
    (hj : SecpJet.write (op (arg s 0) (low (y s) s.mem)) = jet)
    (hr : t = run (n + steps) s) :
    WordResult s t 1 depth (op (arg s 0) (low (y s) s.mem)) jet ∧ Preserved s t 1 := by
  rw [run_plus] at hr
  generalize ha : run n s = a at hr
  obtain ⟨pc', err, pg, x, y', dest, mem, regs⟩ := ad s a hp.toEntry ha.symm
  simp only [g] at x y' dest
  have sp : stack a depth = stack s depth := by
    unfold stack
    rw [regs _ (by decide)]

  have pre : WritePre text_program target 2 depth a :=
    ⟨⟨pc', pg.trans hp.program, sp_aligned_of_sp (regs _ (by decide)) hp.sp_aligned, err⟩,
      x.symm ▸ sp.symm ▸ hp.x, dest.symm ▸ sp.symm ▸ hp.dest⟩
  have ex : Exclusive a 2 depth :=
    ⟨dest.symm ▸ he.text, sp.symm ▸ he.textStack, dest.symm ▸ he.rodata, sp.symm ▸ he.rodataStack,
      x.symm ▸ dest.symm ▸ he.x, fun _ => y'.symm ▸ dest.symm ▸ sp.symm ▸ hy⟩
  have image : RodataLoaded a := fun i h => (read_mem_bytes_of_mem_eq mem _ _).trans (hi i h)

  obtain ⟨⟨ok, ret, prog, rt⟩, frame, valOut, _⟩ := call a pre ex image hr
  simp only [arg, dest, x, y', mem] at valOut
  rw [dest, sp] at frame

  have hw : WordResult s t 1 depth (op (arg s 0) (low (y s) s.mem)) jet :=
    ⟨⟨ok, ret.trans (regs _ (by decide)), prog.trans pg, fun f h => (rt f h).trans (regs f h)⟩,
      fun k p h => (frame k p h).trans (read_mem_bytes_of_mem_eq mem k p), valOut,
      (congrArg SecpJet.write valOut).trans hj⟩
  exact ⟨hw, hw.preserved hp he⟩

private theorem constant {depth : Nat} {s : ArmState} (he : Exclusive s 1 depth)
    (p : A) (hp : mem_subset' p 32 rodata_base rodata_size) :
    mem_separate' p 32 (g 1 s) 32 ∧ mem_separate' p 32 (stack s depth) depth :=
  ⟨mem_separate'_of_mem_separate'_of_mem_subset' he.rodata hp,
   mem_separate'_of_mem_separate'_of_mem_subset' he.rodataStack hp⟩

theorem r4s_fe_multiply_beta_correct (s t : ArmState)
    (hp : WritePre text_program entry_r4s_fe_multiply_beta 1 96 s)
    (he : Exclusive s 1 96) (hi : RodataLoaded s) (hr : t = run 408 s) :
    WordResult s t 1 96 (feMulBeta (arg s 0)) (SecpJet.eval .feMultiplyBeta (SecpJet.write (arg s 0))) ∧
    Preserved s t 1 := by
  rw [feMulBeta, ← (loaded hi).2.1]
  refine unary (steps := 404) (op := feMul) (y := fun _ => beta)
    (jet := SecpJet.eval .feMultiplyBeta (SecpJet.write (arg s 0))) adapters.1 hp he hi
    (constant he beta (by decide)) (fun a p ex _ r => (Secp256k1Mul.r4s_fe_multiply_correct a t p ex r).1) ?_ hr
  simp only [SecpJet.eval, read_arg, feMulBeta, (loaded hi).2.1]

theorem r4s_scalar_square_correct (s t : ArmState)
    (hp : WritePre text_program entry_r4s_scalar_square 1 336 s)
    (he : Exclusive s 1 336) (hi : RodataLoaded s) (hr : t = run 708 s) :
    WordResult s t 1 336 (scSqr (arg s 0)) (SecpJet.eval .scalarSquare (SecpJet.write (arg s 0))) ∧
    Preserved s t 1 := by
  refine unary (steps := 705) (op := scMul) adapters.2.1 hp he hi ⟨he.x, hp.x⟩
    (fun a p ex h r => (r4s_scalar_multiply_correct a t p ex h r).1) ?_ hr
  simp only [SecpJet.eval, read_arg]
  rfl

theorem r4s_scalar_multiply_lambda_correct (s t : ArmState)
    (hp : WritePre text_program entry_r4s_scalar_multiply_lambda 1 336 s)
    (he : Exclusive s 1 336) (hi : RodataLoaded s) (hr : t = run 709 s) :
    WordResult s t 1 336 (scMulLambda (arg s 0)) (SecpJet.eval .scalarMultiplyLambda (SecpJet.write (arg s 0))) ∧
    Preserved s t 1 := by
  rw [scMulLambda, ← (loaded hi).2.2]
  refine unary (steps := 705) (op := scMul) (y := fun _ => lambda)
    (jet := SecpJet.eval .scalarMultiplyLambda (SecpJet.write (arg s 0))) adapters.2.2 hp he hi
    (constant he lambda (by decide)) (fun a p ex h r => (r4s_scalar_multiply_correct a t p ex h r).1) ?_ hr
  simp only [SecpJet.eval, read_arg, scMulLambda, (loaded hi).2.2]

private theorem image {s : ArmState}
    (h : read_mem_bytes rodata_size rodata_base s = Memory.read_bytes rodata_size rodata_base rodataMem) :
    RodataLoaded s := by
  refine rodataLoaded_of_mem fun i hi => ?_
  have hs : mem_subset' (rodata_base + BitVec.ofNat 64 i) 1 rodata_base rodata_size := by
    simp only [mem_subset'.iff_omega, rodata_base, rodata_size, toNat_add, toNat_ofNat] at hi ⊢
    omega
  simp only [memory_rules] at h ⊢
  simpa only [Memory.read_bytes_one_eq] using (Memory.read_bytes_eq_extractLsBytes_sub_of_mem_subset' h hs).trans
    (Memory.read_bytes_eq_extractLsBytes_sub_of_mem_subset' rfl hs).symm

private theorem witness (pc : A) (n : Nat) (hn : n ≤ 65536) (x : Limbs) :
    ∃ s, WritePre text_program pc 1 n s ∧ Exclusive s 1 n ∧ RodataLoaded s ∧ load (g 0 s) s.mem = x := by
  obtain ⟨s, hp, he, _, _, hx, _, _, hi⟩ := exclusive_pre_satisfiable _ _ n hn rodataMem x x
  exact ⟨s, hp, he, image hi, hx⟩

theorem r4s_scalar_multiply_pre_satisfiable (x y : Limbs) :
    ∃ s, WritePre text_program entry_r4s_scalar_multiply 2 336 s ∧ Exclusive s 2 336 ∧ RodataLoaded s ∧
      load (g 0 s) s.mem = x ∧ load (g 1 s) s.mem = y := by
  obtain ⟨s, _, _, hp, he, hx, hy, _, hi⟩ := exclusive_pre_satisfiable _ _ 336 (by decide) rodataMem x y
  exact ⟨s, hp, he, image hi, hx, hy⟩

specialize_theorem r4s_fe_multiply_beta_pre_satisfiable := witness entry_r4s_fe_multiply_beta 96 (by decide)
specialize_theorem r4s_scalar_square_pre_satisfiable := witness entry_r4s_scalar_square 336 (by decide)
specialize_theorem r4s_scalar_multiply_lambda_pre_satisfiable :=
  witness entry_r4s_scalar_multiply_lambda 336 (by decide)

end SimplicityBin.Secp256k1ScalarMul
