import SimplicityBin.Secp256k1Calls
import SimplicityCore.Spec.Jets.Core

/-! # Linked Jacobian rescaling

Two temporaries hold c² and c³. The first four field calls share a child
frame below the temporaries. After restoring the incoming registers the
tail call reuses the caller's own frame for the final Z coordinate. -/

namespace SimplicityBin.Secp256k1Rescale

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.Secp256k1Curve SimplicityBin.SHA256

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {e s t : ArmState} {pc p q d : Addr}

structure Pre (e : ArmState) : Prop extends Entry text_program entry_r4s_gej_rescale e where
  sep : Memory.Region.pairwiseSeparate
    [(reg 0 e, 96), (reg 1 e, 32), (reg 2 e, 96), (stack e 192, 192),
     (text_base, text_size), (rodata_base, rodata_size)]

def changed := [StateField.GPR 19, .GPR 20, .GPR 21, .GPR 30, .GPR 31] ++ volatile

structure Live (e s : ArmState) (pc : Addr) : Prop where
  entry : Entry text_program pc s
  sp : reg 31 s = stack e 96
  out : reg 19 s = reg 2 e
  scale : reg 20 s = reg 1 e
  point : reg 21 s = reg 0 e
  regs : ∀ f, f ∉ changed → r f s = r f e

def Frame (s t : ArmState) (dst work : Addr) :=
  ∀ n p, mem_separate' p n dst 32 → mem_separate' p n work 96 →
    Memory.read_bytes n p t.mem = Memory.read_bytes n p s.mem

private theorem Frame.keep {work : Addr} (h : Frame s t d work)
    (hd : mem_separate' p 32 d 32) (hw : mem_separate' p 32 work 96) :
    word t.mem p = word s.mem p := sub_word hd.ha (h 32 p hd hw)

private theorem sp_eq (e : ArmState) : stack e 96 = stack e 192 + 96#64 := by unfold stack; bv_omega

private theorem start (s0 sf : ArmState) (hp : Pre s0) (h_run : sf = run 13 s0) :
    let a := stack s0 96
    r .PC sf = entry_r4s_fe_square ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 31 sf = a ∧ reg 19 sf = reg 2 s0 ∧ reg 20 sf = reg 1 s0 ∧ reg 21 sf = reg 0 s0 ∧
    reg 30 sf = 0x129b4#64 ∧ reg 0 sf = reg 1 s0 ∧ reg 1 sf = a ∧
    Memory.read_bytes 16 (a + 64#64) sf.mem = reg 21 s0 ++ reg 30 s0 ∧
    Memory.read_bytes 16 (a + 80#64) sf.mem = reg 19 s0 ++ reg 20 s0 ∧
    (∀ f, f ∉ changed → r f sf = r f s0) ∧
    ∀ n p, mem_separate' p n a 96 → Memory.read_bytes n p sf.mem = Memory.read_bytes n p s0.mem := by
  have hl : mem_legal' (stack s0 192) 192 := (hp.sep.get 0 3).hb
  have ha : mem_legal' (stack s0 96) 96 := by rw [sp_eq]; sep_omega hl
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp.toEntry
  simp only [reg, stack, read_pc, read_err, entry_r4s_gej_rescale,
    entry_r4s_fe_square, BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ha ⊢
  sym_n 13
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
  simp only [memory_rules] at *
  mem_simp [rdn_wr_disj ha, rdn_wr_disj_b ha, read_bytes_write_bytes_self, true_and]
  exact ⟨by sym_regs [changed, volatile], fun _ _ h => by
    mem_simp [rdn_wr_sep_a h, rdn_wr_sep_ab h, Nat.le_refl]⟩

def Site (pc : Addr) (x y dest : ArmState → Addr) :=
  ∀ s0 sf, Entry text_program pc s0 → sf = run 4 s0 →
    r .PC sf = entry_r4s_fe_multiply ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = pc + 16#64 ∧ reg 0 sf = x s0 ∧ reg 1 sf = y s0 ∧ reg 2 sf = dest s0 ∧
    sf.mem = s0.mem ∧ Calls.Preserve s0 sf

def offset32 (i : BitVec 5) (s : ArmState) := reg i s + 32#64

private theorem sites :
    Site 0x129b4 (reg 31) (reg 20) (offset32 31) ∧
    Site 0x129c4 (reg 21) (reg 31) (reg 19) ∧
    Site 0x129d4 (offset32 21) (offset32 31) (offset32 19) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro s0 sf hp h_run
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
    simp only [offset32, reg, read_pc, read_err, entry_r4s_fe_multiply, BitVec.ofNat_eq_ofNat,
      BitVec.reduceAdd, Calls.Preserve] at h_s0_pc h_s0_err ⊢
    sym_n 4
    sym_regs [volatile]

private theorem pop (s0 sf : ArmState) (hp : Entry text_program 0x129e4 s0)
    (h_run : sf = run 7 s0) :
    let a := reg 31 s0
    r .PC sf = entry_r4s_fe_multiply ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 0 sf = reg 21 s0 + 64#64 ∧ reg 1 sf = reg 20 s0 ∧ reg 2 sf = reg 19 s0 + 64#64 ∧
    reg 31 sf = a + 96#64 ∧
    reg 30 sf = extractLsb' 0 64 (Memory.read_bytes 16 (a + 64#64) s0.mem) ∧
    reg 21 sf = extractLsb' 64 64 (Memory.read_bytes 16 (a + 64#64) s0.mem) ∧
    reg 20 sf = extractLsb' 0 64 (Memory.read_bytes 16 (a + 80#64) s0.mem) ∧
    reg 19 sf = extractLsb' 64 64 (Memory.read_bytes 16 (a + 80#64) s0.mem) ∧
    sf.mem = s0.mem ∧ (∀ f, f ∉ changed → r f sf = r f s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  simp only [reg, read_pc, read_err, entry_r4s_fe_multiply, BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ⊢
  sym_n 7
  case h_s6_sp_aligned => exact sp_aligned_add h_s5_sp_aligned _ (by decide)
  sym_regs [changed, volatile]

private theorem Live.move {pc' : Addr} (h : Live e s pc) (ent : Entry text_program pc' t)
    (k : Calls.Preserve s t) : Live e t pc' := by
  refine ⟨ent, (k _ (by decide)).trans h.sp, (k _ (by decide)).trans h.out,
    (k _ (by decide)).trans h.scale, (k _ (by decide)).trans h.point, fun f hf => ?_⟩
  apply Eq.trans _ (h.regs f hf)
  apply k
  simp only [changed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
  grind

private theorem invoke (op : Op) (hs : Entry text_program op.pc s)
    (hx : reg 0 s = p) (hy : reg op.rhs s = q) (hd : reg op.out s = d)
    {work : Addr} (hw : stack s op.spill = work) (hn : op.spill = 96)
    (hp : mem_separate' p 32 work 96) (hq : mem_separate' q 32 work 96)
    (ho : mem_separate' d 32 work 96) (hr : t = run op.steps s) :
    Returns s t ∧ Frame s t d work ∧ word t.mem d = op.eval (word s.mem p) (word s.mem q) := by
  have pre : WritePre text_program op.pc op.out op.spill s :=
    ⟨hs, by rw [hw, hn, ← reg, hx]; exact hp, by rw [hw, hn, ← reg, hd]; exact ho.symm⟩
  obtain ⟨ret, frame, valOut⟩ := field op pre (by rw [hw, hn, hy]; exact hq) hr
  rw [hw, hn, hd] at frame
  change word t.mem (reg op.out s) = op.eval (word s.mem (reg 0 s)) (word s.mem (reg op.rhs s)) at valOut
  rw [hx, hy, hd] at valOut
  refine ⟨ret, fun n a ad aw => ?_, valOut⟩
  have h := frame n a (pairwiseSeparate_three ad aw ho)
  simp only [memory_rules] at h; exact h

private theorem Live.child (h : Live e s pc) : stack s 96 = stack e 192 := by
  change reg 31 s - 96#64 = _; rw [h.sp, sp_eq, BitVec.add_sub_cancel]

private theorem Live.mul {x y z : ArmState → Addr} (h : Live e s pc) (site : Site pc x y z)
    (hx : x s = p) (hy : y s = q) (hd : z s = d)
    (hp : mem_separate' p 32 (stack e 192) 96) (hq : mem_separate' q 32 (stack e 192) 96)
    (ho : mem_separate' d 32 (stack e 192) 96) (hr : t = run 408 s) :
    Live e t (pc + 16#64) ∧ Frame s t d (stack e 192) ∧
      word t.mem d = feMul (word s.mem p) (word s.mem q) := by
  rw [show 408 = 4 + 404 from rfl, run_plus] at hr
  generalize hu : run 4 s = u at hr
  obtain ⟨pc', err, pg, link, a, b, out, mem, k⟩ := site s u h.entry hu.symm
  have live := h.move (Calls.entry_of h.entry pc' err pg k) k
  obtain ⟨⟨ok, ret, prog, keep⟩, fr, valOut⟩ :=
    invoke .mul live.entry (a.trans hx) (b.trans hy) (out.trans hd) live.child rfl hp hq ho hr
  rw [mem] at valOut
  exact ⟨live.move ⟨ret.trans link, prog.trans live.entry.program,
      sp_aligned_of_sp (keep _ (by decide)) live.entry.sp_aligned, ok⟩
      (fun f hf => keep f fun h' => hf (.tail _ h')),
    fun n l a b => by rw [fr n l a b, mem], valOut⟩

def Outside (e s : ArmState) :=
  ∀ n p, mem_separate' p n (reg 2 e) 96 → mem_separate' p n (stack e 192) 192 →
    Memory.read_bytes n p s.mem = Memory.read_bytes n p e.mem

private theorem tail (hp : Pre e) (h : Live e s 0x129e4)
    (lo : Memory.read_bytes 16 (stack e 96 + 64#64) s.mem = reg 21 e ++ reg 30 e)
    (hi : Memory.read_bytes 16 (stack e 96 + 80#64) s.mem = reg 19 e ++ reg 20 e)
    (fr : Outside e s) (hr : t = run 411 s) :
    Returns e t ∧ Outside e t ∧
    word t.mem (reg 2 e) = word s.mem (reg 2 e) ∧
    word t.mem (reg 2 e + 32#64) = word s.mem (reg 2 e + 32#64) ∧
    word t.mem (reg 2 e + 64#64) = feMul (input e).2 (arg e 1) := by
  rw [show 411 = 7 + 404 from rfl, run_plus] at hr
  generalize hu : run 7 s = u at hr
  obtain ⟨pc', err, pg, x, y, dest, sp, lr, r21, r20, r19, mem, regs⟩ := pop s u h.entry hu.symm
  rw [h.sp, lo, extractLsb'_append_lo64] at lr
  rw [h.sp, lo, extractLsb'_append_hi64] at r21
  rw [h.sp, hi, extractLsb'_append_lo64] at r20
  rw [h.sp, hi, extractLsb'_append_hi64] at r19
  rw [h.point] at x; rw [h.scale] at y; rw [h.out] at dest
  rw [h.sp, stack, show BitVec.ofNat 64 96 = 96#64 from rfl, BitVec.sub_add_cancel] at sp
  have xs : mem_separate' (reg 0 e) 96 (stack e 192) 192 := hp.sep.get 0 3
  have ys : mem_separate' (reg 1 e) 32 (stack e 192) 192 := hp.sep.get 1 3
  have os : mem_separate' (reg 2 e) 96 (stack e 192) 192 := hp.sep.get 2 3
  have xo : mem_separate' (reg 0 e) 96 (reg 2 e) 96 := hp.sep.get 0 2
  have leg := os.ha
  have ent : Entry text_program entry_r4s_fe_multiply u :=
    ⟨pc', pg.trans h.entry.program, sp_aligned_of_sp sp hp.sp_aligned, err⟩
  obtain ⟨⟨ok, ret, prog, keep⟩, ft, z⟩ := invoke .mul ent x y dest
    (show stack u 96 = stack e 96 by unfold stack; rw [← reg, sp]) rfl
    (by rw [sp_eq]; sep_omega xs) (by rw [sp_eq]; sep_omega ys) (by rw [sp_eq]; sep_omega os) hr
  rw [mem, sub_word (p := reg 0 e + 64#64) (by sep_omega xs)
      (fr _ _ (by sep_omega xo) (by sep_omega xs)), sub_word ys.ha (fr _ _ (hp.sep.get 1 2) ys)] at z
  have k : ∀ f, f ∉ volatile → r f t = r f e := by
    intro f hf; rw [keep _ hf]
    by_cases h' : f ∈ [StateField.GPR 19, .GPR 20, .GPR 21, .GPR 30, .GPR 31]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hh : f ∉ changed := by simp only [changed, List.mem_append, h', hf, _root_.or_self, not_false_eq_true]
    exact (regs f hh).trans (h.regs f hh)
  refine ⟨⟨ok, ret.trans lr, prog.trans (pg.trans (h.entry.program.trans hp.program.symm)), k⟩,
    fun n p ho hs => ?_, ?_, ?_, z⟩
  · rw [ft n p (by sep_omega ho) (by rw [sp_eq]; sep_omega hs), mem, fr n p ho hs]
  · rw [ft.keep (by sep_omega leg) (by rw [sp_eq]; sep_omega os), mem]
  · rw [ft.keep (by sep_omega leg) (by rw [sp_eq]; sep_omega os), mem]

private theorem scale (a : Gej) (c : Nat) :
    Secp.gejRescale (normGej a) (feNorm c) =
      ((feMul a.1.1 (feSqr c), feMul a.1.2 (Secp.cube c)), feMul a.2 c) := by
  have h1 : ∀ x, feMul x 1 = feNorm x := by intro x; rw [feMul, Nat.mul_one]
  have hs : feSqr (feNorm c) = feSqr c := sq_norm _
  have hc : Secp.cube (feNorm c) = Secp.cube c := by rw [Secp.cube, hs, mul_norm_right]; rfl
  simp only [Secp.gejRescale, Secp.scaleXY, normGej, normGe, mul_norm_left, mul_norm_right, hs, hc]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    rw [← hs, ← hc, h, show feSqr 1 = 1 from rfl, show Secp.cube 1 = 1 from rfl, h1, h1]
  · rfl

private theorem coordinates (e t : ArmState) (hp : Pre e) (hr : t = run 2052 e) :
    Returns e t ∧ Outside e t ∧
    point (reg 2 e) t.mem = Secp.gejRescale (normGej (input e)) (feNorm (arg e 1)) := by
  rw [show 2052 = 13 + 404 + 408 + 408 + 408 + 411 from rfl,
    run_plus, run_plus, run_plus, run_plus, run_plus] at hr
  generalize ha : run 13 e = a at hr
  generalize hb : run 404 a = b at hr
  generalize hc : run 408 b = c at hr
  generalize hd : run 408 c = d at hr
  generalize hf : run 408 d = f at hr
  obtain ⟨pc', err, pg, sp, out, sc, pt, link, x, dst, lo, hi, regs, fa⟩ := start e a hp ha.symm
  have align : CheckSPAlignment a := by
    simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq]; rw [show r (.GPR 31#5) a = stack e 96 from sp]
    exact sp_aligned_sub hp.sp_aligned 96#64 (by decide)
  have aLive : Live e a entry_r4s_fe_square := ⟨⟨pc', pg.trans hp.program, align, err⟩, sp, out, sc, pt, regs⟩
  have xs : mem_separate' (reg 0 e) 96 (stack e 192) 192 := hp.sep.get 0 3
  have ys : mem_separate' (reg 1 e) 32 (stack e 192) 192 := hp.sep.get 1 3
  have os : mem_separate' (reg 2 e) 96 (stack e 192) 192 := hp.sep.get 2 3
  have xo : mem_separate' (reg 0 e) 96 (reg 2 e) 96 := hp.sep.get 0 2
  have leg := xs.hb
  have sq : mem_separate' (stack e 96) 32 (stack e 192) 96 := by rw [sp_eq]; sep_omega leg
  have cu : mem_separate' (stack e 96 + 32#64) 32 (stack e 192) 96 := by rw [sp_eq]; sep_omega leg
  have scaleMem : mem_separate' (reg 1 e) 32 (stack e 192) 96 := by sep_omega ys
  obtain ⟨⟨ok, ret, prog, keep⟩, fb, v2⟩ := invoke .sq aLive.entry x x dst aLive.child rfl
    scaleMem scaleMem sq hb.symm
  have bLive : Live e b 0x129b4 :=
    aLive.move ⟨ret.trans link, prog.trans aLive.entry.program, sp_aligned_of_sp (keep _ (by decide)) align, ok⟩
      (fun f hf => keep f fun h' => hf (.tail _ h'))
  obtain ⟨cLive, fc, v3⟩ := bLive.mul sites.1 bLive.sp bLive.scale
    (congrArg (· + 32#64) bLive.sp) sq scaleMem cu hc.symm
  obtain ⟨dLive, fd, vx⟩ := cLive.mul sites.2.1 cLive.point cLive.sp cLive.out
    (by sep_omega xs) sq (by sep_omega os) hd.symm
  obtain ⟨fLive, ff, vy⟩ := dLive.mul sites.2.2 (congrArg (· + 32#64) dLive.point)
    (congrArg (· + 32#64) dLive.sp) (congrArg (· + 32#64) dLive.out)
    (by sep_omega xs) cu (by sep_omega os) hf.symm
  have unchanged (n p) (hs : mem_separate' p n (stack e 192) 96)
      (h2 : mem_separate' p n (stack e 96) 32) (h3 : mem_separate' p n (stack e 96 + 32#64) 32)
      (ho : mem_separate' p n (reg 2 e) 96) :
      Memory.read_bytes n p f.mem = Memory.read_bytes n p a.mem := by
    rw [ff n p (by sep_omega ho) hs, fd n p (by sep_omega ho) hs, fc n p h3 hs, fb n p h2 hs]
  have saved (i : Addr) (h : 64 ≤ i.toNat) (h' : i.toNat + 16 ≤ 96) :
      Memory.read_bytes 16 (stack e 96 + i) f.mem = Memory.read_bytes 16 (stack e 96 + i) a.mem := by
    apply unchanged <;> rw [sp_eq] <;> sep_omega os
  have fr : Outside e f := by
    intro n p ho hs
    rw [unchanged n p (by sep_omega hs) (by rw [sp_eq]; sep_omega hs)
      (by rw [sp_eq]; sep_omega hs) ho, fa n p (by rw [sp_eq]; sep_omega hs)]
  obtain ⟨rt, ft, lx, ly, lz⟩ := tail hp fLive
    ((saved 64#64 (by decide) (by decide)).trans lo) ((saved 80#64 (by decide) (by decide)).trans hi) fr hr
  have inputMem {p : Addr} (hs : mem_separate' p 32 (stack e 192) 192) :
      word c.mem p = word e.mem p := by
    rw [fc.keep (by rw [sp_eq]; sep_omega hs) (by sep_omega hs),
      fb.keep (by rw [sp_eq]; sep_omega hs) (by sep_omega hs)]
    exact sub_word hs.ha (fa _ _ (by rw [sp_eq]; sep_omega hs))
  have va : word a.mem (reg 1 e) = arg e 1 := sub_word ys.ha (fa _ _ (by rw [sp_eq]; sep_omega ys))
  change word b.mem (stack e 96) = feSqr (word a.mem (reg 1 e)) at v2
  rw [va] at v2
  rw [v2, fb.keep (by rw [sp_eq]; sep_omega ys) scaleMem, va] at v3
  rw [inputMem (p := reg 0 e) (by sep_omega xs), fc.keep (by rw [sp_eq]; sep_omega leg) sq, v2] at vx
  rw [fd.keep (by sep_omega xo) (by sep_omega xs), inputMem (p := reg 0 e + 32#64) (by sep_omega xs),
    fd.keep (by rw [sp_eq]; sep_omega os) cu, v3] at vy
  have ol := os.ha
  rw [ff.keep (by sep_omega ol) (by sep_omega os), vx] at lx
  rw [vy] at ly
  refine ⟨rt, ft, ?_⟩
  rw [scale, point, affine, lx, ly, lz]; rfl

theorem r4s_gej_rescale_correct (e t : ArmState) (hp : Pre e) (hr : t = run 2052 e) :
    Returns e t ∧ MEM_UNCHANGED_EXCEPT [(reg 2 e, 96), (stack e 192, 192)] (t,e) ∧
    read_mem_bytes text_size text_base t = read_mem_bytes text_size text_base e ∧
    read_mem_bytes rodata_size rodata_base t = read_mem_bytes rodata_size rodata_base e ∧
    read_mem_bytes 96 (reg 0 e) t = read_mem_bytes 96 (reg 0 e) e ∧
    read_mem_bytes 32 (reg 1 e) t = read_mem_bytes 32 (reg 1 e) e ∧
    point (reg 2 e) t.mem = Secp.gejRescale (normGej (input e)) (feNorm (arg e 1)) ∧
    CoreJet.eval (.curve .gejRescale) (CurveJet.putGej (input e), SecpJet.write (arg e 1)) =
      some (CurveJet.putGej (point (reg 2 e) t.mem)) := by
  obtain ⟨ret, frame, v⟩ := coordinates e t hp hr
  have same (n p) (ho : mem_separate' p n (reg 2 e) 96) (hs : mem_separate' p n (stack e 192) 192) :
      read_mem_bytes n p t = read_mem_bytes n p e := by simp only [memory_rules]; exact frame n p ho hs
  exact ⟨ret, fun n p h => same n p (h.get 0 1) (h.get 0 2),
    same _ _ (hp.sep.get 4 2) (hp.sep.get 4 3), same _ _ (hp.sep.get 5 2) (hp.sep.get 5 3),
    same _ _ (hp.sep.get 0 2) (hp.sep.get 0 3), same _ _ (hp.sep.get 1 2) (hp.sep.get 1 3), v,
    by simp only [CoreJet.eval, CurveJet.eval, decode_gej, CurveJet.field, read_arg, v]⟩

theorem r4s_gej_rescale_pre_satisfiable (x y z c : Limbs) :
    ∃ e, Pre e ∧ Coordinates e x y z ∧ load (reg 1 e) e.mem = c := by
  obtain ⟨e, he, h0, h1, h2, _, hsp, hm⟩ :=
    args_witness text_program entry_r4s_gej_rescale 0x30000#64 0x40000#64 0x50000#64 0#64
      (store 0x40000#64 c (put 0x30000#64 x y z rodataMem))
  refine ⟨e, ⟨he, ?_⟩, ?_, ?_⟩
  · simp only [reg, stack, h0, h1, h2, hsp, Memory.Region.pairwiseSeparate, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Memory.Region.separate]
    simp; decide
  · simp only [memory_rules] at hm
    simp only [Coordinates, reg, h0, load, hm]
    have coords := put_loads (p := 0x30000#64) (by decide) x y z rodataMem
    change load 0x30000#64 (store _ _ _) = x ∧ load (0x30000#64 + 32#64) (store _ _ _) = y ∧
      load (0x30000#64 + 64#64) (store _ _ _) = z
    rw [load_other (by decide), load_other (by decide), load_other (by decide)]
    exact coords
  · simp only [memory_rules] at hm
    simp only [reg, h1, load, hm]
    exact load_stores (a := 0x40000#64) (by decide) (put 0x30000#64 x y z rodataMem) c.a c.b c.c c.d c.e c.f c.g c.h

end SimplicityBin.Secp256k1Rescale
