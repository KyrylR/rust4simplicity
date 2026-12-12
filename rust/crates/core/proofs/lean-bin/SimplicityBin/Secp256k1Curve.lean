import SimplicityBin.Secp256k1Calls
import SimplicityCore.Spec.Jets.Core

/-! # Linked secp256k1 curve jets

Each point is a contiguous array of two or three little-endian field buffers. Call sites prove
argument addresses, link, and destination zeroing from the linked instructions, and field contracts
set a single slot of the caller's memory invariant while preserving the rest. -/

namespace SimplicityBin.Secp256k1Curve

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.SHA256

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

inductive Area | src | dst | work | ro | code deriving DecidableEq

def size (c : Caller) : Area → Nat
  | .src => c.layout.left | .dst => c.layout.out
  | .work => c.depth | .ro => rodata_size | .code => text_size

def base (c : Caller) (e : ArmState) : Area → Addr
  | .src => reg 0 e | .dst => reg 1 e | .work => stack e c.depth | .ro => rodata_base | .code => text_base

structure Pre (c : Caller) (e : ArmState) : Prop extends Entry text_program c.pc e where
  image : RodataLoaded e
  legal : ∀ a, mem_legal' (base c e a) (size c a)
  sep : ∀ a b, a ≠ b → 0 < size c a → 0 < size c b →
    mem_separate' (base c e a) (size c a) (base c e b) (size c b)

variable {c : Caller} {e s t : ArmState}

def Outside (c : Caller) (e : ArmState) (p : Addr) (n : Nat) :=
  mem_separate' p n (stack e c.depth) c.depth ∧ (c ≠ .curve → mem_separate' p n (reg 1 e) 96)

def Frame (c : Caller) (e s : ArmState) :=
  ∀ n p, Outside c e p n → Memory.read_bytes n p s.mem = Memory.read_bytes n p e.mem

structure Post (c : Caller) (e s : ArmState) : Prop where
  returns : Returns e s
  frame : Frame c e s
  text : read_mem_bytes text_size text_base s = read_mem_bytes text_size text_base e
  rodata : read_mem_bytes rodata_size rodata_base s = read_mem_bytes rodata_size rodata_base e
  input : read_mem_bytes (size c .src) (reg 0 e) s = read_mem_bytes (size c .src) (reg 0 e) e

private theorem post (hp : Pre c e) (hr : Returns e s) (hf : Frame c e s) : Post c e s := by
  have same (a : Area) (ha : a ≠ .work) (hb : a ≠ .dst) (hn : 0 < size c a) :
      read_mem_bytes (size c a) (base c e a) s = read_mem_bytes (size c a) (base c e a) e := by
    simp only [memory_rules]
    exact hf _ _ ⟨hp.sep a .work ha hn (by cases c <;> decide),
      fun h => by cases c <;> first | contradiction | exact hp.sep a .dst hb hn (by decide)⟩
  exact ⟨hr, hf, same .code (by decide) (by decide) (by cases c <;> decide),
    same .ro (by decide) (by decide) (by cases c <;> decide),
    same .src (by decide) (by decide) (by cases c <;> decide)⟩

/-! ## Bounds and field-call abstraction -/

open Calls

variable {pc : Addr} {m : Values} {x y d : Place} {op : Op}

-- The binary layout's second input is an empty region for unary calls.
private def area : Block → Area
  | .lhs | .rhs => .src | .out => .dst | .work => .work | .ro => .ro | .code => .code

private theorem Pre.core (hp : Pre c e) : Calls.Pre (.single c) e := by
  have rhs : (Mode.single c).rhs = 0 := by cases c <;> rfl
  refine ⟨hp.toEntry, hp.image, fun i => ?_, fun i j ne hi hj => ?_⟩
  · cases i
    · exact hp.legal .src
    · rw [Calls.size, rhs]; simp [mem_legal'.iff_omega]; have := (reg 1 e).isLt; omega
    · exact hp.legal .dst
    · exact hp.legal .work
    · exact hp.legal .ro
    · exact hp.legal .code
  · have ni : i ≠ .rhs := by rintro rfl; rw [Calls.size, rhs] at hi; omega
    have nj : j ≠ .rhs := by rintro rfl; rw [Calls.size, rhs] at hj; omega
    have distinct : area i ≠ area j := by cases i <;> cases j <;> first | contradiction | decide
    have loc (a : Block) (h : a ≠ .rhs) :
        Calls.base (.single c) e a = base c e (area a) ∧ Calls.size (.single c) a = size c (area a) := by
      cases a <;> first | exact ⟨rfl, rfl⟩ | contradiction
    rw [(loc i ni).2] at hi; rw [(loc j nj).2] at hj
    rw [(loc i ni).1, (loc i ni).2, (loc j nj).1, (loc j nj).2]
    exact hp.sep _ _ distinct hi hj

private theorem outside {n p} (ho : Outside c e p n) : Calls.Outside (.single c) e p n := by
  refine ⟨ho.1, fun h => ?_⟩
  cases c <;> first | exact ho.2 (by decide) | exact False.elim ((by decide : ¬ 0 < 0) h)

private def kept := [StateField.GPR 19, .GPR 20, .GPR 30, .GPR 31] ++ volatile

private theorem saved_regs (hp : Pre c e) (h : Live (.single c) e s pc m) :
    (match c with
     | .neg => Memory.read_bytes 8 (saved (.single c) e) s.mem = reg 30 e
     | .curve => Memory.read_bytes 8 (saved (.single c) e) s.mem = reg 29 e
     | .dbl => Memory.read_bytes 16 (saved (.single c) e) s.mem = reg 30 e ++ reg 29 e) ∧
    Memory.read_bytes 16 (saved (.single c) e + 16#64) s.mem =
      reg 19 e ++ (if c = .curve then reg 30 e else reg 20 e) := by
  have bytes : (Mode.single c).layout.saves = 32 := by cases c <;> rfl
  have hl : mem_legal' (saved (.single c) e) (Mode.single c).layout.saves := (hp.core.sub (fit_save _)).ha
  rw [bytes] at hl
  have front (n) (hn : n = 8 ∨ n = 16) :=
    h.save n (saved (.single c) e) (by rw [bytes]; mem_omega)
  have back := h.save _ _ (by rw [bytes]; exact slice hl 16 16 (by decide) (by decide))
  cases c <;> constructor
  all_goals rw [show off 16 = 16#64 from rfl] at back
  all_goals mem_simp [front 8 (.inl rfl), front 16 (.inr rfl), back, spill, rdn_wr_disj_a hl, read_bytes_write_bytes_self]

private def Start (c : Caller) (n : Nat) (pc lr : Addr) (x d : Place) : Prop :=
  ∀ s0 sf, Entry text_program c.pc s0 → sf = run n s0 →
    r .PC sf = pc ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 31 sf = sp (.single c) s0 ∧ reg 30 sf = lr ∧
    reg 19 sf = (if c = .curve then reg 0 s0 else reg 1 s0) ∧
    reg 20 sf = (if c = .curve then reg 20 s0 else reg 0 s0) ∧
    reg 0 sf = addr (.single c) s0 x ∧ (c ≠ .dbl → reg 1 sf = addr (.single c) s0 d) ∧
    sf.mem = spill (.single c) s0 ∧ (∀ f, f ∉ kept → r f sf = r f s0)

private theorem starts :
    Start .curve 6 entry_r4s_fe_normalize 0x12210 (a 0) (tmp (.single .curve) 1) ∧
    Start .neg 7 entry_r4s_fe_negate 0x12438 (a 1) (out 1) ∧
    Start .dbl 7 entry_r4s_fe_is_zero 0x122c0 (a 2) (out 0) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro s0 sf hp h_run; obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
    simp (config := {decide := true}) only [reg, read_pc, read_err, Caller.pc, entry_r4s_gej_double,
      entry_r4s_gej_negate, entry_r4s_ge_is_on_curve, spill, saved_eq, sp_eq, addr, Calls.base,
      Mode.dest, Mode.layout, Mode.child, Mode.depth, PointLayout.depth, PointLayout.savedOffset, Nat.reduceAdd, Nat.reduceMul,
      Caller.layout, stack, off, BitVec.ofNat_eq_ofNat,
      true_implies, false_implies, true_and] at h_s0_pc h_s0_err ⊢
  · sym_n 6; case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
    simp only [memory_rules, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at *
    sym_regs [kept, volatile]
  · sym_n 7; case h_s1_sp_aligned => exact sp_aligned_add h_s0_sp_aligned _ (by decide)
    simp only [memory_rules, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at *
    sym_regs [kept, volatile]
  · sym_n 7; case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
    simp only [memory_rules, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at *
    sym_regs [kept, volatile]

private theorem Start.live {n : Nat} {lr : Addr} (h : Start c n pc lr x d) (hp : Pre c e) :
    Stage (.single c) e n pc (initial (.single c) e) ∧ reg 30 (run n e) = lr ∧
    reg 0 (run n e) = addr (.single c) e x ∧ (c ≠ .dbl → reg 1 (run n e) = addr (.single c) e d) := by
  obtain ⟨hpc, err, pg, hs, hl, h19, h20, hx, hd, hm, regs⟩ := h e _ hp.toEntry rfl
  have ctx := start hp.core (s := run n e) (pc := pc) ⟨hpc, err, pg, hs, hm, regs⟩
  exact ⟨Calls.live ctx hp.core ⟨h19, h20⟩ hm, hl, hx, hd⟩

private theorem Stage.first {n : Nat} {lr : Addr} (hs : Stage (.single c) e n op.pc m)
    (hp : Pre c e) (hl : reg 30 (run n e) = lr) (hx : reg 0 (run n e) = addr (.single c) e x)
    (hd : reg 1 (run n e) = addr (.single c) e d) (hu : op.out = 1 := by decide) (safe : Safe (.single c) op x x d := by decide) :
    Stage (.single c) e (n + op.steps) lr (updateSlot m op x x d) := by
  unfold Stage at *; rw [run_plus, ← hl]
  exact hs.advance hp.core hs.entry (fun _ _ => rfl) hx (by rw [Op.rhs, hu]; exact hx)
    (by rw [hu]; exact hd) (fun _ _ _ _ => rfl) rfl safe

private theorem test_zero (hp : Pre c e) (hs : Live (.single c) e s entry_r4s_fe_is_zero m)
    (hx : reg 0 s = addr (.single c) e x) (vx : Valid (.single c) x) (hr : t = run 50 s) :
    Live (.single c) e t (reg 30 s) m ∧ reg 0 t = bit (feIsZero (m x)) :=
  zero hp.core hs hs.entry (fun _ _ => rfl) rfl hx hr vx

private theorem dbl_branch (hp : Pre .dbl e) :
    Stage (.single .dbl) e 58 (if feIsZero (initial (.single .dbl) e (a 2)) then 0x122c4 else 0x12304) (initial (.single .dbl) e) := by
  obtain ⟨h, hl, hx, _⟩ := starts.2.2.live hp
  obtain ⟨hs, hv⟩ := test_zero hp h hx (by unfold Valid; decide) rfl
  rw [hl, ← run_plus] at hs; rw [← run_plus] at hv; unfold Stage
  rw [show 58 = 57 + 1 by rfl, run_plus]; change Live (.single .dbl) e (run 57 e) 0x122c0 _ at hs
  generalize run 57 e = s0 at hs hv ⊢; obtain ⟨hpc, hpg, -, herr⟩ := hs.entry
  simp only [read_pc, read_err, reg] at hpc herr hv; change r (.GPR 0#5) s0 = _ at hv
  rw [show run 1 s0 = stepi s0 by rfl, text_program.stepi_eq_0x122c0 hpg hpc herr, hv]
  cases feIsZero (initial (.single .dbl) e (a 2)) <;> exact hs.jump _

private def Pop (c : Caller) (e s t : ArmState) (p : Addr) :=
  r .PC t = p ∧ r .ERR t = .None ∧ t.program = s.program ∧
  reg 31 t = reg 31 s + off (c.layout.locals + c.layout.saves) ∧ reg 30 t = reg 30 e ∧ reg 19 t = reg 19 e ∧
  reg 20 t = reg 20 e ∧ reg 29 t = reg 29 e ∧ (∀ f, f ∉ StateField.GPR 29 :: kept → r f t = r f s)

private theorem Pop.restored {p : Addr} (h : Pop c e s t p) (hs : Live (.single c) e s pc m) (hp : Pre c e) :
    Restored e t p := by
  unfold Pop at h; rw [hs.sp, sp_eq, Mode.layout, BitVec.sub_add_cancel] at h
  obtain ⟨hpc, he, pg, h31, h30, h19, h20, h29, hr⟩ := h
  refine ⟨hpc, he, pg.trans (hs.entry.program.trans hp.program.symm), fun f hf => ?_⟩
  by_cases h : f ∈ [StateField.GPR 29, .GPR 19, .GPR 20, .GPR 30, .GPR 31]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hn : f ∉ StateField.GPR 29 :: kept := by
      simp only [kept, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, hf] at h ⊢
      exact h
    exact (hr f hn).trans (hs.regs f (fun hh => hn (.tail _ hh)))

local macro "prove_exit " hp:ident live:ident n:num : tactic => `(tactic| (
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := ($live).entry
  have h19 := ($live).pins.1; have h20 := ($live).pins.2
  have h29 := ($live).regs (.GPR 29) (by decide)
  have hs := saved_regs $hp $live
  simp (config := {decide := true}) only [saved_eq, Mode.layout, ← ($live).sp, Caller.layout, off, reg,
    BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, read_pc, read_err, Pop]
    at hs h19 h20 h29 h_s0_pc h_s0_err ⊢
  sym_n $n:num
  all_goals first | exact sp_aligned_add (by assumption) _ (by decide) | skip
  obtain ⟨hl, hk⟩ := hs
  simp only [memory_rules, hl, hk, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  sym_regs [kept, volatile]))

private theorem neg_tail (s0 sf : ArmState) (hp : Pre .neg e) (h : Live (.single .neg) e s0 0x12444 m) (h_run : sf = run 5 s0) :
    Pop .neg e s0 sf entry_r4s_fe_normalize ∧ sf.mem = s0.mem ∧
      reg 0 sf = reg 0 e + 64#64 ∧ reg 1 sf = reg 1 e + 64#64 := by prove_exit hp h 5

private theorem dbl_tail (s0 sf : ArmState) (hp : Pre .dbl e) (h : Live (.single .dbl) e s0 0x123f8 m) (h_run : sf = run 7 s0) :
    Pop .dbl e s0 sf entry_r4s_fe_multiply ∧ sf.mem = s0.mem ∧
      reg 0 sf = reg 0 e + 32#64 ∧ reg 1 sf = reg 0 e + 64#64 ∧ reg 2 sf = reg 1 e + 64#64 := by prove_exit hp h 7

private theorem curve_exit (s0 sf : ArmState) (hp : Pre .curve e) (h : Live (.single .curve) e s0 0x12294 m) (h_run : sf = run 4 s0) :
    Pop .curve e s0 sf (reg 30 e) ∧ sf.mem = s0.mem ∧ reg 0 sf = reg 0 s0 := by prove_exit hp h 4

private theorem tail_call (hp : Pre c e) (hs : Live (.single c) e s pc m) {u : ArmState}
    (pop : Pop c e s u op.pc) (hm : u.mem = s.mem)
    (hx : reg 0 u = addr (.single c) e x) (hy : reg op.rhs u = addr (.single c) e y)
    (hd : reg op.out u = addr (.single c) e (out 2)) (hr : t = run op.steps u)
    (safe : Safe (.single c) op x y (out 2) := by decide)
    (sx : x.1 ≠ .work := by decide) (sy : y.1 ≠ .work := by decide) :
    Post c e t ∧ point (reg 1 e) t.mem = ((m (out 0), m (out 1)), op.eval (m x) (m y)) := by
  obtain ⟨ret, hf, final⟩ := finish hp.core hs.toCtx (pop.restored hs hp) hm hx hy hd hs.slots hr safe sx sy (by decide)
  have hc : c ≠ .curve := by
    intro h; subst c; exact (by decide : ¬ 64 + 32 ≤ 0) safe.2.2.1.1.2
  have valid (i : Nat) (hi : i < 3) : Valid (.single c) (out i) := by
    cases c <;> simp [Valid, Fits, Calls.size, Mode.layout, Caller.layout] at hc ⊢ <;> omega
  have h0 := final 0 (valid 0 (by decide))
  have h1 := final 1 (valid 1 (by decide))
  have h2 := final 2 (valid 2 (by decide))
  simp (config := {decide := true}) only [addr, Calls.base, Mode.dest, off, out, Nat.reduceMul,
    BitVec.ofNat_eq_ofNat, BitVec.add_zero, updateSlot, ↓reduceIte] at h0 h1 h2
  exact ⟨post hp ret (fun n p ho => hf n p (outside ho)), Prod.ext (Prod.ext h0 h1) h2⟩

private def zeros (p : Addr) (m : Memory) :=
  Memory.write_bytes 8 p (0#32 ++ 0#32) <| Memory.write_bytes 8 (p + 8#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 16#64) (0#32 ++ 0#32) <| Memory.write_bytes 8 (p + 24#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 32#64) (0#32 ++ 0#32) <| Memory.write_bytes 8 (p + 40#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 48#64) (0#32 ++ 0#32) <| Memory.write_bytes 8 (p + 56#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 64#64) (0#32 ++ 0#32) <| Memory.write_bytes 8 (p + 72#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 80#64) (0#32 ++ 0#32) <| Memory.write_bytes 8 (p + 88#64) (0#32 ++ 0#32) m

private theorem zeros_point (p : Addr) (h : mem_legal' p 96) (m : Memory) : point p (zeros p m) = Secp.gejInfinity := by
  mem_simp [point, affine, word, load, zeros, BitVec.add_assoc, BitVec.reduceAdd,
    rdn_wr_disj h, rdn_wr_disj_b h, rd4_wr8_lo_a h, rd4_wr8_lo h, rd4_wr8_hi h, rd4_wr8_hi_a h]

private theorem zeros_frame {p q : Addr} {n : Nat} (h : mem_separate' q n p 96) (m : Memory) :
    Memory.read_bytes n q (zeros p m) = Memory.read_bytes n q m := by
  mem_simp [zeros, rdn_wr_sep_a h, rdn_wr_sep_ab h, Nat.le_refl]

private theorem infinity_exit (s0 sf : ArmState) (hp : Pre .dbl e) (h : Live (.single .dbl) e s0 0x122c4 m)
    (h_run : sf = run 16 s0) : Pop .dbl e s0 sf (reg 30 e) ∧ sf.mem = zeros (reg 1 e) s0.mem := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h.entry
  have h19 := h.pins.1; have hs := saved_regs hp h
  have sep : mem_separate' (saved (.single .dbl) e) 32 (reg 1 e) 96 :=
    mem_separate'_of_mem_separate'_of_mem_subset' (hp.sep .work .dst (by decide) (by decide) (by decide)) (hp.core.sub (fit_save _))
  have sep2 := mem_separate'_of_mem_separate'_of_mem_subset' sep (slice sep.ha 16 16 (by decide) (by decide))
  simp (config := {decide := true}) only [saved_eq, Mode.layout, ← h.sp, Caller.layout, off, reg,
    BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, read_pc, read_err, Pop, zeros] at hs h19 sep sep2 h_s0_pc h_s0_err ⊢
  sym_n 16; case h_s15_sp_aligned => exact sp_aligned_add h_s14_sp_aligned _ (by decide)
  obtain ⟨hl, hk⟩ := hs; simp only [memory_rules] at *
  mem_simp [rdn_wr_sep_a sep, rdn_wr_sep_a sep2, rdn_wr_sep_ab sep2, hl, hk,
    extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  sym_regs [kept, volatile]

private theorem last_test (s0 sf : ArmState) (h : Live (.single .curve) e s0 0x1228c m) (h_run : sf = run 2 s0) :
    Live (.single .curve) e sf entry_r4s_fe_is_zero m ∧ reg 0 sf = addr (.single .curve) e (tmp (.single .curve) 4) ∧ reg 30 sf = 0x12294 := by
  have setup : r .PC sf = entry_r4s_fe_is_zero ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
      reg 0 sf = reg 31 s0 + 128#64 ∧ reg 30 sf = 0x12294 ∧ sf.mem = s0.mem ∧
      (∀ f, f ∉ StateField.GPR 30 :: volatile → r f sf = r f s0) := by
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h.entry
    simp only [reg, read_pc, read_err] at h_s0_pc h_s0_err ⊢; sym_n 2; sym_regs [volatile]
  obtain ⟨hpc, err, pg, hx, hl, hm, regs⟩ := setup
  have he := entry_of h.entry hpc err pg regs
  exact ⟨⟨h.toCtx.next he regs (by intros; rw [hm]) (by intros; rw [hm]),
    h.pins.move regs, by rw [hm]; exact h.slots⟩, hx.trans (h.address (x := tmp (.single .curve) 4)
      (by unfold Valid; decide) trivial), hl⟩

/-! ## Decoding, constants, and public contracts -/

def normGe (a : Ge) : Ge := (feNorm a.1, feNorm a.2)
def normGej (a : Gej) : Gej := (normGe a.1, feNorm a.2)
def input (s : ArmState) := point (reg 0 s) s.mem
def output (e t : ArmState) := point (reg 1 e) t.mem

theorem read_word (m : Memory) (p : Addr) : SecpJet.read (SecpJet.write (word m p)) = word m p := by
  unfold SecpJet.read SecpJet.write; rw [(Ty.wordEquiv 8).right_inv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (val_lt _)

theorem decode_ge (m : Memory) (p : Addr) : CurveJet.affine (CurveJet.putGe (affine p m)) = normGe (affine p m) := by
  simp only [CurveJet.affine, CurveJet.putGe, CurveJet.field, affine, read_word, normGe]

theorem decode_gej (e : ArmState) : CurveJet.jacobian (CurveJet.putGej (input e)) = normGej (input e) := by
  simp only [CurveJet.jacobian, CurveJet.putGej, CurveJet.field, input, point, decode_ge, read_word, normGej]

theorem bit_read (b : Bool) : (bit b != 0#64) = b := by cases b <;> rfl
def asLimbs (h : Hash256) : Limbs := ⟨h.w0, h.w1, h.w2, h.w3, h.w4, h.w5, h.w6, h.w7⟩

theorem literal_rodata {e : ArmState} (hi : RodataLoaded e) (o : Nat) (ho : o + 32 ≤ rodata_size) :
    word e.mem (rodata_base + off o) = val (asLimbs (rodataHash o)) := by
  rw [← rodata_state_at e hi o ho]; simp only [state_at, memory_rules]; rfl

private theorem seven (hp : Pre .curve e) : initial (.single .curve) e (lit 15) = 7 :=
  (literal_rodata hp.image 480 (by decide)).trans (by decide +kernel)
private theorem halves (hp : Pre .dbl e) : initial (.single .dbl) e (lit 14) = (secpP + 3) / 2 :=
  (literal_rodata hp.image 448 (by decide)).trans (by decide +kernel)
private theorem neg_norm (x : Nat) : feNeg (feNorm x) = feNeg x := by simp only [feNeg, feNorm, Nat.mod_mod]

theorem sq_norm (x : Nat) : feSqr (feNorm x) = feSqr x := by simp only [feSqr, feNorm, Nat.mul_mod_mod, Nat.mod_mul_mod]
theorem mul_norm_left (x y : Nat) : feMul (feNorm x) y = feMul x y := by simp only [feMul, feNorm, Nat.mod_mul_mod]
theorem mul_norm_right (x y : Nat) : feMul x (feNorm y) = feMul x y := by simp only [feMul, feNorm, Nat.mul_mod_mod]

theorem r4s_gej_negate_correct (e t : ArmState) (hp : Pre .neg e) (hr : t = run 218 e) :
    Post .neg e t ∧ output e t = Secp.gejNegate (normGej (input e)) ∧
    CoreJet.eval (.curve .gejNegate) (CurveJet.putGej (input e)) = some (CurveJet.putGej (output e t)) := by
  obtain ⟨h, hl, hx, hd⟩ := starts.2.1.live hp
  have h1 := Stage.first (op := .neg) h hp hl hx (hd (by decide))
  step_call h1 hp.core from s0 3 .norm (a 0) (a 0) (out 0)
  obtain ⟨pop, hm, a, b⟩ := neg_tail _ _ hp h1 rfl
  have res := tail_call (op := .norm) (x := Calls.a 2) (y := Calls.a 2) hp h1 pop hm a a b rfl
  simp only [← run_plus, Op.steps, Op.layout, Nat.reduceAdd] at res; rw [← hr] at res
  simp (config := {decide := true}) only [updateSlot, Op.eval, ↓reduceIte, first_word, second_word, third_word] at res
  have eq : output e t = Secp.gejNegate (normGej (input e)) := by
    simp only [Secp.gejNegate, Secp.geNegate, normGej, normGe, neg_norm, input, output, point, affine]; exact res.2
  exact ⟨res.1, eq, congrArg (fun a => some (CurveJet.putGej a)) ((congrArg Secp.gejNegate (decode_gej e)).trans eq.symm)⟩

theorem r4s_gej_is_infinity_correct (e t : ArmState)
    (hp : Entry text_program entry_r4s_gej_is_infinity e) (ha : mem_legal' (reg 0 e) 96) (hr : t = run 52 e) :
    Returns e t ∧ t.mem = e.mem ∧
    read_mem_bytes text_size text_base t = read_mem_bytes text_size text_base e ∧
    read_mem_bytes rodata_size rodata_base t = read_mem_bytes rodata_size rodata_base e ∧
    reg 0 t = bit (Secp.gejIsInfinity (normGej (input e))) ∧
    CoreJet.eval (.curve .gejIsInfinity) (CurveJet.putGej (input e)) = some (CoreJet.ofBit (reg 0 t != 0#64)) := by
  have jump : ∀ s0 sf, Entry text_program entry_r4s_gej_is_infinity s0 → sf = run 2 s0 →
      r .PC sf = entry_r4s_fe_is_zero ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
      reg 0 sf = reg 0 s0 + 64#64 ∧ sf.mem = s0.mem ∧ (∀ f, f ∉ volatile → r f sf = r f s0) := by
    intro s0 sf hp' h_run; obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp'
    simp only [read_pc, read_err, reg, entry_r4s_gej_is_infinity] at h_s0_pc h_s0_err ⊢
    sym_n 2; sym_regs [volatile]
  obtain ⟨hpc, err, pg, hx, hm, regs⟩ := jump e _ hp rfl
  have he : Entry text_program entry_r4s_fe_is_zero (run 2 e) :=
    ⟨hpc, pg.trans hp.program, sp_aligned_of_sp (regs _ (by decide)) hp.sp_aligned, err⟩
  rw [show 52 = 2 + 50 by rfl, run_plus] at hr
  obtain ⟨⟨err', ret, pg', rr⟩, hmem, hv, _⟩ :=
    r4s_fe_is_zero_correct _ t he (by change mem_legal' (reg 0 _) 32; rw [hx]; exact (slice ha 64 32 (by decide) (by decide)).ha) hr
  have same := hmem.trans hm
  change reg 0 t = bit (feIsZero (word (run 2 e).mem (reg 0 (run 2 e)))) at hv; rw [hx, hm] at hv
  have eq : reg 0 t = bit (Secp.gejIsInfinity (normGej (input e))) := hv
  refine ⟨⟨err', ret.trans (regs _ (by decide)), pg'.trans (he.program.trans hp.program.symm),
    fun f h => (rr f h).trans (regs f h)⟩, same, by simp only [memory_rules, same],
    by simp only [memory_rules, same], eq, ?_⟩
  rw [eq, bit_read]; exact congrArg (fun a => some (CoreJet.ofBit (Secp.gejIsInfinity a))) (decode_gej e)

private theorem curve_test (a : Ge) :
    feIsZero (feAdd (feSqr a.2) (feNeg (feAdd (Secp.cube a.1) 7))) = Secp.geIsOnCurve a := by
  have h1 : feSqr a.2 < secpP := Nat.mod_lt _ (by decide)
  have h2 : feAdd (Secp.cube a.1) 7 < secpP := Nat.mod_lt _ (by decide)
  change feIsZero (feAdd (feSqr a.2) (feNeg (feAdd (Secp.cube a.1) 7))) = (feSqr a.2 == feAdd (Secp.cube a.1) 7)
  generalize feSqr a.2 = x at h1 ⊢; generalize feAdd (Secp.cube a.1) 7 = y at h2 ⊢
  apply Bool.eq_iff_iff.mpr
  simp only [feIsZero, feAdd, feNeg, feNorm, Nat.mod_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt h2, beq_iff_eq]
  unfold secpP at *; omega

set_option maxHeartbeats 0 in
theorem r4s_ge_is_on_curve_correct (e t : ArmState) (hp : Pre .curve e) (hr : t = run 1850 e) :
    Post .curve e t ∧ reg 0 t = bit (Secp.geIsOnCurve (normGe (affine (reg 0 e) e.mem))) ∧
    CoreJet.eval (.curve .geIsOnCurve) (CurveJet.putGe (affine (reg 0 e) e.mem)) =
      some (CoreJet.ofBit (reg 0 t != 0#64)) := by
  obtain ⟨h, hl, hx, hd⟩ := starts.1.live hp
  have h1 := Stage.first (op := .norm) h hp hl hx (hd (by decide))
  step_call h1 hp.core from s0 3 .norm (a 1) (a 1) (tmp (.single .curve) 0)
  step_call h1 hp.core from s0 5 .sq (tmp (.single .curve) 0) (tmp (.single .curve) 0) (tmp (.single .curve) 3)
  step_call h1 hp.core from s0 5 .sq (tmp (.single .curve) 1) (tmp (.single .curve) 1) (tmp (.single .curve) 2)
  step_call h1 hp.core from s0 6 .mul (tmp (.single .curve) 2) (tmp (.single .curve) 1) (tmp (.single .curve) 6)
  step_call h1 hp.core from s0 5 .add (tmp (.single .curve) 6) (lit 15) (tmp (.single .curve) 5)
  step_call h1 hp.core from s0 3 .neg (tmp (.single .curve) 5) (tmp (.single .curve) 5) (tmp (.single .curve) 7)
  step_call h1 hp.core from s0 4 .add (tmp (.single .curve) 3) (tmp (.single .curve) 7) (tmp (.single .curve) 4)
  obtain ⟨h9, ha, lr⟩ := last_test _ _ h1 rfl
  obtain ⟨h10, hv⟩ := test_zero hp h9 ha (by unfold Valid; decide) rfl; rw [lr] at h10
  obtain ⟨pop, hm, h0⟩ := curve_exit _ _ hp h10 rfl; obtain ⟨pc, err, pg, regs⟩ := pop.restored h10 hp
  have hf : Frame .curve e t := by
    rw [hr]; intro n p ho; simp only [← run_plus, Op.steps, Op.layout, Nat.reduceAdd] at hm; rw [hm]; exact h10.frame n p (outside ho)
  have ret : Returns e t := by rw [hr]; simp only [← run_plus, Op.steps, Op.layout, Nat.reduceAdd] at pc err pg regs; exact ⟨err, pc, pg, regs⟩
  have eq : reg 0 t = bit (Secp.geIsOnCurve (normGe (affine (reg 0 e) e.mem))) := by
    rw [← curve_test, hr]; have res := h0.trans hv
    simp only [← run_plus, Op.steps, Op.layout, Nat.reduceAdd] at res
    simp (config := {decide := true}) only [updateSlot, Op.eval, ↓reduceIte, first_word, second_word, seven hp] at res
    exact res
  exact ⟨post hp ret hf, eq, by rw [eq, bit_read]; exact congrArg (fun a => some (CoreJet.ofBit (Secp.geIsOnCurve a))) (decode_ge _ _)⟩

set_option maxHeartbeats 0 in
private theorem double_nonzero (hp : Pre .dbl e) (h : Stage (.single .dbl) e 58 0x12304 (initial (.single .dbl) e))
    (hz : feIsZero (initial (.single .dbl) e (a 2)) = false) (hr : t = run 4260 e) :
    Post .dbl e t ∧ output e t = Secp.gejDouble (normGej (input e)) := by
  step_call h hp.core from s0 5 .sq (a 0) (a 0) (tmp (.single .dbl) 3)
  step_call h hp.core from s0 7 .mul (lit 14) (tmp (.single .dbl) 3) (tmp (.single .dbl) 9)
  step_call h hp.core from s0 5 .sq (a 1) (a 1) (tmp (.single .dbl) 2)
  step_call h hp.core from s0 6 .mul (a 0) (tmp (.single .dbl) 2) (tmp (.single .dbl) 8)
  step_call h hp.core from s0 3 .neg (tmp (.single .dbl) 8) (tmp (.single .dbl) 8) (tmp (.single .dbl) 10)
  step_call h hp.core from s0 5 .sq (tmp (.single .dbl) 9) (tmp (.single .dbl) 9) (tmp (.single .dbl) 1)
  step_call h hp.core from s0 4 .add (tmp (.single .dbl) 10) (tmp (.single .dbl) 10) (tmp (.single .dbl) 6)
  step_call h hp.core from s0 4 .add (tmp (.single .dbl) 1) (tmp (.single .dbl) 6) (out 0)
  step_call h hp.core from s0 4 .add (out 0) (tmp (.single .dbl) 10) (tmp (.single .dbl) 5)
  step_call h hp.core from s0 6 .mul (tmp (.single .dbl) 9) (tmp (.single .dbl) 5) (tmp (.single .dbl) 7)
  step_call h hp.core from s0 5 .sq (tmp (.single .dbl) 2) (tmp (.single .dbl) 2) (tmp (.single .dbl) 0)
  step_call h hp.core from s0 4 .add (tmp (.single .dbl) 7) (tmp (.single .dbl) 0) (tmp (.single .dbl) 4)
  step_call h hp.core from s0 3 .neg (tmp (.single .dbl) 4) (tmp (.single .dbl) 4) (out 1)
  obtain ⟨pop, hm, a, b, d⟩ := dbl_tail _ _ hp h rfl
  have res := tail_call (op := .mul) (x := Calls.a 1) (y := Calls.a 2) hp h pop hm a b d rfl
  simp only [← run_plus, Op.steps, Op.layout, Nat.reduceAdd] at res; rw [← hr] at res
  simp (config := {decide := true}) only [updateSlot, Op.eval, ↓reduceIte, first_word, second_word,
    third_word, halves hp] at res
  have nz : Secp.gejIsInfinity (normGej (input e)) = false := hz
  rw [Secp.gejDouble, nz, ite_eq_right (by decide : ¬ false = true)]
  simp only [normGej, normGe, input, point, affine, sq_norm, mul_norm_left, mul_norm_right]; exact res

private theorem double_zero (hp : Pre .dbl e) (h : Stage (.single .dbl) e 58 0x122c4 (initial (.single .dbl) e))
    (hr : t = run 74 e) : Post .dbl e t ∧ output e t = Secp.gejInfinity := by
  rw [show 74 = 58 + 16 by rfl, run_plus] at hr
  obtain ⟨pop, hm⟩ := infinity_exit _ _ hp h hr; obtain ⟨pc, err, pg, regs⟩ := pop.restored h hp
  exact ⟨post hp ⟨err, pc, pg, regs⟩ (fun n p ho => by rw [hm, zeros_frame (ho.2 (by decide))]; exact h.frame n p (outside ho)),
    by rw [output, hm]; exact zeros_point _ (hp.legal .dst) _⟩

def doubleSteps (e : ArmState) : Nat := if Secp.gejIsInfinity (normGej (input e)) then 74 else 4260

theorem r4s_gej_double_correct (e t : ArmState) (hp : Pre .dbl e) (hr : t = run (doubleSteps e) e) :
    Post .dbl e t ∧ output e t = Secp.gejDouble (normGej (input e)) ∧
    CoreJet.eval (.curve .gejDouble) (CurveJet.putGej (input e)) = some (CurveJet.putGej (output e t)) ∧
    (Secp.gejIsInfinity (normGej (input e)) →
      CoreJet.eval (.curve .gejInfinity) () = some (CurveJet.putGej (output e t))) := by
  have h := dbl_branch hp
  have res : Post .dbl e t ∧ output e t = Secp.gejDouble (normGej (input e)) := by
    change t = run (if feIsZero (initial (.single .dbl) e (a 2)) then 74 else 4260) e at hr
    cases hz : feIsZero (initial (.single .dbl) e (a 2))
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h hr; exact double_nonzero hp h hz hr
    · simp only [hz, ↓reduceIte] at h hr
      have hi : Secp.gejIsInfinity (normGej (input e)) = true := hz
      rw [Secp.gejDouble, ite_eq_left hi]; exact double_zero hp h hr
  exact ⟨res.1, res.2,
    congrArg (fun a => some (CurveJet.putGej a)) ((congrArg Secp.gejDouble (decode_gej e)).trans res.2.symm),
    fun hi => by rw [res.2, Secp.gejDouble, ite_eq_left hi]; rfl⟩

/-! ## Shared point storage and parametric entry witnesses -/

def put (p : Addr) (x y z : Limbs) (m : Memory) :=
  store p x (store (p + 32#64) y (store (p + 64#64) z m))

theorem put_loads {p : Addr} (hp : mem_legal' p 96) (x y z : Limbs) (mem : Memory) :
    load p (put p x y z mem) = x ∧ load (p + 32#64) (put p x y z mem) = y ∧
      load (p + 64#64) (put p x y z mem) = z := by
  have hyx : mem_separate' (p + 32#64) 32 p 32 := by mem_omega
  have hzx : mem_separate' (p + 64#64) 32 p 32 := by mem_omega
  have hzy : mem_separate' (p + 64#64) 32 (p + 32#64) 32 := by mem_omega
  have here {p : Addr} (h : mem_legal' p 32) (x : Limbs) (m : Memory) : load p (store p x m) = x :=
    load_stores h _ x.a x.b x.c x.d x.e x.f x.g x.h
  exact ⟨by rw [put, here hyx.hb], by rw [put, load_other hyx, here hyx.ha],
    by rw [put, load_other hzx, load_other hzy, here hzx.ha]⟩

theorem put_frame {p q : Addr} {n : Nat} (h : mem_separate' q n p 96) (x y z : Limbs) (mem : Memory) :
    Memory.read_bytes n q (put p x y z mem) = Memory.read_bytes n q mem := by
  have sep (i : Nat) (hi : i + 32 ≤ 96) := separate_sub h (slice h.hb i 32 (by decide) hi)
  have h0 := sep 0 (by decide); rw [show off 0 = 0#64 by rfl, BitVec.add_zero] at h0
  rw [put, store, stp4_seq_frame _ _ _ _ h0, store, stp4_seq_frame _ _ _ _ (sep 32 (by decide)),
    store, stp4_seq_frame _ _ _ _ (sep 64 (by decide))]

theorem rodata_mem_loaded {e : ArmState}
    (h : ∀ i < rodata_size, read_mem_bytes 1 (rodata_base + off i) e = Memory.read_bytes 1 (rodata_base + off i) rodataMem) :
    RodataLoaded e := fun i hi => by
  rw [h i hi, Memory.read_bytes_one_eq]
  have hs : rodata_base + off i - rodata_base = off i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hn : (off i).toNat = i := by simp only [off, BitVec.toNat_ofNat, rodata_size] at *; omega
  change rodataMem (rodata_base + off i) = _; simp only [rodataMem, hs, hn, hi, ↓reduceIte]

def Coordinates (e : ArmState) (x y z : Limbs) :=
  load (reg 0 e) e.mem = x ∧ load (reg 0 e + 32#64) e.mem = y ∧ load (reg 0 e + 64#64) e.mem = z

private theorem inputs (pc : Addr) (x y z : Limbs) :
    ∃ e, Entry text_program pc e ∧ RodataLoaded e ∧ Coordinates e x y z ∧
      reg 0 e = 0x30000 ∧ reg 1 e = 0x40000 ∧ reg 31 e = 0x300000000 := by
  obtain ⟨e, he, h0, h1, _, _, hsp, hm⟩ :=
    args_witness text_program pc 0x30000#64 0x40000#64 0#64 0#64 (put 0x30000#64 x y z rodataMem)
  refine ⟨e, he, rodata_mem_loaded fun i hi => by
      have sub := slice (p := rodata_base) (n := rodata_size) (by decide) i 1 (by decide) hi
      rw [hm, put_frame (mem_separate'_of_mem_separate'_of_mem_subset' (by decide) sub)],
    ?_, h0, h1, hsp⟩
  simp only [memory_rules] at hm
  simp only [Coordinates, reg, h0, load, hm]
  exact put_loads (by decide) x y z rodataMem

private theorem witness (c : Caller) (x y z : Limbs) : ∃ e, Pre c e ∧ Coordinates e x y z := by
  obtain ⟨e, he, hi, hv, h0, h1, hsp⟩ := inputs c.pc x y z
  refine ⟨e, ⟨he, hi, fun a => ?_, fun a b => ?_⟩, hv⟩
  · unfold reg at h0 h1 hsp; cases c <;> cases a <;> simp only [base, reg, stack, h0, h1, hsp] <;> decide
  · unfold reg at h0 h1 hsp; cases c <;> cases a <;> cases b <;> simp only [base, reg, stack, h0, h1, hsp] <;> decide

theorem r4s_gej_is_infinity_pre_satisfiable (x y z : Limbs) :
    ∃ e, Entry text_program entry_r4s_gej_is_infinity e ∧ mem_legal' (reg 0 e) 96 ∧ Coordinates e x y z := by
  obtain ⟨e, he, _, hv, h0, _⟩ := inputs entry_r4s_gej_is_infinity x y z
  exact ⟨e, he, by rw [h0]; decide, hv⟩

theorem r4s_gej_negate_pre_satisfiable (x y z : Limbs) : ∃ e, Pre .neg e ∧ Coordinates e x y z := witness _ x y z

theorem r4s_ge_is_on_curve_pre_satisfiable (x y : Limbs) :
    ∃ e, Pre .curve e ∧ load (reg 0 e) e.mem = x ∧ load (reg 0 e + 32#64) e.mem = y := by
  obtain ⟨e, hp, hx, hy, _⟩ := witness .curve x y x; exact ⟨e, hp, hx, hy⟩

theorem r4s_gej_double_pre_satisfiable (x y z : Limbs) : ∃ e, Pre .dbl e ∧ Coordinates e x y z := witness _ x y z

end SimplicityBin.Secp256k1Curve
