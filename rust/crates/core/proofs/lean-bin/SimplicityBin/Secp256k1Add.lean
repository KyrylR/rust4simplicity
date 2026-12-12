import SimplicityBin.Secp256k1Curve

/-! # Linked Jacobian addition and equivalence

The two writers return the Z ratio and the three coordinates; mixed addition supplies an affine
operand at scale one. Both equivalence tests check Z of the sum with the negated left operand. -/

namespace SimplicityBin.Secp256k1Add

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.SHA256
open Secp256k1Curve (PointLayout Caller Addr reg off word affine point normGe normGej input Op bit field
  slice apart separate_sub sub_word bit_read decode_ge decode_gej read_word
  put put_loads put_frame rodata_mem_loaded literal_rodata)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Secp256k1Curve.Calls

abbrev Kind := Mode false
abbrev Pre (k : Kind) := Secp256k1Curve.Calls.Pre k
abbrev Frame (k : Kind) := Secp256k1Curve.Calls.Frame k
abbrev Outside (k : Kind) := Secp256k1Curve.Calls.Outside k
private theorem binary_dest (k : Kind) : k.dest = 2 := rfl

def writer (b : Bool) : Kind := if b then .mixed else .add

structure Post (k : Kind) (e s : ArmState) : Prop where
  returns : Returns e s
  frame : Frame k e s
  text : read_mem_bytes text_size text_base s = read_mem_bytes text_size text_base e
  rodata : read_mem_bytes rodata_size rodata_base s = read_mem_bytes rodata_size rodata_base e
  lhs : read_mem_bytes 96 (reg 0 e) s = read_mem_bytes 96 (reg 0 e) e
  rhs : read_mem_bytes k.rhs (reg 1 e) s = read_mem_bytes k.rhs (reg 1 e) e

variable {k : Kind} {e s t u : ArmState} {n l : Nat} {pc p : Addr}

private theorem Kind.each {motive : Kind → Prop} (k : Kind)
    (add : motive .add) (mixed : motive .mixed)
    (eqJJ : motive (.equiv false)) (eqJA : motive (.equiv true)) : motive k := by
  cases k with | add => exact add | mixed => exact mixed | equiv b => cases b <;> assumption

private theorem lhs_size (k : Kind) : size k .lhs = 96 := by cases k <;> rfl

private theorem post (hp : Pre k e) (hr : Returns e s) (hf : Frame k e s) : Post k e s := by
  refine ⟨hr, hf, ?_, ?_, ?_, ?_⟩
  all_goals simp only [memory_rules]
  · exact hf _ _ (hp.outside .code (by decide) (by decide) (by simp [size, text_size]))
  · exact hf _ _ (hp.outside .ro (by decide) (by decide) (by simp [size, rodata_size]))
  · rw [← lhs_size k]
    exact hf _ _ (hp.outside .lhs (by decide) (by decide) (by rw [lhs_size]; decide))
  · exact hf _ _ (hp.outside .rhs (by decide) (by decide) (by cases k using Kind.each <;> decide))

private theorem frame_of_mem {s t : ArmState} (hf : Frame k e s) (hm : t.mem = s.mem) :
    Frame k e t :=
  fun n p ho => by rw [hm]; exact hf n p ho

private theorem finish_pop {s t : ArmState} (hc : Ctx k e s pc) (hp : Pre k e)
    (pop : Pop k e s t (reg 30 e)) (hm : t.mem = s.mem) : Post k e t :=
  let ⟨hpc, err, pg, regs⟩ := pop.restore hc hp
  post hp ⟨err, hpc, pg, regs⟩ (frame_of_mem hc.frame hm)

private theorem addr0 {r0 : Addr} {bl : Block} (h : r0 = base k e bl) : r0 = addr k e (bl, 0) := by
  simpa only [addr, off, BitVec.add_zero] using h

private theorem point_congr {p q : Addr} {m1 m2 : Memory}
    (h : ∀ i < 3, word m1 (p + off (32 * i)) = word m2 (q + off (32 * i))) :
    point p m1 = point q m2 := by
  have h0 : word m1 p = word m2 q := by
    simpa only [off, Nat.mul_zero, BitVec.add_zero] using h 0 (by decide)
  exact Prod.ext (Prod.ext h0 (h 1 (by decide))) (h 2 (by decide))

private theorem step_preserve {pc' : Addr} (hc : Ctx k e s pc) (hpc : r .PC u = pc')
    (err : r .ERR u = .None) (pg : u.program = s.program) (hm : u.mem = s.mem)
    (keep : Preserve s u) :
    Entry text_program pc' u ∧ reg 31 u = sp k e ∧ Frame k e u :=
  ⟨entry_of hc.entry hpc err pg keep,
   (keep _ (by decide : StateField.GPR 31 ∉ StateField.GPR 30 :: volatile)).trans hc.sp,
   frame_of_mem hc.frame hm⟩

variable {x y d : Place} {m : Values} {op : Op}

private theorem read_saved (hs : Saved k e s.mem) (hp : Pre k e) :
    Memory.read_bytes 8 (saved k e) s.mem = (if k = .add then reg 29 e else reg 30 e) ∧
    Memory.read_bytes 16 (saved k e + off (k.layout.saves - 16)) s.mem = reg 19 e ++ reg 20 e ∧
    (match k with
     | .add => Memory.read_bytes 16 (saved k e + 16#64) s.mem = reg 21 e ++ reg 30 e
     | .mixed => Memory.read_bytes 16 (saved k e + 16#64) s.mem = reg 21 e ++ reg 22 e
     | .equiv _ => True) := by
  have hl : mem_legal' (saved k e) k.layout.saves := (hp.sub (fit_save k)).ha
  have h0 := hs _ _ (slice hl 0 8 (by decide) (by cases k using Kind.each <;> decide))
  have h1 := hs _ _ (slice hl 16 16 (by decide) (by cases k using Kind.each <;> decide))
  have h2 := hs _ _ (slice hl (k.layout.saves - 16) 16 (by decide) (by cases k using Kind.each <;> decide))
  cases k
  all_goals simp only [Mode.layout] at hl
  all_goals
    simp (config := {decide := true}) only [Mode.layout, off, Nat.reduceSub, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero, spill, rdn_wr_disj_a hl, rdn_wr_disj hl, read_bytes_write_bytes_self,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff] at h0 h1 h2 ⊢
  all_goals exact ⟨h0, h2, by first | exact h1 | trivial⟩

/-! ## Entry, conditional transfers, and tails -/

private def Start (k : Kind) (s t : ArmState) (pc : Addr) :=
  r .PC t = pc ∧ r .ERR t = .None ∧ t.program = s.program ∧
  reg 31 t = sp k s ∧ t.mem = spill k s ∧ (∀ f, f ∉ changed k → r f t = r f s)

local macro "unfold_start" : tactic => `(tactic|
  simp (config := {decide := true}) only [Start, reg, read_pc, read_err, Mode.pc,
    entry_r4s_gej_add, entry_r4s_gej_add_ge, entry_r4s_gej_equiv, entry_r4s_gej_ge_equiv,
    spill, saved_eq, sp_eq, Mode.layout, off, BitVec.ofNat_eq_ofNat,
    Nat.reduceAdd, Nat.reduceSub, ↓reduceIte] at *)

local macro "finish_start" : tactic => `(tactic| (
  simp only [memory_rules, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero] at *
  sym_regs [Preserve, changed, volatile]))

local macro "prove_preserve " hp:ident n:num "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := $hp
  simp (config := {decide := true}) only [reg, read_pc, read_err, $ls,*] at h_s0_pc h_s0_err ⊢
  sym_n $n:num
  sym_regs [Preserve, changed, volatile]))

private theorem add_start (s0 sf : ArmState) (hp : Entry text_program entry_r4s_gej_add s0)
    (h_run : sf = run 9 s0) :
    Start .add s0 sf entry_r4s_fe_is_zero ∧ reg 19 sf = reg 2 s0 ∧ reg 20 sf = reg 0 s0 ∧
    reg 21 sf = reg 1 s0 ∧ reg 30 sf = 0x1247c ∧ reg 0 sf = reg 0 s0 + 64#64 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  unfold_start
  sym_n 9
  case h_s1_sp_aligned => exact sp_aligned_add h_s0_sp_aligned _ (by decide)
  case h_s4_sp_aligned => exact sp_aligned_sub h_s3_sp_aligned _ (by decide)
  finish_start

private theorem mixed_start (s0 sf : ArmState) (hp : Entry text_program entry_r4s_gej_add_ge s0)
    (h_run : sf = run 11 s0) :
    Start .mixed s0 sf entry_r4s_fe_normalize ∧ reg 19 sf = reg 2 s0 ∧ reg 20 sf = reg 1 s0 ∧
    reg 21 sf = reg 0 s0 ∧ reg 22 sf = sp .mixed s0 ∧ reg 30 sf = 0x127c4 ∧
    reg 0 sf = reg 1 s0 ∧ reg 1 sf = sp .mixed s0 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  unfold_start
  sym_n 11
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
  finish_start

private def Test (pc : Addr) (x : Place) :=
  ∀ s0 sf, Entry text_program pc s0 → sf = run 2 s0 →
    r .PC sf = entry_r4s_fe_is_zero ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = pc + 8#64 ∧ reg 0 sf = working .add s0 x ∧ sf.mem = s0.mem ∧ Preserve s0 sf

private theorem tests : Test 0x124b0 (b 2) ∧ Test 0x12608 (tmp .add 8) ∧ Test 0x12614 (tmp .add 7) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro s0 sf hp h_run
    prove_preserve hp 2 [working, Mode.layout, off, Mode.child, BitVec.ofNat_eq_ofNat,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]

private def Branch (pc yes no : Addr) :=
  ∀ (s : ArmState) (v : Bool), Entry text_program pc s → reg 0 s = bit v → run 1 s = w .PC (if v then yes else no) s

private theorem branches : Branch 0x1247c 0x12480 0x124b0 ∧ Branch 0x124b8 0x124bc 0x12500 ∧
    Branch 0x12610 0x12614 0x12638 ∧ Branch 0x1261c 0x12620 0x12764 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro s v ⟨hpc, hpg, _, herr⟩ hv
    simp only [read_pc, read_err, reg] at hpc herr hv
    change r (.GPR 0#5) s = bit v at hv
    rw [show run 1 s = stepi s by rfl]
  · rw [text_program.stepi_eq_0x1247c hpg hpc herr, hv]
    cases v <;> rfl
  · rw [text_program.stepi_eq_0x124b8 hpg hpc herr, hv]
    cases v <;> rfl
  · rw [text_program.stepi_eq_0x12610 hpg hpc herr, hv]
    cases v <;> rfl
  · rw [text_program.stepi_eq_0x1261c hpg hpc herr, hv]
    cases v <;> rfl

private theorem Stage.test {yes no : Addr} (hs : Stage .add e n pc m) (hp : Pre .add e)
    (h : Test pc x) (hb : Branch (pc + 8#64) yes no) (vx : Valid .add x) :
    Stage .add e (n+53) (if feIsZero (m x) then yes else no) m := by
  unfold Stage at *
  obtain ⟨hpc, err, pg, lr, hx, hm, hr⟩ := h _ _ hs.entry rfl
  rw [hs.address vx trivial] at hx
  obtain ⟨hc, hv⟩ := zero hp hs (entry_of hs.entry hpc err pg hr) hr hm hx rfl vx
  rw [lr] at hc
  rw [show n+53 = n+2+50+1 by omega, run_plus, run_plus _ 50, run_plus n, hb _ _ hc.entry hv]
  exact hc.jump _

private theorem first (hp : Pre .add e) :
    Stage .add e 60 (if feIsZero (initial .add e (a 2)) then 0x12480 else 0x124b0) (initial .add e) := by
  obtain ⟨he, h19, h20, h21, lr, hx⟩ := add_start e _ hp.toEntry rfl
  have hs := live (start hp he) hp ⟨h19, h20, h21⟩ he.2.2.2.2.1
  obtain ⟨hc, hv⟩ := zero (x := a 2) hp hs hs.entry (fun _ _ => rfl) rfl hx rfl (by unfold Valid; decide)
  rw [lr] at hc
  unfold Stage
  rw [show 60 = 9+50+1 by rfl, run_plus, run_plus 9, branches.1 _ _ hc.entry hv]
  exact hc.jump _

private def Tail (pc : Addr) (n : Nat) (op : Op) (x y d : Place) :=
  ∀ e s0 sf, Pre .add e → Ctx .add e s0 pc → Pins .add e s0 → sf = run n s0 →
    Pop .add e s0 sf op.pc ∧ sf.mem = s0.mem ∧ reg 0 sf = addr .add e x ∧
      reg op.rhs sf = addr .add e y ∧ reg op.out sf = addr .add e d

local macro "check_tail " start:ident n:num : tactic => `(tactic| (
  intro e $start:ident sf hp hs pins h_run
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hs.entry
  obtain ⟨h19, h20, h21⟩ := pins
  change reg 20 $start = reg 0 e at h20
  change reg 21 $start = reg 1 e at h21
  have sv := read_saved hs.save hp
  have sp0 := hs.sp
  simp (config := {decide := true}) only [show Mode.add ≠ Mode.mixed by decide, Pop, reg, read_pc,
    read_err, saved_eq, ← sp0, addr, base, binary_dest, Op.rhs, Op.out, Op.pc, Op.layout,
    Mode.layout, off, BitVec.ofNat_eq_ofNat, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    BitVec.add_zero, ↓reduceIte] at h_s0_pc h_s0_err h19 h20 h21 sv ⊢
  sym_n $n:num
  all_goals first | exact sp_aligned_add (by assumption) _ (by decide) | skip
  obtain ⟨hl, hk, hj⟩ := sv
  simp only [memory_rules, BitVec.add_assoc, BitVec.reduceAdd, hl, hk, hj,
    extractLsb'_append_lo64, extractLsb'_append_hi64, true_and] at *
  sym_regs [Preserve, popRegs, changed, volatile]
  simp only [extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]))

private theorem tails :
    Tail 0x124a8 8 .norm (b 2) (b 2) (out 3) ∧ Tail 0x124e4 7 .norm (a 2) (a 2) (out 3) ∧
    Tail 0x1278c 8 .norm (out 0) (out 0) (out 3) ∧ Tail 0x12744 8 .mul (a 2) (out 0) (out 3) ∧
    Tail 0x1262c 8 .norm (a 1) (a 1) (out 0) :=
  ⟨by check_tail s0 8, by check_tail s0 7, by check_tail s0 8, by check_tail s0 8, by check_tail s0 8⟩

def result (e t : ArmState) : Nat × Gej := (word t.mem (reg 2 e), point (reg 2 e + 32#64) t.mem)
private def pack (m : Values) : Nat × Gej := (m (out 0), ((m (out 1), m (out 2)), m (out 3)))

private theorem pack_result (e t : ArmState) : result e t = pack (fun i => word t.mem (addr .add e i)) := by
  simp only [result, point, affine, pack, addr, base, binary_dest, off, BitVec.ofNat_eq_ofNat, Nat.reduceMul,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]

private theorem tail (hp : Pre .add e) (hs : Ctx .add e s pc) (pins : Pins .add e s)
    (site : Tail pc n op x y d) (slots : ∀ i, Valid .add i → word s.mem (addr .add e i) = m i)
    (hr : t = run op.steps (run n s)) (safe : Safe .add op x y d := by decide)
    (sx : x.1 ≠ .work := by decide) (sy : y.1 ≠ .work := by decide) (sw : d.1 ≠ .work := by decide) :
    Post .add e t ∧ result e t = pack (updateSlot m op x y d) := by
  obtain ⟨pop, hm, hx, hy, hd⟩ := site e s _ hp hs pins rfl
  obtain ⟨ret, hf, final⟩ := finish hp hs (pop.restore hs hp) hm hx hy hd slots hr safe sx sy sw
  refine ⟨post hp ret hf, ?_⟩
  have valid (j : Nat) (hj : j < 4) : Valid .add (out j) := by
    match j with | 0 | 1 | 2 | 3 => unfold Valid; decide | _ + 4 => omega
  rw [pack_result, pack, pack, final 0 (valid 0 (by decide)), final 1 (valid 1 (by decide)),
    final 2 (valid 2 (by decide)), final 3 (valid 3 (by decide))]

private theorem Stage.finish (hs : Stage .add e l pc m) (hp : Pre .add e) (site : Tail pc n op x y d)
    (safe : Safe .add op x y d := by decide) (sx : x.1 ≠ .work := by decide)
    (sy : y.1 ≠ .work := by decide) (sd : d.1 ≠ .work := by decide) :
    Post .add e (run (l+n+op.steps) e) ∧ result e (run (l+n+op.steps) e) = pack (updateSlot m op x y d) := by
  rw [run_plus, run_plus l]; exact tail hp hs.toCtx hs.pins site hs.slots rfl safe sx sy sd

/-! ## Nested point operations and doubling branch -/

private def Layout {ι : Type} (k : Kind) (len : ι → Nat) (loc : ι → Place) :=
  (∀ i, Fits k (loc i) (len i)) ∧ (∀ i j, i ≠ j → Apart (loc i) (len i) (loc j) (len j))

private theorem nested {ι : Type} {len : ι → Nat} {loc : ι → Place} {at' : ι → Addr}
    (hp : Pre k e) (h : Layout k len loc) (eq : ∀ i, at' i = addr k e (loc i)) :
    (∀ i, mem_legal' (at' i) (len i)) ∧
    (∀ i j, i ≠ j → 0 < len i → 0 < len j → mem_separate' (at' i) (len i) (at' j) (len j)) :=
  ⟨fun i => by rw [eq]; exact (hp.sub (h.1 i)).ha,
   fun i j hij _ _ => by rw [eq, eq]; exact hp.distinct (h.1 i) (h.1 j) (h.2 i j hij)⟩

private def unary (k : Kind) (c : Secp256k1Curve.Caller) (d : Place) : Secp256k1Curve.Area → Place
  | .src => a 0 | .dst => d | .work => (.work, k.child - c.depth) | .ro => (.ro, 0) | .code => (.code, 0)

private theorem unary_pre {c : Secp256k1Curve.Caller} (hp : Pre k e) (he : Entry text_program c.pc u)
    (hf : Frame k e u) (hsp : reg 31 u = sp k e) (hx : reg 0 u = reg 0 e) (hd : reg 1 u = addr k e d)
    (le : c.depth ≤ k.child) (hl : Layout k (Secp256k1Curve.size c) (unary k c d)) : Secp256k1Curve.Pre c u := by
  have eq (i) : Secp256k1Curve.base c u i = addr k e (unary k c d i) := by
    cases i <;> simp only [Secp256k1Curve.base, unary, hx, hd, child_eq hsp le, addr, base,
      show off 0 = 0#64 by rfl, BitVec.add_zero, Nat.mul_zero]
  exact ⟨he, hf.image hp, (nested hp hl eq).1, (nested hp hl eq).2⟩

private theorem unary_change {c : Secp256k1Curve.Caller} (hf : Secp256k1Curve.Frame c u t)
    (hsp : reg 31 u = sp k e) (hd : reg 1 u = addr k e d) (le : c.depth ≤ k.child) (pos : 0 < c.depth) :
    Change k e d 96 u.mem t.mem := fun n p ho hb => by
  apply hf
  refine ⟨?_, fun _ => by rw [hd]; exact ho⟩
  rw [child_eq hsp le]
  rw [show addr k e below = stack e k.depth from (addr0 (bl := .work) rfl).symm] at hb
  exact separate_sub hb (slice hb.hb _ _ pos (by omega))

private def binary (x y d : Place) : Block → Place
  | .lhs => x | .rhs => y | .out => d | .work => below | .ro => (.ro, 0) | .code => (.code, 0)

private theorem binary_pre {c : Kind} (hp : Pre k e) (he : Entry text_program c.pc u)
    (hf : Frame k e u) (hsp : reg 31 u = sp k e) (hx : reg 0 u = addr k e x) (hy : reg 1 u = addr k e y)
    (hd : reg 2 u = addr k e d) (depth : c.depth = k.child) (hl : Layout k (size c) (binary x y d)) : Pre c u := by
  have bot : stack u c.depth = addr k e below := by rw [depth, child_eq hsp (Nat.le_refl _), Nat.sub_self]
  have eq (i) : base c u i = addr k e (binary x y d i) := by
    cases i <;> simp only [base, binary_dest, binary, hx, hy, hd, bot, addr, show off 0 = 0#64 by rfl, BitVec.add_zero]
  exact ⟨he, hf.image hp, (nested hp hl eq).1, (nested hp hl eq).2⟩

private theorem binary_change {c : Kind} (hf : Frame c u t) (hsp : reg 31 u = sp k e)
    (hd : reg 2 u = addr k e d) (depth : c.depth = k.child) (ho : c.layout.out = 128) :
    Change k e d 128 u.mem t.mem := fun n p h hb =>
  hf n p ⟨by rw [depth, child_eq hsp (Nat.le_refl _), Nat.sub_self]; exact hb,
    fun _ => by rw [binary_dest, hd, ho]; exact h⟩

private theorem tmp_eq (k : Kind) (e : ArmState) (i : Nat) :
    addr k e (tmp k i) = sp k e + off (32 * i) := by
  simp only [addr, base, sp, off, BitVec.ofNat_add, BitVec.add_assoc]

private theorem Frame.word_eq (hf : Frame k e s) (hp : Pre k e) (hx : Fits k x 32)
    (hw : x.1 ≠ .work) (ho : x.1 ≠ .out) : word s.mem (addr k e x) = initial k e x := by
  have sub := hp.sub hx
  have h := hp.outside x.1 hw ho (by have := hx.2; omega)
  exact sub_word sub.ha (hf _ _ ⟨mem_separate'_of_mem_separate'_of_mem_subset' h.1 sub,
    fun hl => mem_separate'_of_mem_separate'_of_mem_subset' (h.2 hl) sub⟩)

private theorem Frame.left (hf : Frame k e s) (hp : Pre k e) (hx : reg 0 s = reg 0 e) : input s = input e := by
  rw [input, input, hx]
  exact point_congr fun i hi =>
    hf.word_eq hp (x := a i) ⟨by decide, by simp only [lhs_size]; omega⟩ (by simp) (by simp)

local macro "layout" : tactic => `(tactic| (
  constructor
  · intro i
    cases i <;> decide
  · intro i j
    cases i <;> cases j
    all_goals decide))

private theorem double_setup (s0 sf : ArmState) (hp : Entry text_program 0x12620 s0)
    (h_run : sf = run 3 s0) :
    r .PC sf = entry_r4s_gej_double ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = 0x1262c ∧ reg 0 sf = reg 20 s0 ∧ reg 1 sf = reg 19 s0 + 32#64 ∧
    sf.mem = s0.mem ∧ Preserve s0 sf := by
  prove_preserve hp 3 []

private theorem double_call (hp : Pre .add e) (hs : Live .add e s 0x12620 m)
    (hn : Secp.gejIsInfinity (normGej (input e)) = false) (hr : t = run 4260 (run 3 s)) :
    Ctx .add e t 0x1262c ∧ Pins .add e t ∧ point (reg 2 e + 32#64) t.mem = Secp.gejDouble (normGej (input e)) := by
  obtain ⟨hpc, err, pg, lr, hx, hd, hm, keep⟩ := double_setup s _ hs.entry rfl
  generalize run 3 s = u at hr hpc err pg lr hx hd hm keep
  obtain ⟨he, hsp, hf⟩ := step_preserve hs.toCtx hpc err pg hm keep
  have ha : reg 0 u = reg 0 e := hx.trans hs.pins.2.1
  rw [hs.pins.1] at hd
  have hu := unary_pre (c := .dbl) (d := out 1) hp he hf hsp ha hd (by decide) (by layout)
  have hi := hf.left hp ha
  have steps : Secp256k1Curve.doubleSteps u = 4260 := by
    simp only [Secp256k1Curve.doubleSteps, hi, hn, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨post, hv, _⟩ := Secp256k1Curve.r4s_gej_double_correct u t hu (by rw [steps]; exact hr)
  have hc := unary_change (d := out 1) post.frame hsp hd (by decide) (by decide)
  rw [hm] at hc
  have h := hs.toCtx.call hp he keep post.returns hc (by unfold Writable; decide)
  rw [lr] at h
  rw [Secp256k1Curve.output, hd, hi] at hv
  exact ⟨h, hs.pins.move (fun f h => (post.returns.2.2.2 f (fun hh => h (.tail _ hh))).trans (keep f h)), hv⟩

/-! ## Observable coordinates and the five addition paths -/

def cross (p : Ge) (z : Nat) : Ge := (feMul p.1 (feSqr z), feMul p.2 (Secp.cube z))
def sub (x y : Nat) := feAdd x (feNeg y)
def hDiff (p q : Gej) := sub (cross q.1 p.2).1 (cross p.1 q.2).1
def iDiff (p q : Gej) := sub (cross p.1 q.2).2 (cross q.1 p.2).2

private def general (u : Ge) (h i z w : Nat) : Nat × Gej :=
  let h₂ := feSqr h
  let h₃ := feMul h₂ h
  let v := feMul u.1 h₂
  let x := sub (feSqr i) (feAdd h₃ (feAdd v v))
  let y := sub (feMul (sub x v) i) (feMul u.2 h₃)
  let ratio := feMul h w
  (ratio, ((x, y), feMul z ratio))

private theorem norm_norm (x : Nat) : feNorm (feNorm x) = feNorm x := Nat.mod_mod _ _

private theorem norm_zero (x y : Nat) : feIsZero (sub x y) = (sub x y == 0) := by
  simp only [feIsZero, sub, feAdd, norm_norm]
private theorem sub_eq (x y : Nat) (hy : y < secpP) : Secp.feSub x y = sub x y := by
  simp only [Secp.feSub, sub, feAdd, feNeg, feNorm, Nat.add_mod_mod, Nat.mod_eq_of_lt hy,
    Nat.add_sub_assoc (Nat.le_of_lt hy)]

private theorem cross_eq (p : Ge) (z : Nat) : Secp.scaleXY (normGe p) (feNorm z) = cross p z := by
  have h : cross (normGe p) (feNorm z) = cross p z := by
    simp only [cross, normGe, Secp.cube, Secp256k1Curve.sq_norm,
      Secp256k1Curve.mul_norm_left, Secp256k1Curve.mul_norm_right]
  rw [← h, Secp.scaleXY]; split
  · rename_i hz
    rw [beq_iff_eq] at hz
    rw [hz]
    simp only [cross, normGe, Secp.cube, feSqr, feMul, feNorm, Nat.mul_one, Nat.mod_mod,
      Nat.mod_eq_of_lt (by decide : 1 < secpP)]
  · rfl

private theorem add_eq (p q : Gej) :
    Secp.addEx (normGej p) (normGej q) =
      if feIsZero p.2 then (0, normGej q) else if feIsZero q.2 then (1, normGej p) else
      if feIsZero (hDiff p q) then
        if feIsZero (iDiff p q) then (feNorm p.1.2, Secp.gejDouble (normGej p)) else (0, Secp.gejInfinity)
      else general (cross p.1 q.2) (hDiff p q) (iDiff p q) p.2 q.2 := by
  have lt (x : Nat) : feNorm x < secpP := Nat.mod_lt _ (by decide)
  have hm (x y z : Nat) : Secp.feSub x (feMul y z) = sub x (feMul y z) := sub_eq _ _ (lt _)
  have ha (x y z : Nat) : Secp.feSub x (feAdd y z) = sub x (feAdd y z) := sub_eq _ _ (lt _)
  simp only [Secp.addEx, normGej, cross_eq, hDiff, iDiff, general, norm_zero, cross, hm, ha,
    Secp256k1Curve.mul_norm_right, Secp256k1Curve.mul_norm_left]; rfl

def second (e : ArmState) := point (reg 1 e) e.mem
def affineRhs (e : ArmState) := affine (reg 1 e) e.mem

def steps (p q : Gej) : Nat :=
  if feIsZero p.2 then 266 else if feIsZero q.2 then 318 else
  if feIsZero (hDiff p q) then if feIsZero (iDiff p q) then 8395 else 4283 else 8513

private theorem steps_norm (p q : Gej) : steps (normGej p) (normGej q) = steps p q := by
  simp only [steps, hDiff, iDiff, normGej, normGe, cross, Secp.cube, feIsZero, norm_norm,
    Secp256k1Curve.sq_norm, Secp256k1Curve.mul_norm_left, Secp256k1Curve.mul_norm_right]; rfl

private theorem field_zero (hp : Pre k e) : initial k e (lit 16) = 0 :=
  (literal_rodata hp.image 512 (by decide)).trans (by decide +kernel)

private theorem field_one (hp : Pre k e) : initial k e (lit 17) = 1 :=
  (literal_rodata hp.image 544 (by decide)).trans (by decide +kernel)
private theorem rhs (k : Kind) (e : ArmState) : initial k e (b 0) = word e.mem (reg 1 e) := by
  change word _ (reg 1 e + 0#64) = _; rw [BitVec.add_zero]

private theorem add_left (hp : Pre .add e) (hs : Stage .add e 60 0x12480 (initial .add e)) :
    Post .add e (run 266 e) ∧ result e (run 266 e) = (0, normGej (second e)) := by
  step_call hs hp from s0 4 .norm (lit 16) (lit 16) (out 0)
  step_call hs hp from s0 3 .norm (b 0) (b 0) (out 1)
  step_call hs hp from s0 3 .norm (b 1) (b 1) (out 2)
  have r := Stage.finish hs hp tails.1
  simp (config := {decide := true}) only [pack, updateSlot, Op.eval, ↓reduceIte, rhs, field_zero hp] at r; exact r

private theorem add_right (hp : Pre .add e) (hs : Stage .add e 113 0x124bc (initial .add e)) :
    Post .add e (run 318 e) ∧ result e (run 318 e) = (1, normGej (input e)) := by
  step_call hs hp from s0 4 .norm (lit 17) (lit 17) (out 0)
  step_call hs hp from s0 3 .norm (a 0) (a 0) (out 1)
  step_call hs hp from s0 3 .norm (a 1) (a 1) (out 2)
  have r := Stage.finish hs hp tails.2.1
  simp (config := {decide := true}) only [pack, updateSlot, Op.eval, ↓reduceIte, first_word, field_one hp] at r; exact r

private theorem cancel (hp : Pre .add e) (hs : Stage .add e 4077 0x12764 m) (hzero : m (lit 16) = 0) :
    Post .add e (run 4283 e) ∧ result e (run 4283 e) = (0, Secp.gejInfinity) := by
  step_call hs hp from s0 4 .norm (lit 16) (lit 16) (out 0)
  step_call hs hp from s0 3 .norm (out 0) (out 0) (out 1)
  step_call hs hp from s0 3 .norm (out 0) (out 0) (out 2)
  have r := Stage.finish hs hp tails.2.2.1
  simp (config := {decide := true}) only [pack, updateSlot, Op.eval, ↓reduceIte, hzero] at r; exact r

private theorem same (hp : Pre .add e) (hs : Stage .add e 4077 0x12620 m) (hn : feIsZero (input e).2 = false) :
    Post .add e (run 8395 e) ∧ result e (run 8395 e) = (feNorm (input e).1.2, Secp.gejDouble (normGej (input e))) := by
  obtain ⟨hc, pins, hv⟩ := double_call hp hs hn rfl
  have res := tail (m := fun i => word (run 4260 (run 3 (run 4077 e))).mem (addr .add e i))
    hp hc pins tails.2.2.2.2 (fun _ _ => rfl) rfl
  simp only [← run_plus, Op.steps, Op.layout, Nat.reduceAdd] at hv hc res
  have hi := Frame.word_eq hc.frame hp (x := a 1) (by decide) (by decide) (by decide)
  simp (config := {decide := true}) only [pack, updateSlot, Op.eval, ↓reduceIte, hi] at res
  rw [← hv]
  simp only [point, affine, BitVec.add_assoc, BitVec.reduceAdd]
  exact res

private def Scaled (e : ArmState) (m : Values) : Prop :=
  m (tmp .add 8) = hDiff (input e) (second e) ∧ m (tmp .add 7) = iDiff (input e) (second e) ∧
  m (tmp .add 18) = (cross (input e).1 (second e).2).1 ∧ m (tmp .add 16) = (cross (input e).1 (second e).2).2 ∧
  m (a 2) = (input e).2 ∧ m (b 2) = (second e).2 ∧ m (lit 16) = 0

set_option maxHeartbeats 0 in
private theorem scale_inputs (hp : Pre .add e) (hs : Stage .add e 113 0x12500 (initial .add e)) :
    ∃ m, Stage .add e 3971 0x12608 m ∧ Scaled e m := by
  step_call hs hp from s0 5 .sq (b 2) (b 2) (tmp .add 3)
  step_call hs hp from s0 8 .mul (a 0) (tmp .add 3) (tmp .add 18)
  step_call hs hp from s0 8 .mul (tmp .add 3) (b 2) (tmp .add 17)
  step_call hs hp from s0 8 .mul (a 1) (tmp .add 17) (tmp .add 16)
  step_call hs hp from s0 5 .sq (a 2) (a 2) (tmp .add 2)
  step_call hs hp from s0 6 .mul (b 0) (tmp .add 2) (tmp .add 15)
  step_call hs hp from s0 6 .mul (tmp .add 2) (a 2) (tmp .add 14)
  step_call hs hp from s0 6 .mul (b 1) (tmp .add 14) (tmp .add 13)
  step_call hs hp from s0 3 .neg (tmp .add 18) (tmp .add 18) (tmp .add 23)
  step_call hs hp from s0 4 .add (tmp .add 15) (tmp .add 23) (tmp .add 8)
  step_call hs hp from s0 3 .neg (tmp .add 13) (tmp .add 13) (tmp .add 22)
  step_call hs hp from s0 4 .add (tmp .add 16) (tmp .add 22) (tmp .add 7)
  refine ⟨_, hs, ?_⟩
  simp (config := {decide := true}) only [Scaled, updateSlot, Op.eval, ↓reduceIte, first_word, rhs, field_zero hp]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

set_option maxHeartbeats 0 in
private theorem distinct (hp : Pre .add e) (hs : Stage .add e 4024 0x12638 m) (hm : Scaled e m) :
    Post .add e (run 8513 e) ∧ result e (run 8513 e) =
      general (cross (input e).1 (second e).2) (hDiff (input e) (second e))
        (iDiff (input e) (second e)) (input e).2 (second e).2 := by
  step_call hs hp from s0 5 .sq (tmp .add 8) (tmp .add 8) (tmp .add 1)
  step_call hs hp from s0 6 .mul (tmp .add 1) (tmp .add 8) (tmp .add 12)
  step_call hs hp from s0 6 .mul (tmp .add 18) (tmp .add 1) (tmp .add 11)
  step_call hs hp from s0 5 .sq (tmp .add 7) (tmp .add 7) (tmp .add 0)
  step_call hs hp from s0 4 .add (tmp .add 11) (tmp .add 11) (tmp .add 6)
  step_call hs hp from s0 4 .add (tmp .add 12) (tmp .add 6) (tmp .add 5)
  step_call hs hp from s0 3 .neg (tmp .add 5) (tmp .add 5) (tmp .add 21)
  step_call hs hp from s0 4 .add (tmp .add 0) (tmp .add 21) (out 1)
  step_call hs hp from s0 3 .neg (tmp .add 11) (tmp .add 11) (tmp .add 20)
  step_call hs hp from s0 4 .add (out 1) (tmp .add 20) (tmp .add 4)
  step_call hs hp from s0 6 .mul (tmp .add 4) (tmp .add 7) (tmp .add 10)
  step_call hs hp from s0 6 .mul (tmp .add 16) (tmp .add 12) (tmp .add 9)
  step_call hs hp from s0 3 .neg (tmp .add 9) (tmp .add 9) (tmp .add 19)
  step_call hs hp from s0 4 .add (tmp .add 10) (tmp .add 19) (out 2)
  step_call hs hp from s0 4 .mul (tmp .add 8) (b 2) (out 0)
  have r := Stage.finish hs hp tails.2.2.2.1; obtain ⟨hh, hi, hu, hv, hz, hw, _⟩ := hm
  simp (config := {decide := true}) only [pack, updateSlot, Op.eval, ↓reduceIte, hh, hi, hu, hv, hz, hw] at r; exact r

private theorem sum_correct (hp : Pre .add e) (hr : t = run (steps (input e) (second e)) e) :
    Post .add e t ∧ result e t = Secp.addEx (normGej (input e)) (normGej (second e)) := by
  subst t; rw [add_eq, steps]
  have ha := first hp; change Stage .add e 60 (if feIsZero (input e).2 then 0x12480 else 0x124b0) _ at ha
  cases hz : feIsZero (input e).2 <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at ha ⊢
  case true => exact add_left hp ha
  have hb := Stage.test ha hp tests.1 branches.2.1 (by unfold Valid; decide)
  change Stage .add e 113 (if feIsZero (second e).2 then 0x124bc else 0x12500) _ at hb
  cases hw : feIsZero (second e).2 <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  case true => exact add_right hp hb
  obtain ⟨m, hs, hm⟩ := scale_inputs hp hb
  have hh := Stage.test hs hp tests.2.1 branches.2.2.1 (by unfold Valid; decide)
  rw [hm.1] at hh
  cases he : feIsZero (hDiff (input e) (second e)) <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hh ⊢
  case false => exact distinct hp hh hm
  have hi := Stage.test hh hp tests.2.2 branches.2.2.2 (by unfold Valid; decide)
  rw [hm.2.1] at hi
  cases hy : feIsZero (iDiff (input e) (second e)) <;> simp only [hy, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · exact cancel hp hi hm.2.2.2.2.2.2
  · exact same hp hi hz

private theorem decode_second (e : ArmState) :
    CurveJet.jacobian (CurveJet.putGej (second e)) = normGej (second e) := by
  simp only [CurveJet.jacobian, CurveJet.putGej, CurveJet.field, second, point, decode_ge, read_word, normGej]

def pair {A B : Ty} (p : A.Sem) (q : B.Sem) : (Ty.prod A B).Sem := (p, q)

private theorem refine_add (p q : gejTy.Sem) (v : Nat × Gej)
    (h : v = Secp.addEx (CurveJet.jacobian p) (CurveJet.jacobian q)) :
    CoreJet.eval (.curve .gejAdd) (pair p q) = some (CurveJet.putGej v.2) := by
  simp only [pair, CoreJet.eval, CurveJet.eval, Secp.gejAdd, h]

theorem r4s_gej_add_correct (e t : ArmState) (hp : Pre .add e)
    (hr : t = run (steps (input e) (second e)) e) :
    Post .add e t ∧ result e t = Secp.addEx (normGej (input e)) (normGej (second e)) ∧
    CoreJet.eval (.curve .gejAdd) (pair (CurveJet.putGej (input e)) (CurveJet.putGej (second e))) =
      some (CurveJet.putGej (result e t).2) := by
  obtain ⟨post, hv⟩ := sum_correct hp hr
  exact ⟨post, hv, refine_add _ _ _ (by rw [decode_gej, decode_second]; exact hv)⟩

/-! ## Mixed addition -/

def lift (e : ArmState) : Gej := (affineRhs e, 1)

private theorem mixed_inputs (hp : Pre .mixed e) :
    ∃ m, Stage .mixed e 159 0x127e0 m ∧ m (tmp .mixed 0) = feNorm (affineRhs e).1 ∧
      m (tmp .mixed 1) = feNorm (affineRhs e).2 ∧ m (tmp .mixed 2) = 1 := by
  obtain ⟨he, h19, h20, h21, h22, lr, hx, hd⟩ := mixed_start e _ hp.toEntry rfl
  have hs := live (start hp he) hp ⟨h19, h21, h20, h22⟩ he.2.2.2.2.1
  have x : reg 0 (run 11 e) = addr .mixed e (b 0) := addr0 hx
  have h := hs.advance (op := .norm) (x := b 0) (y := b 0) (d := tmp .mixed 0)
    hp hs.entry (fun _ _ => rfl) x x hd (fun _ _ _ _ => rfl) rfl
  rw [lr, ← run_plus] at h
  have h1 : Stage .mixed e 58 0x127c4 _ := h
  step_call h1 hp from s0 3 .norm (b 1) (b 1) (tmp .mixed 1)
  step_call h1 hp from s0 4 .norm (lit 17) (lit 17) (tmp .mixed 2)
  refine ⟨_, h1, ?_⟩
  simp (config := {decide := true}) only [updateSlot, Op.eval, ↓reduceIte, rhs, field_one hp]
  exact ⟨rfl, rfl, trivial⟩

private theorem norm_point (p : Gej) : normGej (normGej p) = normGej p := by
  simp only [normGej, normGe, norm_norm]

local macro "prove_exit " hp:ident hc:ident n:num "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := ($hc).entry
  have sv := read_saved ($hc).save $hp
  simp (config := {decide := true}) only [Pop, reg, read_pc, read_err, saved_eq, ← ($hc).sp,
    Mode.layout, off, BitVec.ofNat_eq_ofNat, Nat.reduceAdd, Nat.reduceSub, BitVec.add_assoc,
    BitVec.reduceAdd, ↓reduceIte, $ls,*] at h_s0_pc h_s0_err sv ⊢
  sym_n $n:num
  all_goals first | exact sp_aligned_add (by assumption) _ (by decide) | skip
  obtain ⟨hl, hk, hj⟩ := sv
  simp only [memory_rules, hl, hk, hj, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  sym_regs [Preserve, popRegs, changed, volatile]))

private theorem mixed_setup (s0 sf : ArmState) (hp : Entry text_program 0x127e0 s0)
    (h_run : sf = run 4 s0) :
    r .PC sf = entry_r4s_gej_add ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = 0x127f0 ∧ reg 0 sf = reg 21 s0 ∧ reg 1 sf = reg 31 s0 ∧
    reg 2 sf = reg 19 s0 ∧ sf.mem = s0.mem ∧ Preserve s0 sf := by
  prove_preserve hp 4 []

private theorem mixed_exit (s0 sf : ArmState) (hp : Pre .mixed e) (hc : Ctx .mixed e s0 0x127f0)
    (h_run : sf = run 5 s0) : Pop .mixed e s0 sf (reg 30 e) ∧ sf.mem = s0.mem := by
  prove_exit hp hc 5 []

/-- Read back the normalized affine point lifted to Jacobian scale `z = 1` from `tmp 0..2`. -/
private theorem mixed_lifted_point {s : ArmState} (hs : Live .mixed e s 0x127e0 m)
    (h0 : m (tmp .mixed 0) = feNorm (affineRhs e).1)
    (h1 : m (tmp .mixed 1) = feNorm (affineRhs e).2) (h2 : m (tmp .mixed 2) = 1) :
    point (sp .mixed e) s.mem = normGej (lift e) := by
  have slot (i : Nat) (hi : i < 3) : word s.mem (sp .mixed e + off (32 * i)) = m (tmp .mixed i) := by
    have hv : Valid .mixed (tmp .mixed i) := by
      match i with | 0 | 1 | 2 => unfold Valid; decide | _ + 3 => omega
    simpa only [tmp_eq] using hs.slots _ hv
  have w0 : word s.mem (sp .mixed e) = feNorm (affineRhs e).1 := by
    simpa only [off, Nat.mul_zero, BitVec.add_zero] using (slot 0 (by decide)).trans h0
  exact Prod.ext (Prod.ext w0 ((slot 1 (by decide)).trans h1)) ((slot 2 (by decide)).trans h2)

/-- Frame the delegated `bl r4s_gej_add` call on `(input e, normGej (lift e))` into `out`. -/
private theorem mixed_call (hp : Pre .mixed e) (hs : Live .mixed e s 0x127e0 m)
    (hpt : point (sp .mixed e) s.mem = normGej (lift e))
    (hr : t = run (steps (input e) (lift e)) (run 4 s)) :
    Ctx .mixed e t 0x127f0 ∧ result e t = Secp.addEx (normGej (input e)) (normGej (lift e)) := by
  obtain ⟨hpc, err, pg, lr, hx, hy, hd, hm, keep⟩ := mixed_setup s _ hs.entry rfl
  generalize run 4 s = u at hr hpc err pg lr hx hy hd hm keep
  obtain ⟨he, hsp, hf⟩ := step_preserve hs.toCtx hpc err pg hm keep
  have ha : reg 0 u = reg 0 e := hx.trans hs.pins.2.1
  rw [hs.pins.1] at hd
  rw [hs.sp] at hy
  have hu := binary_pre (c := .add) (x := a 0) (y := tmp .mixed 0) (d := out 0) hp he hf hsp
    (addr0 ha) hy (addr0 hd) (by decide) (by layout)
  have hi := hf.left hp ha
  have hj : second u = normGej (lift e) := by rw [second, hy, hm, hpt]
  have hn : steps (input u) (second u) = steps (input e) (lift e) := by
    rw [hi, hj, ← steps_norm (input e) (normGej _), norm_point, steps_norm]
  obtain ⟨post, hv⟩ := sum_correct (t := t) hu (by rw [hn]; exact hr)
  have hc := binary_change (d := out 0) post.frame hsp (addr0 hd) (by decide) (by decide)
  rw [hm] at hc
  have h := hs.toCtx.call hp he keep post.returns hc (by unfold Writable; decide)
  rw [lr] at h
  rw [result, hd, hi, hj, norm_point] at hv
  exact ⟨h, hv⟩

private theorem mixed_correct (hp : Pre .mixed e)
    (hr : t = run (steps (input e) (lift e) + 168) e) :
    Post .mixed e t ∧ result e t = Secp.addEx (normGej (input e)) (normGej (lift e)) := by
  -- Normalize the affine operand `(x, y)` with unit scale `z = 1` onto the local stack (159 steps).
  obtain ⟨m, hs, h0, h1, h2⟩ := mixed_inputs hp
  have hpt := mixed_lifted_point hs h0 h1 h2
  -- Delegate the Jacobian–affine addition to `r4s_gej_add` (4 + `steps` steps).
  obtain ⟨hc, hv⟩ := mixed_call hp hs hpt rfl
  -- Restore callee-saved registers and return (5 steps).
  rw [show steps (input e) (lift e) + 168 = 159 + 4 + steps (input e) (lift e) + 5 by omega,
    run_plus, run_plus _ (steps _ _), run_plus 159] at hr
  obtain ⟨pop, hm⟩ := mixed_exit _ _ hp hc hr
  exact ⟨finish_pop hc hp pop hm, by rw [result, hm]; exact hv⟩

private theorem refine_mixed (p : gejTy.Sem) (q : geTy.Sem) (v : Nat × Gej)
    (h : v = Secp.gejGeAddEx (CurveJet.jacobian p) (CurveJet.affine q)) :
    CoreJet.eval (.curve .gejGeAddEx) (pair p q) = some (pair (SecpJet.write v.1) (CurveJet.putGej v.2)) ∧
    CoreJet.eval (.curve .gejGeAdd) (pair p q) = some (CurveJet.putGej v.2) := by
  simp only [pair, CoreJet.eval, CurveJet.eval, Secp.gejGeAdd, h, _root_.and_self]

theorem r4s_gej_add_ge_correct (e t : ArmState) (hp : Pre .mixed e)
    (hr : t = run (steps (input e) (lift e) + 168) e) :
    Post .mixed e t ∧ result e t = Secp.gejGeAddEx (normGej (input e)) (normGe (affineRhs e)) ∧
    CoreJet.eval (.curve .gejGeAddEx) (pair (CurveJet.putGej (input e)) (CurveJet.putGe (affineRhs e))) =
      some (pair (SecpJet.write (result e t).1) (CurveJet.putGej (result e t).2)) ∧
    CoreJet.eval (.curve .gejGeAdd) (pair (CurveJet.putGej (input e)) (CurveJet.putGe (affineRhs e))) =
      some (CurveJet.putGej (result e t).2) := by
  obtain ⟨post, hv⟩ := mixed_correct hp hr
  exact ⟨post, hv, refine_mixed _ _ _ (by rw [decode_gej, affineRhs, decode_ge]; exact hv)⟩

/-! ## Equivalence wrappers -/

variable {mix : Bool}

private def afterNeg (mix : Bool) : Addr := if mix then 0x12880 else 0x1281c
private def afterSum (mix : Bool) : Addr := if mix then 0x128b4 else 0x12850
private def afterZero (mix : Bool) : Addr := if mix then 0x128bc else 0x12858

private theorem equiv_start (mix : Bool) (s0 sf : ArmState) (hp : Entry text_program (Mode.equiv mix).pc s0)
    (h_run : sf = run 6 s0) :
    Start (.equiv mix) s0 sf entry_r4s_gej_negate ∧ reg 19 sf = reg 1 s0 ∧
    reg 30 sf = afterNeg mix ∧ reg 0 sf = reg 0 s0 ∧ reg 1 sf = sp (.equiv mix) s0 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  cases mix <;> unfold_start
  all_goals sym_n 6
  all_goals first | exact sp_aligned_sub h_s0_sp_aligned _ (by decide) | finish_start

private def clearSum (p : Addr) (m : Memory) :=
  Memory.write_bytes 16 p 0#128 <| Memory.write_bytes 16 (p + 16#64) 0#128 <|
  Memory.write_bytes 16 (p + 32#64) 0#128 <| Memory.write_bytes 16 (p + 48#64) 0#128 <|
  Memory.write_bytes 16 (p + 64#64) 0#128 <| Memory.write_bytes 16 (p + 80#64) 0#128 <|
  Memory.write_bytes 16 (p + 96#64) 0#128 <| Memory.write_bytes 16 (p + 112#64) 0#128 m

private theorem clear_frame {q : Addr} (h : mem_separate' p n q 128) (m : Memory) :
    Memory.read_bytes n p (clearSum q m) = Memory.read_bytes n p m := by
  mem_simp [clearSum, rdn_wr_sep_ab h, rdn_wr_sep_a h, Nat.le_refl]

private theorem equiv_setup (mix : Bool) (s0 sf : ArmState) (hp : Entry text_program (afterNeg mix) s0)
    (h_run : sf = run 13 s0) :
    r .PC sf = (writer mix).pc ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = afterSum mix ∧ reg 0 sf = reg 31 s0 ∧ reg 1 sf = reg 19 s0 ∧
    reg 2 sf = reg 31 s0 + 96#64 ∧ reg 20 sf = reg 31 s0 + 96#64 ∧
    sf.mem = clearSum (reg 31 s0 + 96#64) s0.mem ∧
    (∀ f, f ∉ [StateField.GPR 20, .GPR 30] ++ volatile → r f sf = r f s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  cases mix <;> simp only [afterNeg, afterSum, Bool.false_eq_true, ↓reduceIte, reg,
    read_pc, read_err, clearSum, BitVec.add_assoc, BitVec.reduceAdd] at h_s0_pc h_s0_err ⊢
  all_goals
    sym_n 13
    simp only [memory_rules] at *
    sym_regs [Preserve, changed, volatile]

private theorem equiv_test (mix : Bool) (s0 sf : ArmState) (hp : Entry text_program (afterSum mix) s0)
    (h_run : sf = run 2 s0) :
    r .PC sf = entry_r4s_fe_is_zero ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = afterZero mix ∧ reg 0 sf = reg 20 s0 + 96#64 ∧ sf.mem = s0.mem ∧ Preserve s0 sf := by
  cases mix
  all_goals prove_preserve hp 2 [afterSum, afterZero, Bool.false_eq_true, ↓reduceIte]

private theorem equiv_exit (s0 sf : ArmState) (hp : Pre (.equiv mix) e)
    (hs : Ctx (.equiv mix) e s0 (afterZero mix)) (h_run : sf = run 4 s0) :
    Pop (.equiv mix) e s0 sf (reg 30 e) ∧ sf.mem = s0.mem ∧ reg 0 sf = reg 0 s0 := by
  cases mix
  all_goals prove_exit hp hs 4 [afterZero, Bool.false_eq_true]

def rightPoint (mix : Bool) (e : ArmState) : Gej := if mix then lift e else second e
def negated (e : ArmState) := Secp.gejNegate (normGej (input e))
def overhead (mix : Bool) := if mix then 168 else 0

private theorem frame_right (hp : Pre (.equiv mix) e) (hf : Frame (.equiv mix) e s)
    (h : reg 1 s = reg 1 e) : rightPoint mix s = rightPoint mix e := by
  have x := hf.word_eq hp (x := b 0) (by cases mix <;> decide) (by decide) (by decide)
  have y := hf.word_eq hp (x := b 1) (by cases mix <;> decide) (by decide) (by decide)
  change word _ (reg 1 e + 0#64) = word _ (reg 1 e + 0#64) at x; rw [BitVec.add_zero] at x
  change word _ (reg 1 e + 32#64) = word _ (reg 1 e + 32#64) at y
  cases mix <;> simp only [rightPoint, lift, affineRhs, second, point, affine, h, x, y, Bool.false_eq_true, ↓reduceIte]
  exact Prod.ext rfl (hf.word_eq hp (x := b 2) (by decide) (by decide) (by decide))

private theorem equiv_neg (hp : Pre (.equiv mix) e) (hr : s = run 224 e) :
    Ctx (.equiv mix) e s (afterNeg mix) ∧ reg 19 s = reg 1 e ∧ point (sp (.equiv mix) e) s.mem = negated e := by
  obtain ⟨he, h19, lr, hx, hd⟩ := equiv_start mix e _ hp.toEntry rfl
  rw [show 224 = 6 + 218 by rfl, run_plus] at hr; generalize run 6 e = u at he h19 lr hx hd hr
  have hs := start hp he
  have hu := unary_pre (c := .neg) (d := tmp (.equiv mix) 0) hp hs.entry hs.frame hs.sp hx hd
    (by cases mix <;> decide)
    (by cases mix <;> layout)
  obtain ⟨post, hv, _⟩ := Secp256k1Curve.r4s_gej_negate_correct u s hu hr
  have hc := unary_change (d := tmp (.equiv mix) 0) post.frame hs.sp hd (by cases mix <;> decide) (by decide)
  have h := hs.call hp hs.entry (fun _ _ => rfl) post.returns hc
    (by unfold Writable; cases mix <;> decide)
  rw [lr] at h
  rw [Secp256k1Curve.output, hd, Frame.left hs.frame hp hx] at hv
  exact ⟨h, (post.returns.2.2.2 _ (by decide)).trans h19, hv⟩

private theorem equiv_prepare (hp : Pre (.equiv mix) e) (hs : Ctx (.equiv mix) e s (afterNeg mix))
    (h19 : reg 19 s = reg 1 e) (hv : point (sp (.equiv mix) e) s.mem = negated e) (hr : u = run 13 s) :
    Ctx (.equiv mix) e u (writer mix).pc ∧ Pre (writer mix) u ∧ reg 30 u = afterSum mix ∧
    reg 2 u = addr (.equiv mix) e (tmp (.equiv mix) 3) ∧ reg 20 u = reg 2 u ∧
    input u = negated e ∧ rightPoint mix u = rightPoint mix e := by
  obtain ⟨pc, err, pg, lr, hx, hy, hd, h20, hm, regs⟩ := equiv_setup mix s u hs.entry hr
  rw [hs.sp] at hx hd h20 hm
  rw [h19] at hy
  have he : Entry text_program (writer mix).pc u :=
    ⟨pc, pg.trans hs.entry.program, sp_aligned_of_sp (regs _ (by decide)) hs.entry.sp_aligned, err⟩
  have ho : reg 2 u = addr (.equiv mix) e (tmp (.equiv mix) 3) := by rw [tmp_eq]; exact hd
  have hw : Fits (.equiv mix) (tmp (.equiv mix) 3) 128 := by cases mix <;> decide
  have same (n p) (h : mem_separate' p n (addr (.equiv mix) e (tmp (.equiv mix) 3)) 128) :
      Memory.read_bytes n p u.mem = Memory.read_bytes n p s.mem := by
    rw [← ho, hd] at h
    rw [hm]
    exact clear_frame h _
  have hc : Ctx (.equiv mix) e u (writer mix).pc :=
    ⟨he, (regs _ (by decide)).trans hs.sp,
     fun f hf => (regs f (not_mem_of_subset (by cases mix <;> decide) hf)).trans (hs.regs f hf),
     fun n p h => (same n p (mem_separate'_of_mem_separate'_of_mem_subset'
       (hp.distinct (fit_save _) hw (by cases mix <;> decide)) h)).trans (hs.save n p h),
     fun n p h => (same n p (h.write hp hw (.inl rfl))).trans (hs.frame n p h)⟩
  have pre := binary_pre (c := writer mix) (x := tmp (.equiv mix) 0) (y := b 0) (d := tmp (.equiv mix) 3)
    hp he hc.frame hc.sp hx (addr0 hy) ho (by cases mix <;> decide)
    (by cases mix <;> layout)
  refine ⟨hc, pre, lr, ho, h20.trans hd.symm, ?_, frame_right hp hc.frame hy⟩
  rw [input, hx, ← hv]
  refine point_congr fun i hi => ?_
  have va : Fits (.equiv mix) (tmp (.equiv mix) i) 32 :=
    ⟨by decide, by
      change _ + 32*i + 32 ≤ _
      simp only [size, Mode.depth, PointLayout.depth, PointLayout.savedOffset, Mode.child, Mode.layout]
      omega⟩
  have hsep : Apart (tmp (.equiv mix) i) 32 (tmp (.equiv mix) 3) 128 :=
    .inr (.inl (by change _ + 32*i + 32 ≤ _ + 32*3; omega))
  simpa only [tmp_eq] using sub_word (hp.sub va).ha (same _ _ (hp.distinct va hw hsep))

private def WriterContract (k : Kind) (rhs : ArmState → Gej) (extra : Nat) :=
  ∀ e t, Pre k e → t = run (steps (input e) (rhs e) + extra) e →
    Post k e t ∧ result e t = Secp.addEx (normGej (input e)) (normGej (rhs e))

private theorem writer_correct (mix : Bool) : WriterContract (writer mix) (rightPoint mix) (overhead mix) := by
  cases mix
  · have h1 : rightPoint false = second := rfl
    have h2 : overhead false = 0 := rfl
    rw [h1, h2]
    exact fun _ _ hp hr => sum_correct hp (by rw [Nat.add_zero] at hr; exact hr)
  · have h1 : rightPoint true = lift := rfl
    have h2 : overhead true = 168 := rfl
    rw [h1, h2]
    exact fun _ _ hp hr => mixed_correct hp hr

def equivSteps (mix : Bool) (e : ArmState) := steps (negated e) (rightPoint mix e) + overhead mix + 293

private theorem neg_norm (e : ArmState) : normGej (negated e) = negated e := by
  simp only [negated, normGej, normGe, Secp.gejNegate, Secp.geNegate, feNeg, norm_norm]

private theorem sum_zero (p q : Gej) :
    feIsZero (Secp.gejAdd (normGej p) (normGej q)).2 = Secp.gejIsInfinity (Secp.gejAdd (normGej p) (normGej q)) := by
  rw [Secp.gejAdd, add_eq, Secp.gejIsInfinity, feIsZero]
  have hn (x y : Nat) : feNorm (feMul x y) = feMul x y := norm_norm _
  split; · exact congrArg (· == 0) (norm_norm _)
  split; · exact congrArg (· == 0) (norm_norm _)
  split
  · split
    · rw [Secp.gejDouble]
      split <;> first | rfl | exact congrArg (· == 0) (hn _ _)
    · rfl
  · exact congrArg (· == 0) (hn _ _)

/-- Compute `-input e + rightPoint mix e` into `tmp 3..6` via `r4s_gej_add` or `r4s_gej_add_ge`. -/
private theorem equiv_sum (hp : Pre (.equiv mix) e) (hs : Ctx (.equiv mix) e s (afterNeg mix))
    (h19 : reg 19 s = reg 1 e) (hv : point (sp (.equiv mix) e) s.mem = negated e)
    (hr : t = run (steps (negated e) (rightPoint mix e) + overhead mix) (run 13 s)) :
    Ctx (.equiv mix) e t (afterSum mix) ∧ reg 20 t = addr (.equiv mix) e (tmp (.equiv mix) 3) ∧
    word t.mem (reg 20 t + 96#64) = (Secp.gejAdd (negated e) (normGej (rightPoint mix e))).2 := by
  obtain ⟨hc, hu, lr, hd, h20, hi, hj⟩ := equiv_prepare hp hs h19 hv rfl
  generalize run 13 s = u at hr hc hu lr hd h20 hi hj
  obtain ⟨post, res⟩ := writer_correct mix u t hu (by rw [hi, hj]; exact hr)
  have eff := binary_change post.frame hc.sp hd
    (by cases mix <;> decide) (by cases mix <;> decide)
  have h := hc.call hp hc.entry (fun _ _ => rfl) post.returns eff
    (by unfold Writable; cases mix <;> decide)
  rw [lr] at h
  have hreg : reg 20 t = reg 2 u := (post.returns.2.2.2 _ (by decide)).trans h20
  rw [hi, hj, neg_norm] at res
  refine ⟨h, hreg.trans hd, ?_⟩
  rw [hreg, Secp.gejAdd, ← res]
  simp only [result, point, BitVec.add_assoc, BitVec.reduceAdd]

/-- Test whether the `Z` coordinate of `-input e + rightPoint mix e` vanishes. -/
private theorem equiv_zero (hp : Pre (.equiv mix) e) (hc : Ctx (.equiv mix) e s (afterSum mix))
    (h20 : reg 20 s = addr (.equiv mix) e (tmp (.equiv mix) 3))
    (hz : word s.mem (reg 20 s + 96#64) = (Secp.gejAdd (negated e) (normGej (rightPoint mix e))).2)
    (hr : t = run 50 (run 2 s)) :
    Ctx (.equiv mix) e t (afterZero mix) ∧
    reg 0 t = bit (Secp.gejEquiv (normGej (input e)) (normGej (rightPoint mix e))) := by
  obtain ⟨pc, err, pg, lr, hx, hm, keep⟩ := equiv_test mix s _ hc.entry rfl
  generalize run 2 s = u at hr pc err pg lr hx hm keep
  have he := entry_of hc.entry pc err pg keep
  have hl : mem_legal' (reg 0 u) 32 := by
    rw [hx, h20, tmp_eq, show off (32*3) = 96#64 by rfl, BitVec.add_assoc]
    have sub := hp.sub (x := tmp (.equiv mix) 6) (n := 32) (by cases mix <;> decide)
    rw [tmp_eq] at sub
    exact sub.ha
  obtain ⟨⟨herr, ret, pr, regs⟩, mem, hv, _⟩ := r4s_fe_is_zero_correct u t he hl hr
  have same := mem.trans hm
  rw [show r (.GPR 30) u = _ from lr] at ret
  have hnext := hc.next
    ⟨ret, pr.trans he.program, sp_aligned_of_sp (regs _ (by decide)) he.sp_aligned, herr⟩
    (fun f hf => (regs f (fun hn => hf (.tail _ hn))).trans (keep f hf))
    (fun _ _ _ => by rw [same]) (fun _ _ _ => by rw [same])
  refine ⟨hnext, ?_⟩
  change reg 0 t = bit (feIsZero (word u.mem (reg 0 u))) at hv
  have zero := sum_zero (negated e) (rightPoint mix e)
  rw [neg_norm] at zero
  rw [hx, hm, hz, zero] at hv
  exact hv

private theorem equiv_correct (hp : Pre (.equiv mix) e) (hr : t = run (equivSteps mix e) e) :
    Post (.equiv mix) e t ∧ reg 0 t = bit (Secp.gejEquiv (normGej (input e)) (normGej (rightPoint mix e))) := by
  -- Negate the left Jacobian point onto the local stack (224 steps).
  obtain ⟨hneg, h19, hv⟩ := equiv_neg hp rfl
  -- Add `-input e` and `rightPoint mix e` into `tmp 3..6` (13 + sum steps).
  obtain ⟨hsum, h20, hz⟩ := equiv_sum hp hneg h19 hv rfl
  -- Test whether `Z(-P + Q) = 0` (2 + 50 steps).
  obtain ⟨hzero, hbit⟩ := equiv_zero hp hsum h20 hz rfl
  -- Restore callee-saved registers and return (4 steps).
  rw [equivSteps, show ∀ n : Nat, n+293 = 224+13+n+2+50+4 by intro n; omega, run_plus,
    run_plus _ 50, run_plus (224+13+_) 2, run_plus (224+13), run_plus 224] at hr
  obtain ⟨pop, hm, hx⟩ := equiv_exit _ _ hp hzero hr
  exact ⟨finish_pop hzero hp pop hm, hx.trans hbit⟩

theorem r4s_gej_equiv_correct (e t : ArmState) (hp : Pre (.equiv false) e) (hr : t = run (equivSteps false e) e) :
    Post (.equiv false) e t ∧ reg 0 t = bit (Secp.gejEquiv (normGej (input e)) (normGej (second e))) ∧
    CoreJet.eval (.curve .gejEquiv) (pair (CurveJet.putGej (input e)) (CurveJet.putGej (second e))) =
      some (CoreJet.ofBit (reg 0 t != 0#64)) := by
  obtain ⟨post, hv⟩ := equiv_correct hp hr
  simp only [rightPoint, Bool.false_eq_true, ↓reduceIte] at hv
  refine ⟨post, hv, ?_⟩
  simp only [pair, CoreJet.eval, CurveJet.eval, decode_gej, decode_second, hv, bit_read]
  rfl

theorem r4s_gej_ge_equiv_correct (e t : ArmState) (hp : Pre (.equiv true) e) (hr : t = run (equivSteps true e) e) :
    Post (.equiv true) e t ∧ reg 0 t = bit (Secp.gejGeEquiv (normGej (input e)) (normGe (affineRhs e))) ∧
    CoreJet.eval (.curve .gejGeEquiv) (pair (CurveJet.putGej (input e)) (CurveJet.putGe (affineRhs e))) =
      some (CoreJet.ofBit (reg 0 t != 0#64)) := by
  obtain ⟨post, hv⟩ := equiv_correct hp hr
  simp only [rightPoint, lift, ↓reduceIte] at hv
  refine ⟨post, hv, ?_⟩
  simp only [pair, CoreJet.eval, CurveJet.eval, decode_gej, affineRhs, decode_ge, hv, bit_read]
  rfl

/-! ## Arbitrary-limb and branch-reachability witnesses -/

def triple (x y z : Limbs) : Gej := ((val x, val y), val z)

private theorem put_read {p : Addr} (hp : mem_legal' p 96) (x y z : Limbs) (mem : Memory) :
    point p (put p x y z mem) = triple x y z := by
  obtain ⟨h0, h1, h2⟩ := put_loads hp x y z mem; simp only [point, affine, word, triple, h0, h1, h2]

private theorem witness (k : Kind) (x y z u v w : Limbs) :
    ∃ e, Pre k e ∧ input e = triple x y z ∧ second e = triple u v w := by
  obtain ⟨e, he, h0, h1, h2, _, hsp, hm⟩ :=
    args_witness text_program k.pc 0x30000#64 0x40000#64 0x50000#64 0#64
      (put 0x30000#64 x y z (put 0x40000#64 u v w rodataMem))
  refine ⟨e, ⟨he, rodata_mem_loaded fun i hi => by
      have sub := slice (p := rodata_base) (n := rodata_size) (by decide) i 1 (by decide) hi
      rw [hm, put_frame (mem_separate'_of_mem_separate'_of_mem_subset' (by decide) sub),
        put_frame (mem_separate'_of_mem_separate'_of_mem_subset' (by decide) sub)],
    fun i => by
      cases i
      all_goals simp only [base, binary_dest, reg, stack, h0, h1, h2, hsp]
      all_goals cases k using Kind.each <;> decide,
    fun i j => by
      cases i <;> cases j
      all_goals simp only [base, binary_dest, reg, stack, h0, h1, h2, hsp]
      all_goals cases k using Kind.each <;> decide⟩,
    ?_, ?_⟩
  · have h := put_read (p := 0x30000#64) (by decide) x y z (put 0x40000#64 u v w rodataMem)
    simp only [memory_rules] at hm
    simp only [input, reg, h0, word, point, affine, load, hm] at h ⊢
    exact h
  · have h := put_read (p := 0x40000#64) (by decide) u v w rodataMem
    have same (p : Addr) (hp : mem_separate' p 32 0x30000#64 96) :
        word e.mem p = word (put 0x40000#64 u v w rodataMem) p :=
      sub_word hp.ha (by simp only [memory_rules] at hm; rw [hm, put_frame hp])
    rw [second, reg, h1, point, affine, same _ (by decide), same _ (by decide), same _ (by decide)]
    exact h

private theorem affine_witness (k : Kind) (x y z u v : Limbs) :
    ∃ e, Pre k e ∧ input e = triple x y z ∧ affineRhs e = (val u, val v) := by
  obtain ⟨e, hp, ha, hb⟩ := witness k x y z u v z; exact ⟨e, hp, ha, congrArg Prod.fst hb⟩

specialize_theorem r4s_gej_add_pre_satisfiable := witness .add
specialize_theorem r4s_gej_add_ge_pre_satisfiable := affine_witness .mixed
specialize_theorem r4s_gej_equiv_pre_satisfiable := witness (.equiv false)
specialize_theorem r4s_gej_ge_equiv_pre_satisfiable := affine_witness (.equiv true)

private def inner (k : Kind) (p q : Gej) :=
  steps (match k with | .equiv _ => Secp.gejNegate (normGej p) | _ => p) (if k.rhs = 64 then (q.1, 1) else q)

def Reaches (k : Kind) (n : Nat) :=
  ∃ e, Pre k e ∧ match k with
    | .add => steps (input e) (second e) = n
    | .mixed => steps (input e) (lift e) + 168 = n + 168
    | .equiv mix => equivSteps mix e = n + overhead mix + 293

private theorem reaches (k : Kind) (x y z u v w : Limbs) (h : inner k (triple x y z) (triple u v w) = n) :
    Reaches k n := by
  obtain ⟨e, hp, ha, hb⟩ := witness k x y z u v w
  have path : inner k (input e) (second e) = n := by rw [ha, hb]; exact h
  refine ⟨e, hp, ?_⟩
  cases k with
  | add => exact path | mixed => exact congrArg (· + 168) path
  | equiv mix => exact congrArg (fun n => n + overhead mix + 293) (by cases mix <;> exact path)

private def small (x : BitVec 32) : Limbs := ⟨x, 0, 0, 0, 0, 0, 0, 0⟩
private def minusOne : Limbs := ⟨0xfffffc2e, 0xfffffffe, -1, -1, -1, -1, -1, -1⟩
private def unitY : Kind → Limbs | .equiv _ => minusOne | _ => small 1

theorem all_branches (k : Kind) :
    Reaches k 266 ∧ (k.rhs = 96 → Reaches k 318) ∧ Reaches k 8395 ∧ Reaches k 4283 ∧ Reaches k 8513 := by
  refine ⟨reaches k (small 1) (small 1) (small 0) (small 0) (small 1) (small 1) ?_,
    fun h => reaches k (small 0) (unitY k) (small 1) (small 1) (small 0) (small 0) ?_,
    reaches k (small 0) (unitY k) (small 1) (small 0) (small 1) (small 1) ?_,
    reaches k (small 0) (unitY k) (small 1) (small 0) minusOne (small 1) ?_,
    reaches k (small 0) (unitY k) (small 1) (small 1) (small 1) (small 1) ?_⟩
  all_goals cases k using Kind.each
  all_goals first | decide +kernel | contradiction

end SimplicityBin.Secp256k1Add
