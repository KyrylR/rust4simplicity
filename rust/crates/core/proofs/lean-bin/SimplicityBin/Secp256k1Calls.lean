import SimplicityCore.Spec.Jets.Secp256k1Curve

import SimplicityBin.Secp256k1Mul

/-! # Stack frames and field calls shared by the linked point routines

A place is a byte offset within an ABI region.
Each field occupies an aligned 32-byte slot outside the saved registers and the child frame.
A field call checks the argument registers and updates just the destination slot. -/

namespace SimplicityBin.Secp256k1Curve

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.SHA256

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Addr := BitVec 64
abbrev reg (i : BitVec 5) (s : ArmState) := r (.GPR i) s
abbrev off (n : Nat) := BitVec.ofNat 64 n
def word (m : Memory) (p : Addr) := val (load p m)

inductive Caller | neg | curve | dbl deriving DecidableEq

/-- The child frame starts at offset zero, below local values and saved registers. -/
structure PointLayout where
  pc : Addr
  child : Nat
  locals : Nat
  saves : Nat := 32
  left : Nat := 96
  rhs : Nat := 0
  out : Nat := 96
  leftReg : BitVec 5 := 20
  rightReg : BitVec 5 := 21
  workReg : BitVec 5 := 31

def PointLayout.savedOffset (l : PointLayout) := l.child + l.locals
def PointLayout.depth (l : PointLayout) := l.savedOffset + l.saves

def Caller.layout : Caller → PointLayout
  | .neg => { pc := entry_r4s_gej_negate, child := 32, locals := 0 }
  | .curve => { pc := entry_r4s_ge_is_on_curve, child := 160, locals := 256,
                left := 64, out := 0, leftReg := 19 }
  | .dbl => { pc := entry_r4s_gej_double, child := 160, locals := 352 }

abbrev Caller.pc (c : Caller) := c.layout.pc
abbrev Caller.depth (c : Caller) := c.layout.depth

variable {e s t : ArmState}

theorem slice {p : Addr} {n : Nat} (h : mem_legal' p n) (i k : Nat)
    (hk : 0 < k) (hi : i + k ≤ n) : mem_subset' (p + off i) k p n := by
  simp only [mem_subset'.iff_omega, mem_legal'.iff_omega, off, toNat_add, toNat_ofNat] at h ⊢
  omega

theorem apart {p : Addr} {n : Nat} (h : mem_legal' p n) (i j k l : Nat)
    (hk : 0 < k) (hl : 0 < l) (hi : i + k ≤ n) (hj : j + l ≤ n) (hd : i + k ≤ j ∨ j + l ≤ i) :
    mem_separate' (p + off i) k (p + off j) l := by
  unfold off
  sep_omega h

theorem separate_sub {p q d : Addr} {n k l : Nat} (h : mem_separate' p n q k) (hs : mem_subset' d l q k) :
    mem_separate' p n d l := (mem_separate'_of_mem_separate'_of_mem_subset' h.symm hs).symm

theorem sub_word {m m' : Memory} {p : Addr} (h : mem_legal' p 32)
    (he : Memory.read_bytes 32 p m = Memory.read_bytes 32 p m') : word m p = word m' p := by
  have same (i : Nat) (hi : i + 4 ≤ 32) :
      Memory.read_bytes 4 (p + off i) m = Memory.read_bytes 4 (p + off i) m' :=
    (Memory.read_bytes_eq_extractLsBytes_sub_of_mem_subset' he (slice h i 4 (by decide) hi)).trans
      (Memory.read_bytes_eq_extractLsBytes_sub_of_mem_subset' rfl (slice h i 4 (by decide) hi)).symm

  have h0 := same 0 (by decide)
  rw [show off 0 = 0#64 by rfl, BitVec.add_zero] at h0
  apply congrArg val
  simp only [load, Limbs.mk.injEq]
  exact ⟨h0, same 4 (by decide), same 8 (by decide), same 12 (by decide), same 16 (by decide),
    same 20 (by decide), same 24 (by decide), same 28 (by decide)⟩

inductive Op | norm | neg | add | sq | mul deriving DecidableEq

structure FieldLayout where
  pc : Addr
  steps : Nat
  spill : Nat
  out : BitVec 5

def Op.layout : Op → FieldLayout
  | .norm => ⟨entry_r4s_fe_normalize, 47, 16, 1⟩
  | .neg => ⟨entry_r4s_fe_negate, 109, 32, 1⟩
  | .add => ⟨entry_r4s_fe_add, 171, 160, 2⟩
  | .sq => ⟨entry_r4s_fe_square, 404, 96, 1⟩
  | .mul => ⟨entry_r4s_fe_multiply, 404, 96, 2⟩

abbrev Op.pc (op : Op) := op.layout.pc
abbrev Op.steps (op : Op) := op.layout.steps
abbrev Op.spill (op : Op) := op.layout.spill
abbrev Op.out (op : Op) := op.layout.out

def Op.eval (op : Op) (x y : Nat) : Nat :=
  match op with
  | .norm => feNorm x
  | .neg => feNeg x
  | .add => feAdd x y
  | .sq => feSqr x
  | .mul => feMul x y

def Op.rhs (op : Op) : BitVec 5 := if op.out = 2 then 1 else 0

theorem field (op : Op) (hp : WritePre text_program op.pc op.out op.spill s)
    (hy : mem_separate' (reg op.rhs s) 32 (stack s op.spill) op.spill) (hr : t = run op.steps s) :
    Returns s t ∧ MEM_UNCHANGED_EXCEPT [(reg op.out s, 32), (stack s op.spill, op.spill)] (t,s) ∧
    word t.mem (reg op.out s) = op.eval (arg s 0) (arg s op.rhs) := by
  cases op
  · obtain ⟨ha, hb, hc, _⟩ := r4s_fe_normalize_correct s t hp hr
    exact ⟨ha, hb, hc⟩
  · obtain ⟨ha, hb, hc, _⟩ := r4s_fe_negate_correct s t hp hr
    exact ⟨ha, hb, hc⟩
  · obtain ⟨ha, hb, hc, _⟩ := r4s_fe_add_correct s t hp hy hr
    exact ⟨ha, hb, hc⟩
  · obtain ⟨ha, hb, hc⟩ := Secp256k1Mul.kernel_result
      ⟨Secp256k1Mul.prologues.2, Secp256k1Mul.bodies.2, Secp256k1Mul.branches.2⟩ Secp256k1Mul.tails.2 hp hy hr
    exact ⟨ha, hc, (congrArg val hb).trans (Secp256k1Mul.result_val _ _)⟩
  · obtain ⟨ha, hb, hc⟩ := Secp256k1Mul.kernel_result
      ⟨Secp256k1Mul.prologues.1, Secp256k1Mul.bodies.1, Secp256k1Mul.branches.1⟩ Secp256k1Mul.tails.1 hp hy hr
    exact ⟨ha, hc, (congrArg val hb).trans (Secp256k1Mul.result_val _ _)⟩

def clear (p : Addr) (m : Memory) :=
  Memory.write_bytes 16 p 0#128 (Memory.write_bytes 16 (p + 16#64) 0#128 m)

def bit (b : Bool) : Addr := if b then 1 else 0

def Restored (e s : ArmState) (pc : Addr) : Prop :=
  r .PC s = pc ∧ r .ERR s = .None ∧ s.program = e.program ∧ (∀ f, f ∉ volatile → r f s = r f e)

theorem Restored.sp {p : Addr} (hr : Restored e s p) : reg 31 s = reg 31 e :=
  let ⟨_, _, _, regs⟩ := hr
  regs _ (by decide)

theorem Restored.entry {pc p : Addr} (hr : Restored e s p) (he : Entry text_program pc e) :
    Entry text_program p s :=
  let ⟨pc, err, program, _⟩ := hr
  ⟨pc, program.trans he.program, sp_aligned_of_sp hr.sp he.sp_aligned, err⟩

theorem Restored.returns {p : Addr} (hr : Restored e s p) (ht : Returns s t) : Returns e t :=
  let ⟨_, _, program, restored⟩ := hr
  let ⟨err, ret, prog, kept⟩ := ht
  ⟨err, ret.trans (restored _ (by decide)), prog.trans program,
    fun f h => (kept f h).trans (restored f h)⟩

def affine (a : Addr) (m : Memory) : Ge := (word m a, word m (a + 32#64))
def point (a : Addr) (m : Memory) : Gej := (affine a m, word m (a + 64#64))

def normGe (a : Ge) : Ge := (feNorm a.1, feNorm a.2)
def normGej (a : Gej) : Gej := (normGe a.1, feNorm a.2)
def input (s : ArmState) := point (reg 0 s) s.mem

theorem read_word (m : Memory) (p : Addr) : SecpJet.read (SecpJet.write (word m p)) = word m p := read_val _

theorem decode_ge (m : Memory) (p : Addr) : CurveJet.affine (CurveJet.putGe (affine p m)) = normGe (affine p m) := by
  simp only [CurveJet.affine, CurveJet.putGe, CurveJet.field, affine, read_word, normGe]

theorem decode_gej (e : ArmState) : CurveJet.jacobian (CurveJet.putGej (input e)) = normGej (input e) := by
  simp only [CurveJet.jacobian, CurveJet.putGej, CurveJet.field, input, point, decode_ge, read_word, normGej]

theorem sq_norm (x : Nat) : feSqr (feNorm x) = feSqr x := by simp only [feSqr, feNorm, Nat.mul_mod_mod, Nat.mod_mul_mod]
theorem mul_norm_left (x y : Nat) : feMul (feNorm x) y = feMul x y := by simp only [feMul, feNorm, Nat.mod_mul_mod]
theorem mul_norm_right (x y : Nat) : feMul x (feNorm y) = feMul x y := by simp only [feMul, feNorm, Nat.mul_mod_mod]

def put (p : Addr) (x y z : Limbs) (m : Memory) :=
  store p x (store (p + 32#64) y (store (p + 64#64) z m))

theorem put_loads {p : Addr} (hp : mem_legal' p 96) (x y z : Limbs) (mem : Memory) :
    load p (put p x y z mem) = x ∧ load (p + 32#64) (put p x y z mem) = y ∧
      load (p + 64#64) (put p x y z mem) = z := by
  have hyx : mem_separate' (p + 32#64) 32 p 32 := by mem_omega
  have hzx : mem_separate' (p + 64#64) 32 p 32 := by mem_omega
  have hzy : mem_separate' (p + 64#64) 32 (p + 32#64) 32 := by mem_omega
  exact ⟨by rw [put, load_store hyx.hb], by rw [put, load_other hyx, load_store hyx.ha],
    by rw [put, load_other hzx, load_other hzy, load_store hzx.ha]⟩

theorem put_frame {p q : Addr} {n : Nat} (h : mem_separate' q n p 96) (x y z : Limbs) (mem : Memory) :
    Memory.read_bytes n q (put p x y z mem) = Memory.read_bytes n q mem := by
  have sep (i : Nat) (hi : i + 32 ≤ 96) := separate_sub h (slice h.hb i 32 (by decide) hi)
  have h0 := sep 0 (by decide)
  rw [show off 0 = 0#64 by rfl, BitVec.add_zero] at h0
  rw [put, store_frame h0, store_frame (sep 32 (by decide)), store_frame (sep 64 (by decide))]

def Coordinates (e : ArmState) (x y z : Limbs) :=
  load (reg 0 e) e.mem = x ∧ load (reg 0 e + 32#64) e.mem = y ∧ load (reg 0 e + 64#64) e.mem = z

namespace Calls

-- Index by arity so a binary contract cannot be used for a unary entry.
inductive Mode : Bool → Type
  | single (c : Caller) : Mode true
  | add : Mode false
  | mixed : Mode false
  | equiv (mixed : Bool) : Mode false
  deriving DecidableEq

variable {unary : Bool}
inductive Block | lhs | rhs | out | work | ro | code deriving DecidableEq

def Mode.layout : Mode unary → PointLayout
  | .single c => c.layout
  | .add => { pc := entry_r4s_gej_add, child := 544, locals := 768, saves := 48, rhs := 96, out := 128 }
  | .mixed => { pc := entry_r4s_gej_add_ge, child := 1360, locals := 96, saves := 48, rhs := 64,
                out := 128, leftReg := 21, rightReg := 20, workReg := 22 }
  | .equiv mix =>
    { pc := if mix then entry_r4s_gej_ge_equiv else entry_r4s_gej_equiv
      child := if mix then 1504 else 1360
      locals := 224, rhs := if mix then 64 else 96, out := 0 }

abbrev Mode.pc (k : Mode unary) := k.layout.pc
abbrev Mode.rhs (k : Mode unary) := k.layout.rhs
abbrev Mode.child (k : Mode unary) := k.layout.child
abbrev Mode.depth (k : Mode unary) := k.layout.depth
theorem Mode.depth_eq (k : Mode unary) : k.depth = k.child + k.layout.locals + k.layout.saves := rfl

def Mode.dest (_k : Mode unary) : BitVec 5 := if unary then 1 else 2

def size (k : Mode unary) : Block → Nat
  | .lhs => k.layout.left | .rhs => k.rhs | .out => k.layout.out
  | .work => k.depth | .ro => rodata_size | .code => text_size
def base (k : Mode unary) (e : ArmState) : Block → Addr
  | .lhs => reg 0 e | .rhs => reg 1 e | .out => reg k.dest e
  | .work => stack e k.depth | .ro => rodata_base | .code => text_base

structure Pre (k : Mode unary) (e : ArmState) : Prop extends Entry text_program k.pc e where
  image : RodataLoaded e
  legal : ∀ a, mem_legal' (base k e a) (size k a)
  sep : ∀ a b, a ≠ b → 0 < size k a → 0 < size k b →
    mem_separate' (base k e a) (size k a) (base k e b) (size k b)

def Outside (k : Mode unary) (e : ArmState) (p : Addr) (n : Nat) :=
  mem_separate' p n (stack e k.depth) k.depth ∧ (0 < k.layout.out → mem_separate' p n (reg k.dest e) k.layout.out)

def Frame (k : Mode unary) (e s : ArmState) :=
  ∀ n p, Outside k e p n → Memory.read_bytes n p s.mem = Memory.read_bytes n p e.mem

variable {k : Mode unary} {u : ArmState} {n l : Nat} {pc p : Addr}

theorem positive (k : Mode unary) : 0 < k.child ∧ 0 < k.layout.saves ∧ 0 < k.depth := by
  cases k with
  | single c => cases c <;> decide
  | equiv mix => cases mix <;> decide
  | add | mixed => decide

theorem Pre.outside (hp : Pre k e) (a : Block) (hw : a ≠ .work) (ho : a ≠ .out)
    (hn : 0 < size k a) : Outside k e (base k e a) (size k a) :=
  ⟨hp.sep a .work hw hn (positive k).2.2, hp.sep a .out ho hn⟩

/-! ## Byte ranges, call frames, and field call sites -/

abbrev Place := Block × Nat
def addr (k : Mode unary) (e : ArmState) (x : Place) := base k e x.1 + off x.2
def Fits (k : Mode unary) (x : Place) (n : Nat) := 0 < n ∧ x.2 + n ≤ size k x.1
def Apart (x : Place) (n : Nat) (y : Place) (l : Nat) :=
  x.1 ≠ y.1 ∨ x.2 + n ≤ y.2 ∨ y.2 + l ≤ x.2
instance (k : Mode unary) (x : Place) (n : Nat) : Decidable (Fits k x n) := by
  unfold Fits
  infer_instance
instance (x : Place) (n : Nat) (y : Place) (l : Nat) : Decidable (Apart x n y l) := by
  unfold Apart
  infer_instance

variable {x y d : Place}

theorem Pre.sub (hp : Pre k e) (hx : Fits k x n) :
    mem_subset' (addr k e x) n (base k e x.1) (size k x.1) := slice (hp.legal _) _ _ hx.1 hx.2

theorem Pre.distinct (hp : Pre k e) (hx : Fits k x n) (hy : Fits k y l) (h : Apart x n y l) :
    mem_separate' (addr k e x) n (addr k e y) l := by
  obtain ⟨hn, hi⟩ := hx
  obtain ⟨hl, hj⟩ := hy
  by_cases he : x.1 = y.1
  · unfold addr
    rw [he] at hi ⊢
    exact apart (hp.legal _) _ _ _ _ hn hl hi hj (h.resolve_left (fun hn => hn he))
  · exact (hp.sep _ _ he (by omega) (by omega)).of_subset'_of_subset' (hp.sub ⟨hn, hi⟩) (hp.sub ⟨hl, hj⟩)

abbrev a (i : Nat) : Place := (.lhs, 32*i)
abbrev b (i : Nat) : Place := (.rhs, 32*i)
abbrev out (i : Nat) : Place := (.out, 32*i)
abbrev lit (i : Nat) : Place := (.ro, 32*i)
abbrev tmp (k : Mode unary) (i : Nat) : Place := (.work, k.child + 32*i)
abbrev saves (k : Mode unary) : Place := (.work, k.layout.savedOffset)
abbrev below : Place := (.work, 0)
def sp (k : Mode unary) (e : ArmState) := stack e k.depth + off k.child
def saved (k : Mode unary) (e : ArmState) := addr k e (saves k)

theorem sp_eq (k : Mode unary) (e : ArmState) : sp k e = reg 31 e - off (k.layout.locals + k.layout.saves) := by
  unfold sp stack reg off
  rw [Mode.depth_eq, Nat.add_assoc, Nat.add_comm k.child, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem saved_eq (k : Mode unary) (e : ArmState) : saved k e = sp k e + off k.layout.locals := by
  simp only [saved, addr, base, sp, Mode.child, PointLayout.savedOffset, off, BitVec.ofNat_add, BitVec.add_assoc]

theorem child_eq (h : reg 31 s = sp k e) (hn : n ≤ k.child) :
    stack s n = addr k e (.work, k.child - n) := by
  change reg 31 s - off n = stack e k.depth + off (k.child - n)
  have he : off (k.child - n) + off n = off k.child := by rw [off, off, ← BitVec.ofNat_add, Nat.sub_add_cancel hn]
  rw [h, sp, ← he, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem fit_save (k : Mode unary) : Fits k (saves k) k.layout.saves := ⟨(positive k).2.1, Nat.le_refl _⟩

theorem fit_below (k : Mode unary) : Fits k below k.child := by
  refine ⟨(positive k).1, ?_⟩
  simp [size, Mode.depth_eq]
  omega

theorem Outside.write (h : Outside k e p n) (hp : Pre k e) (hd : Fits k d l)
    (hw : d.1 = .work ∨ d.1 = .out) : mem_separate' p n (addr k e d) l := by
  apply separate_sub _ (hp.sub hd)
  rcases hw with he | he
  · exact he ▸ h.1
  · have hle := hd.2
    rw [he] at hle ⊢
    exact h.2 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hd.1 (Nat.le_add_left _ _)) hle)

theorem Frame.image (hf : Frame k e s) (hp : Pre k e) : RodataLoaded s := fun i hi => by
  have sub := slice (hp.legal .ro) i 1 (by decide) hi
  have h := hp.outside .ro (by decide) (by decide) (by simp [size, rodata_size])
  exact (hf _ _ ⟨mem_separate'_of_mem_separate'_of_mem_subset' h.1 sub,
    fun ho => mem_separate'_of_mem_separate'_of_mem_subset' (h.2 ho) sub⟩).trans (hp.image i hi)

def spill {v : Bool} (k : Mode v) (e : ArmState) : Memory :=
  let p := saved k e
  match k with
  | .single c =>
    let m := match c with
      | .neg => Memory.write_bytes 8 p (reg 30 e) e.mem
      | .curve => Memory.write_bytes 8 p (reg 29 e) e.mem
      | .dbl => Memory.write_bytes 16 p (reg 30 e ++ reg 29 e) e.mem
    Memory.write_bytes 16 (p + 16#64) (reg 19 e ++ (if c = .curve then reg 30 e else reg 20 e)) m
  | .add => Memory.write_bytes 16 (p + 32#64) (reg 19 e ++ reg 20 e) <|
      Memory.write_bytes 16 (p + 16#64) (reg 21 e ++ reg 30 e) <| Memory.write_bytes 8 p (reg 29 e) e.mem
  | .mixed => Memory.write_bytes 16 (p + 32#64) (reg 19 e ++ reg 20 e) <|
      Memory.write_bytes 16 (p + 16#64) (reg 21 e ++ reg 22 e) <| Memory.write_bytes 8 p (reg 30 e) e.mem
  | .equiv _ => Memory.write_bytes 16 (p + 16#64) (reg 19 e ++ reg 20 e) <| Memory.write_bytes 8 p (reg 30 e) e.mem

def Saved (k : Mode unary) (e : ArmState) (m : Memory) :=
  ∀ n p, mem_subset' p n (saved k e) k.layout.saves → Memory.read_bytes n p m = Memory.read_bytes n p (spill k e)

theorem spill_other (h : mem_separate' p n (saved k e) k.layout.saves) :
    Memory.read_bytes n p (spill k e) = Memory.read_bytes n p e.mem := by
  cases k
  case' single c => cases c
  case' equiv mix => cases mix
  all_goals
    simp only [Mode.layout, Caller.layout] at h
    mem_simp [spill, Mode.layout, Caller.layout, off, rdn_wr_sep_ab h, rdn_wr_sep_a h, Nat.le_refl, Nat.reduceSub]

def changed {v : Bool} (k : Mode v) :=
  let extra : List StateField := match k with
    | .add => [.GPR 21]
    | .mixed => [.GPR 21, .GPR 22]
    | _ => []
  [StateField.GPR 19, .GPR 20, .GPR 30, .GPR 31] ++ extra ++ volatile

def Preserve (s t : ArmState) := ∀ f, f ∉ StateField.GPR 30 :: volatile → r f t = r f s

theorem Preserve.trans (h₁ : Preserve s u) (h₂ : Preserve u t) : Preserve s t :=
  fun f h => (h₂ f h).trans (h₁ f h)

theorem _root_.SimplicityBin.Secp256k1Arith.Returns.preserve (ht : Returns u t) : Preserve u t :=
  fun f h => ht.regs f (fun hh => h (.tail _ hh))

structure Ctx (k : Mode unary) (e s : ArmState) (pc : Addr) : Prop where
  entry : Entry text_program pc s
  sp : reg 31 s = SimplicityBin.Secp256k1Curve.Calls.sp k e
  regs : ∀ f, f ∉ changed k → r f s = r f e
  save : Saved k e s.mem
  frame : Frame k e s

theorem start (hp : Pre k e) (he : r .PC s = pc ∧ r .ERR s = .None ∧ s.program = e.program ∧
    reg 31 s = sp k e ∧ s.mem = spill k e ∧ (∀ f, f ∉ changed k → r f s = r f e)) : Ctx k e s pc := by
  obtain ⟨hpc, err, pg, hsp, hm, regs⟩ := he
  have halign := stack_aligned (hsp.trans (sp_eq k e)) hp.sp_aligned
    (by
      cases k with
      | single c => cases c <;> decide
      | equiv mix => cases mix <;> decide
      | add | mixed => decide)

  refine ⟨⟨hpc, pg.trans hp.program, halign, err⟩, hsp, regs, ?_, ?_⟩
  · rw [hm]
    exact fun _ _ _ => rfl
  · intro n p ho
    rw [hm]
    exact spill_other (separate_sub ho.1 (hp.sub (fit_save k)))

def Change (k : Mode unary) (e : ArmState) (d : Place) (l : Nat) (m m' : Memory) :=
  ∀ n p, mem_separate' p n (addr k e d) l → mem_separate' p n (addr k e below) k.child →
    Memory.read_bytes n p m' = Memory.read_bytes n p m

def Writable (k : Mode unary) (d : Place) (l : Nat) :=
  Fits k d l ∧ (d.1 = .work ∨ d.1 = .out) ∧ Apart d l (saves k) k.layout.saves

instance (k : Mode unary) (d : Place) (l : Nat) : Decidable (Writable k d l) := by
  unfold Writable
  infer_instance

theorem Ctx.next (hs : Ctx k e s pc) {pc' : Addr}
    (he : Entry text_program pc' t) (hr : Preserve s t)
    (hsave : ∀ n p, mem_subset' p n (saved k e) k.layout.saves →
      Memory.read_bytes n p t.mem = Memory.read_bytes n p s.mem)
    (hf : ∀ n p, Outside k e p n → Memory.read_bytes n p t.mem = Memory.read_bytes n p s.mem) : Ctx k e t pc' :=
  have sub : ∀ f ∈ StateField.GPR 30 :: volatile, f ∈ changed k := by
    cases k <;> simp only [changed] <;> decide
  ⟨he, (hr _ (by decide)).trans hs.sp,
   fun f h => (hr f (not_mem_of_subset sub h)).trans (hs.regs f h),
   fun n p h => (hsave n p h).trans (hs.save n p h), fun n p h => (hf n p h).trans (hs.frame n p h)⟩

theorem Ctx.call (hs : Ctx k e s pc) (hp : Pre k e) (hu : Entry text_program p u)
    (hr : Preserve s u) (ht : Returns u t) (hc : Change k e d l s.mem t.mem) (hw : Writable k d l) :
    Ctx k e t (reg 30 u) :=
  hs.next (ht.entry hu) (hr.trans ht.preserve)
    (fun _ _ h => hc _ _ (mem_separate'_of_mem_separate'_of_mem_subset' (hp.distinct hw.1 (fit_save _) hw.2.2).symm h)
      (mem_separate'_of_mem_separate'_of_mem_subset'
        (hp.distinct (fit_save _) (fit_below _) (.inr (.inr (by simp [Mode.child, PointLayout.savedOffset])))) h))
    (fun _ _ h => hc _ _ (h.write hp hw.1 hw.2.1) (separate_sub h.1 (hp.sub (fit_below _))))

def popRegs {v : Bool} (k : Mode v) : List StateField :=
  match k with
  | .single _ | .add => .GPR 29 :: changed k
  | .mixed | .equiv _ => changed k

def Pop {v : Bool} (k : Mode v) (e s t : ArmState) (pc : Addr) : Prop :=
  r .PC t = pc ∧ r .ERR t = .None ∧ t.program = s.program ∧
  reg 31 t = reg 31 s + off (k.layout.locals + k.layout.saves) ∧ reg 30 t = reg 30 e ∧
  reg 19 t = reg 19 e ∧ reg 20 t = reg 20 e ∧
  (match k with
   | .single _ => reg 29 t = reg 29 e
   | .add => reg 21 t = reg 21 e ∧ reg 29 t = reg 29 e
   | .mixed => reg 21 t = reg 21 e ∧ reg 22 t = reg 22 e
   | .equiv _ => True) ∧
  (∀ f, f ∉ popRegs k → r f t = r f s)

theorem Pop.restore {v : Bool} {k : Mode v} (h : Pop k e s t p) (hs : Ctx k e s pc) (hp : Pre k e) :
    Restored e t p := by
  obtain ⟨hpc, err, pg, hsp, h30, h19, h20, more, hr⟩ := h
  rw [hs.sp, sp_eq, BitVec.sub_add_cancel] at hsp
  refine ⟨hpc, err, pg.trans (hs.entry.program.trans hp.program.symm), fun f hf => ?_⟩

  by_cases hh : f ∈ popRegs k
  · cases k <;> simp [popRegs, changed, hf] at hh more
    · rcases hh with rfl | rfl | rfl | rfl | rfl <;> assumption
    · obtain ⟨h21, h29⟩ := more
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · obtain ⟨h21, h22⟩ := more
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rcases hh with rfl | rfl | rfl | rfl <;> assumption
  · exact (hr f hh).trans (hs.regs f (fun hn => hh (by cases k <;> first | exact .tail _ hn | exact hn)))

theorem entry_of (hs : Entry text_program pc s) (hpc : r .PC t = p) (herr : r .ERR t = .None)
    (pg : t.program = s.program) (hr : Preserve s t) : Entry text_program p t :=
  ⟨hpc, pg.trans hs.program, sp_aligned_of_sp (hr _ (by decide)) hs.sp_aligned, herr⟩

abbrev Values := Place → Nat
def initial (k : Mode unary) (e : ArmState) : Values := fun x => word e.mem (addr k e x)

theorem first_word (k : Mode unary) (e : ArmState) : initial k e (a 0) = word e.mem (reg 0 e) := by
  change word _ (reg 0 e + 0#64) = _
  rw [BitVec.add_zero]
theorem second_word (k : Mode unary) (e : ArmState) : initial k e (a 1) = word e.mem (reg 0 e + 32#64) := rfl
theorem third_word (k : Mode unary) (e : ArmState) : initial k e (a 2) = word e.mem (reg 0 e + 64#64) := rfl

def updateSlot (m : Values) (op : Op) (x y d : Place) : Values := fun i => if i = d then op.eval (m x) (m y) else m i

def Valid (k : Mode unary) (x : Place) := Fits k x 32 ∧
  (x.1 = .work → k.child ≤ x.2 ∧ x.2 + 32 ≤ k.layout.savedOffset) ∧ x.2 % 32 = (if x.1 = .work then k.child % 32 else 0)

instance (k : Mode unary) (x : Place) : Decidable (Valid k x) := by
  unfold Valid
  infer_instance

def Mode.active {v : Bool} : Mode v → Prop | .equiv _ => False | _ => True

def Pins {v : Bool} (k : Mode v) (e s : ArmState) : Prop :=
  match k with
  | .single c => reg 19 s = (if c = .curve then reg 0 e else reg 1 e) ∧
      reg 20 s = (if c = .curve then reg 20 e else reg 0 e)
  | .add => reg 19 s = reg 2 e ∧ reg 20 s = reg 0 e ∧ reg 21 s = reg 1 e
  | .mixed => reg 19 s = reg 2 e ∧ reg 21 s = reg 0 e ∧ reg 20 s = reg 1 e ∧ reg 22 s = sp k e
  | .equiv _ => True

structure Live (k : Mode unary) (e s : ArmState) (pc : Addr) (m : Values) : Prop extends Ctx k e s pc where
  pins : Pins k e s
  slots : ∀ x, Valid k x → word s.mem (addr k e x) = m x

variable {m : Values} {op : Op}

theorem Pins.move (h : Pins k e s) (hr : Preserve s t) : Pins k e t := by
  cases k <;> simp only [Pins, hr (.GPR 19) (by decide), hr (.GPR 20) (by decide),
    hr (.GPR 21) (by decide), hr (.GPR 22) (by decide), reg] at h ⊢ <;> exact h

theorem Valid.distinct (hx : Valid k x) (hy : Valid k y) (hne : x ≠ y) : Apart x 32 y 32 := by
  by_cases h : x.1 = y.1
  · have hne' : x.2 ≠ y.2 := fun he => hne (Prod.ext h he)
    have hi := hx.2.2
    rw [h] at hi
    have := hy.2.2
    right
    omega
  · exact .inl h

theorem Valid.child (hx : Valid k x) (hn : n ≤ k.child) : Apart x 32 (.work, k.child - n) n := by
  by_cases he : x.1 = .work
  · exact .inr (.inr (Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel hn)) (hx.2.1 he).1))
  · exact .inl he

theorem Valid.save (hx : Valid k x) : Apart x 32 (saves k) k.layout.saves := by
  by_cases he : x.1 = .work
  · exact .inr (.inl (hx.2.1 he).2)
  · exact .inl he

theorem Change.keep {m₁ m₂ : Memory} (hc : Change k e d 32 m₁ m₂) (hp : Pre k e)
    (hx : Valid k x) (hd : Valid k d) (hne : x ≠ d) : word m₂ (addr k e x) = word m₁ (addr k e x) :=
  sub_word (hp.sub hx.1).ha (hc _ _ (hp.distinct hx.1 hd.1 (hx.distinct hd hne))
    (hp.distinct hx.1 (fit_below _) (by simpa only [Nat.sub_self] using hx.child (Nat.le_refl k.child))))

theorem live (hs : Ctx k e s pc) (hp : Pre k e) (h : Pins k e s) (hm : s.mem = spill k e) :
    Live k e s pc (initial k e) :=
  ⟨hs, h, fun i hi => by
    rw [hm]
    exact sub_word (hp.sub hi.1).ha (spill_other (hp.distinct hi.1 (fit_save _) hi.save))⟩

def working {v} (k : Mode v) (s : ArmState) (x : Place) : Addr :=
  match x.1 with
  | .lhs => reg k.layout.leftReg s + off x.2
  | .rhs => reg k.layout.rightReg s + off x.2
  | .out => reg 19 s + off x.2
  | .work => reg k.layout.workReg s + off (x.2 - k.child)
  | .ro => rodata_base + off x.2 | .code => text_base + off x.2

theorem Live.address (h : Live k e s pc m) (hx : Valid k x) (active : k.active) :
    working k s x = addr k e x := by
  have eq := h.pins
  have fit := hx.1.2

  cases he : x.1 <;> simp only [working, addr, he, base] at fit ⊢
  · apply congrArg (· + off x.2)
    cases k with
    | single c => cases c <;> first | exact eq.2 | exact eq.1
    | add | mixed => exact eq.2.1
    | equiv => contradiction

  · apply congrArg (· + off x.2)
    cases k with
    | single c => cases c <;> change _ + 32 ≤ 0 at fit <;> omega
    | add => exact eq.2.2
    | mixed => exact eq.2.2.1
    | equiv => contradiction

  · apply congrArg (· + off x.2)
    cases k with
    | single c =>
      cases c with
      | neg | dbl => exact eq.1
      | curve =>
        change _ + 32 ≤ 0 at fit
        omega
    | add | mixed => exact eq.1
    | equiv => contradiction

  · have hw : reg k.layout.workReg s = sp k e := by
      cases k with
      | mixed =>
        obtain ⟨_, _, _, work⟩ := eq
        exact work
      | single c => cases c <;> exact h.sp
      | add | equiv => exact h.sp
    rw [hw, sp, BitVec.add_assoc, off, off, ← BitVec.ofNat_add, Nat.add_sub_of_le (hx.2.1 he).1]

def initDest (_k : Mode unary) (op : Op) (d : Place) (p : Addr) (m : Memory) :=
  if op.spill = 96 ∧ (unary = true ∨ d.1 = .work) then
    if unary = false ∧ d.2 ≥ Mode.add.child + 32 * 16 then
      Memory.write_bytes 8 p 0#64 <| Memory.write_bytes 8 (p + 8#64) 0#64 <|
      Memory.write_bytes 8 (p + 16#64) 0#64 <| Memory.write_bytes 8 (p + 24#64) 0#64 m
    else Secp256k1Curve.clear p m
  else m

theorem init_change (op : Op) (k : Mode unary) (e : ArmState) (d : Place) (m : Memory) :
    Change k e d 32 m (initDest k op d (addr k e d) m) := fun n p h _ => by
  unfold initDest
  split
  · split <;> mem_simp [Secp256k1Curve.clear, rdn_wr_sep_ab h, rdn_wr_sep_a h, Nat.le_refl]
  · rfl

def Site (k : Mode unary) (pc : Addr) (n : Nat) (op : Op) (x y d : Place) : Prop :=
  ∀ s0 sf, Entry text_program pc s0 → sf = run n s0 →
    r .PC sf = op.pc ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = pc + off (4*n) ∧ reg 0 sf = working k s0 x ∧
    reg op.rhs sf = working k s0 y ∧ reg op.out sf = working k s0 d ∧
    sf.mem = initDest k op d (working k s0 d) s0.mem ∧ Preserve s0 sf

def Safe (k : Mode unary) (op : Op) (x y d : Place) :=
  Valid k x ∧ Valid k y ∧ Valid k d ∧ (d.1 = .work ∨ d.1 = .out) ∧ x ≠ d ∧ y ≠ d ∧ op.spill ≤ k.child
instance (k : Mode unary) (op : Op) (x y d : Place) : Decidable (Safe k op x y d) := by
  unfold Safe
  infer_instance

/-- Translate one field call to caller addresses, including the callee's two write regions. -/
theorem field_at {x y d : Addr} (he : Entry text_program op.pc u)
    (hx : reg 0 u = x) (hy : reg op.rhs u = y) (hd : reg op.out u = d)
    (sx : mem_separate' x 32 (stack u op.spill) op.spill)
    (sy : mem_separate' y 32 (stack u op.spill) op.spill)
    (sd : mem_separate' d 32 (stack u op.spill) op.spill) (hr : t = run op.steps u) :
    Returns u t ∧
    (∀ n p, mem_separate' p n d 32 → mem_separate' p n (stack u op.spill) op.spill →
      Memory.read_bytes n p t.mem = Memory.read_bytes n p u.mem) ∧
    word t.mem d = op.eval (word u.mem x) (word u.mem y) := by
  subst hx hy hd
  obtain ⟨ret, hf, hv⟩ := field op ⟨he, sx, sd.symm⟩ sy hr
  exact ⟨ret, fun n p h₁ h₂ => by simpa only [memory_rules] using hf n p (pairwiseSeparate_three h₁ h₂ sd), hv⟩

theorem Live.advance (hs : Live k e s pc m) (hp : Pre k e)
    (he : Entry text_program op.pc u) (hr : Preserve s u)
    (hx : reg 0 u = addr k e x) (hy : reg op.rhs u = addr k e y)
    (hd : reg op.out u = addr k e d) (hm : Change k e d 32 s.mem u.mem)
    (ht : t = run op.steps u) (safe : Safe k op x y d := by decide) :
    Live k e t (reg 30 u) (updateSlot m op x y d) := by
  obtain ⟨vx, vy, vd, hw, nx, ny, le⟩ := safe
  have pos : 0 < op.spill := by cases op <;> decide
  have hc := child_eq ((hr _ (by decide)).trans hs.sp) le
  have sep {i : Place} (hi : Valid k i) : mem_separate' (addr k e i) 32 (stack u op.spill) op.spill := by
    rw [hc]
    exact hp.distinct hi.1 ⟨pos, by
      simp only [size, Mode.depth_eq]
      omega⟩ (hi.child le)

  obtain ⟨ret, hf, hv⟩ := field_at he hx hy hd (sep vx) (sep vy) (sep vd) ht
  have eff : Change k e d 32 s.mem t.mem := fun n p ho hb => by
    refine (hf n p ho ?_).trans (hm _ _ ho hb)
    rw [hc]
    simp only [addr, base, off, BitVec.add_zero] at hb
    exact separate_sub hb (slice hb.hb _ _ pos (by omega))

  refine ⟨hs.toCtx.call hp he hr ret eff ⟨vd.1, hw, vd.save⟩, hs.pins.move (hr.trans ret.preserve), fun i vi => ?_⟩
  unfold updateSlot
  split
  · rename_i hi
    subst i
    rw [hv, hm.keep hp vx vd nx, hm.keep hp vy vd ny, hs.slots x vx, hs.slots y vy]
  · rename_i hi
    exact (eff.keep hp vi vd hi).trans (hs.slots i vi)

def Stage (k : Mode unary) (e : ArmState) (n : Nat) (pc : Addr) (m : Values) := Live k e (run n e) pc m

theorem Stage.call (hs : Stage k e l pc m) (hp : Pre k e) (site : Site k pc n op x y d)
    (active : k.active := by trivial) (safe : Safe k op x y d := by decide) :
    Stage k e (l+n+op.steps) (pc + off (4*n)) (updateSlot m op x y d) := by
  unfold Stage at *
  rw [run_plus, run_plus l]
  obtain ⟨hpc, herr, pg, lr, hx, hy, hd, hm, regs⟩ := site _ _ hs.entry rfl
  rw [hs.address safe.2.2.1 active] at hd hm
  exact lr ▸ hs.advance hp (entry_of hs.entry hpc herr pg regs) regs
    (hx.trans (hs.address safe.1 active)) (hy.trans (hs.address safe.2.1 active)) hd
    (hm.symm ▸ init_change _ _ _ _ _) rfl safe

-- LNSym numbers intermediate states from the supplied initial binder (e.g. s0).
macro "step_call " h:ident pre:term:max "from" start:ident n:num
    op:term:max x:term:max y:term:max d:term:max : tactic => `(tactic|
  replace $h := Stage.call $h $pre (n := $n) (op := $op) (x := $x) (y := $y) (d := $d) (by
    intro $start:ident sf hp' h_run
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp'
    simp (config := {decide := true}) only [reg, read_pc, read_err, working, Mode.layout, Caller.layout, Op.layout,
      off, Op.rhs, Op.out, Op.pc, Op.spill, and_true, and_false, true_or, false_or, false_and, true_and, initDest,
      Secp256k1Curve.clear, tmp, Mode.child,
      Secp256k1Curve.Calls.a, Secp256k1Curve.Calls.b, lit, out,
      BitVec.ofNat_eq_ofNat, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, BitVec.reduceAdd] at h_s0_pc h_s0_err ⊢
    sym_n $n:num
    try simp only [memory_rules] at *
    try simp only [BitVec.add_assoc, BitVec.reduceAdd, true_and]
    sym_regs [Preserve, changed, volatile]))

theorem Live.same (hs : Live k e s pc m) (he : Entry text_program p t) (hr : Preserve s t) (hm : t.mem = s.mem) :
    Live k e t p m := by
  have keep (n a) := congrArg (Memory.read_bytes n a) hm
  exact ⟨hs.toCtx.next he hr (fun n a _ => keep n a) (fun n a _ => keep n a),
    hs.pins.move hr, by simpa only [hm] using hs.slots⟩

theorem zero (hp : Pre k e) (hs : Live k e s pc m) (he : Entry text_program entry_r4s_fe_is_zero u)
    (hr : Preserve s u) (hm : u.mem = s.mem) (hx : reg 0 u = addr k e x) (ht : t = run 50 u) (vx : Valid k x) :
    Live k e t (reg 30 u) m ∧ reg 0 t = bit (feIsZero (m x)) := by
  have legal := (hp.sub vx.1).ha
  rw [← hx] at legal
  obtain ⟨ret, mem, hv, _⟩ := r4s_fe_is_zero_correct u t he legal ht
  refine ⟨hs.same (ret.entry he) (hr.trans ret.preserve) (mem.trans hm), ?_⟩
  change reg 0 t = bit (feIsZero (word u.mem (reg 0 u))) at hv
  rw [hx, hm, hs.slots x vx] at hv
  exact hv

theorem Live.jump (hs : Live k e s pc m) (p : Addr) : Live k e (w .PC p s) p m := by
  have hr : Preserve s (w .PC p s) := fun f hf => by
    have hn := ne_pc_of_not_mem hf
    simp only [state_simp_rules, hn, ne_eq, not_false_eq_true]
  have he := entry_of (t := w .PC p s) (p := p) hs.entry (by simp [state_simp_rules])
    (by simpa [state_simp_rules] using hs.entry.err) (by simp [state_simp_rules]) hr
  exact hs.same he hr (by simp only [state_simp_rules])

/-- With SP restored, the tail callee uses the top bytes of the caller's allocation. -/
private theorem tail_stack (hp : Pre k e) (hsp : reg 31 u = reg 31 e) (le : op.spill ≤ k.child) :
    mem_subset' (stack u op.spill) op.spill (stack e k.depth) k.depth := by
  have fit : op.spill ≤ k.depth := by
    rw [Mode.depth_eq]
    omega
  have top : stack u op.spill = stack e k.depth + off (k.depth - op.spill) := by
    change reg 31 u - off op.spill = reg 31 e - off k.depth + _
    have split : off op.spill + off (k.depth - op.spill) = off k.depth := by
      rw [off, off, ← BitVec.ofNat_add, Nat.add_sub_of_le fit]
    rw [hsp, ← split, ← BitVec.sub_sub, BitVec.sub_add_cancel]

  rw [top]
  exact slice (hp.legal .work) _ _ (by cases op <;> decide) (Nat.le_of_eq (Nat.sub_add_cancel fit))

/-- After the caller pops its frame a tail call can reuse the whole stack.
Only non-stack slots are still live. -/
theorem finish (hp : Pre k e) (hs : Ctx k e s pc) (restore : Restored e u op.pc)
    (hm : u.mem = s.mem) (hx : reg 0 u = addr k e x) (hy : reg op.rhs u = addr k e y)
    (hd : reg op.out u = addr k e d) (slots : ∀ i, Valid k i → word s.mem (addr k e i) = m i)
    (hr : t = run op.steps u) (safe : Safe k op x y d)
    (sx : x.1 ≠ .work) (sy : y.1 ≠ .work) (sw : d.1 ≠ .work) :
    Returns e t ∧ Frame k e t ∧
      ∀ i, Valid k (out i) → word t.mem (addr k e (out i)) = updateSlot m op x y d (out i) := by
  obtain ⟨vx, vy, vd, hw, _, _, le⟩ := safe
  have sub := tail_stack hp restore.sp le
  have sep {i : Place} (vi : Valid k i) (hi : i.1 ≠ .work) :
      mem_separate' (addr k e i) 32 (stack u op.spill) op.spill := by
    have nonempty := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le vi.1.1 (Nat.le_add_left _ i.2)) vi.1.2
    have outside := hp.sep _ .work hi nonempty (positive k).2.2
    exact outside.of_subset'_of_subset' (hp.sub vi.1) sub

  obtain ⟨ret, hf, hv⟩ := field_at (restore.entry hp.toEntry) hx hy hd (sep vx sx) (sep vy sy) (sep vd sw) hr
  rw [hm] at hf hv

  refine ⟨restore.returns ret,
    fun n p ho => (hf _ _ (ho.write hp vd.1 hw) (separate_sub ho.1 sub)).trans (hs.frame n p ho), ?_⟩
  intro i vi
  unfold updateSlot
  split
  · rename_i written
    rw [written, hv, slots x vx, slots y vy]
  · rename_i unchanged
    have awayFromDest := hp.distinct vi.1 vd.1 (vi.distinct vd unchanged)
    have awayFromStack := sep vi (by simp)
    have same := sub_word awayFromDest.ha (hf _ _ awayFromDest awayFromStack)
    exact same.trans (slots _ vi)

end Calls
end SimplicityBin.Secp256k1Curve
