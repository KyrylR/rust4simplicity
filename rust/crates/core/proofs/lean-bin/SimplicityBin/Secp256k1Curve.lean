import SimplicityBin.Secp256k1Mul

/-! # Linked secp256k1 curve jets

Each point is a contiguous array of two or three little-endian field buffers.
A call site proves the argument addresses, link and any initialization stores
from the linked instructions. The field contracts then update a single slot
of the caller's memory invariant, leaving its other slots and spills intact.
-/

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
inductive Area | src | dst | work | ro | code deriving DecidableEq

def Caller.locals : Caller → Nat
  | .neg => 0 | .curve => 256 | .dbl => 352

def Caller.child (c : Caller) := if c = .neg then 32 else 160
def Caller.depth (c : Caller) := c.child + c.locals + 32
def Caller.pc : Caller → Addr
  | .neg => entry_r4s_gej_negate | .curve => entry_r4s_ge_is_on_curve
  | .dbl => entry_r4s_gej_double

/-- The bottom of the frame reserves the maximum callee spill size. Above
it are the field temporaries and the final 32 bytes for saved registers. -/
def size (c : Caller) : Area → Nat
  | .src => if c = .curve then 64 else 96
  | .dst => if c = .curve then 0 else 96
  | .work => c.depth | .ro => rodata_size | .code => text_size

def base (c : Caller) (e : ArmState) : Area → Addr
  | .src => reg 0 e | .dst => reg 1 e | .work => stack e c.depth
  | .ro => rodata_base | .code => text_base

structure Pre (c : Caller) (e : ArmState) : Prop extends Entry text_program c.pc e where
  image : RodataLoaded e
  legal : ∀ a, mem_legal' (base c e a) (size c a)
  sep : ∀ a b, a ≠ b → 0 < size c a → 0 < size c b →
    mem_separate' (base c e a) (size c a) (base c e b) (size c b)

variable {c : Caller} {e s t : ArmState} {a b : Area}

/-- A read outside the entire stack and (for the two writers) the output. -/
def Outside (c : Caller) (e : ArmState) (p : Addr) (n : Nat) :=
  mem_separate' p n (stack e c.depth) c.depth ∧
  (c ≠ .curve → mem_separate' p n (reg 1 e) 96)

def Frame (c : Caller) (e s : ArmState) :=
  ∀ n p, Outside c e p n → Memory.read_bytes n p s.mem = Memory.read_bytes n p e.mem

structure Post (c : Caller) (e s : ArmState) : Prop where
  returns : Returns e s
  frame : Frame c e s
  text : read_mem_bytes text_size text_base s = read_mem_bytes text_size text_base e
  rodata : read_mem_bytes rodata_size rodata_base s = read_mem_bytes rodata_size rodata_base e
  input : read_mem_bytes (size c .src) (reg 0 e) s = read_mem_bytes (size c .src) (reg 0 e) e

theorem post (hp : Pre c e) (hr : Returns e s) (hf : Frame c e s) : Post c e s := by
  have same (a : Area) (ha : a ≠ .work) (hb : a ≠ .dst) (hn : 0 < size c a) :
      read_mem_bytes (size c a) (base c e a) s = read_mem_bytes (size c a) (base c e a) e := by
    simp only [memory_rules]
    apply hf
    refine ⟨hp.sep a .work ha hn (by cases c <;> decide), fun h => ?_⟩
    simpa only [base, size, ite_eq_right h] using hp.sep a .dst hb hn (by simp [size, h])
  exact ⟨hr, hf, same .code (by decide) (by decide) (by cases c <;> decide),
    same .ro (by decide) (by decide) (by cases c <;> decide),
    same .src (by decide) (by decide) (by cases c <;> decide)⟩

/-! ## Bounds for field calls -/

abbrev Slot := Area × Nat
abbrev src (i : Nat) : Slot := (.src, i)
abbrev dst (i : Nat) : Slot := (.dst, i)
abbrev tmp (i : Nat) : Slot := (.work, i)
abbrev lit (i : Nat) : Slot := (.ro, i)

def start (c : Caller) (x : Slot) := (if x.1 = .work then c.child else 0) + 32 * x.2
def ptr (c : Caller) (e : ArmState) (x : Slot) := base c e x.1 + off (start c x)
def valid (c : Caller) (x : Slot) : Bool :=
  decide (start c x + 32 ≤ size c x.1 ∧ (x.1 = .work → 32 * x.2 + 32 ≤ c.locals))
def writable (x : Slot) : Bool := x.1 == .work || x.1 == .dst
def sp (c : Caller) (e : ArmState) := stack e c.depth + off c.child
def saved (c : Caller) (e : ArmState) := sp c e + off c.locals

theorem slice {p : Addr} {n : Nat} (h : mem_legal' p n) (i k : Nat)
    (hk : 0 < k) (hi : i + k ≤ n) : mem_subset' (p + off i) k p n := by
  have := h.omega_def
  apply mem_subset'.of_omega
  simp only [off, toNat_add, toNat_ofNat]
  omega

theorem apart {p : Addr} {n : Nat} (h : mem_legal' p n) (i j k l : Nat)
    (hk : 0 < k) (hl : 0 < l) (hi : i + k ≤ n) (hj : j + l ≤ n)
    (hd : i + k ≤ j ∨ j + l ≤ i) :
    mem_separate' (p + off i) k (p + off j) l := by
  have := h.omega_def
  apply mem_separate'.of_omega
  simp only [off, toNat_add, toNat_ofNat]
  omega

theorem Pre.sub (hp : Pre c e) {x : Slot} (hx : valid c x) :
    mem_subset' (ptr c e x) 32 (base c e x.1) (size c x.1) :=
  slice (hp.legal _) _ _ (by decide) (of_decide_eq_true hx).1

theorem Pre.distinct (hp : Pre c e) {x y : Slot}
    (hx : valid c x) (hy : valid c y) (hne : x ≠ y) :
    mem_separate' (ptr c e x) 32 (ptr c e y) 32 := by
  have h1 := (of_decide_eq_true hx).1
  have h2 := (of_decide_eq_true hy).1
  by_cases h : x.1 = y.1
  · have he : x.2 ≠ y.2 := fun eq => hne (Prod.ext h eq)
    unfold ptr
    rw [h] at h1 ⊢
    exact apart (hp.legal _) _ _ _ _ (by decide) (by decide) h1 h2 (by
      simp only [start, h]; omega)
  · exact (hp.sep _ _ h (by omega) (by omega)).of_subset'_of_subset' (hp.sub hx) (hp.sub hy)

theorem Pre.work (hp : Pre c e) {x : Slot} (hx : valid c x) (i k : Nat)
    (hk : 0 < k) (hi : i + k ≤ c.child ∨ i = c.child + c.locals ∧ k = 32) :
    mem_separate' (ptr c e x) 32 (stack e c.depth + off i) k := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true hx
  have h3 : i + k ≤ c.depth := by unfold Caller.depth; omega
  by_cases h : x.1 = .work
  · specialize h2 h
    unfold ptr
    rw [h] at h1 ⊢
    exact apart (hp.legal .work) _ _ _ _ (by decide) hk h1 h3 (by
      simp only [start, h, ↓reduceIte]; omega)
  · exact (hp.sep _ .work h (by omega) (by change 0 < c.depth; omega)).of_subset'_of_subset'
      (hp.sub hx) (slice (hp.legal .work) i k hk h3)

theorem saved_eq (c : Caller) (e : ArmState) :
    saved c e = stack e c.depth + off (c.child + c.locals) := by
  rw [saved, sp, BitVec.add_assoc, off, off, ← BitVec.ofNat_add]

theorem Pre.save (hp : Pre c e) {x : Slot} (hx : valid c x) :
    mem_separate' (ptr c e x) 32 (saved c e) 32 := by
  rw [saved_eq]
  exact hp.work hx _ _ (by decide) (.inr ⟨rfl, rfl⟩)

theorem separate_sub {p q d : Addr} {n k l : Nat} (h : mem_separate' p n q k)
    (hs : mem_subset' d l q k) : mem_separate' p n d l :=
  (mem_separate'_of_mem_separate'_of_mem_subset' h.symm hs).symm

theorem Outside.write {p : Addr} {n : Nat} (h : Outside c e p n)
    (hp : Pre c e) {x : Slot} (hx : valid c x) (hw : writable x) :
    mem_separate' p n (ptr c e x) 32 := by
  apply separate_sub _ (hp.sub hx)
  simp only [writable, Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with he | he
  · rw [he]; exact h.1
  · have hb := (of_decide_eq_true hx).1
    rw [he, size] at hb
    have hc : c ≠ .curve := by intro heq; simp [heq] at hb
    rw [he, size, ite_eq_right hc]
    exact h.2 hc

theorem sp_eq (c : Caller) (e : ArmState) : sp c e = reg 31 e - off (c.locals + 32) := by
  cases c <;> simp only [sp, stack, Caller.depth, Caller.child, Caller.locals, reg, off,
    BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

theorem Pre.saved_sub (hp : Pre c e) :
    mem_subset' (saved c e) 32 (stack e c.depth) c.depth := by
  rw [saved_eq]
  exact slice (hp.legal .work) _ _ (by decide) (Nat.le_refl _)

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

def Op.pc : Op → Addr
  | .norm => entry_r4s_fe_normalize | .neg => entry_r4s_fe_negate
  | .add => entry_r4s_fe_add | .sq => entry_r4s_fe_square | .mul => entry_r4s_fe_multiply
def Op.steps : Op → Nat
  | .norm => 47 | .neg => 109 | .add => 171 | .sq | .mul => 404
def Op.spill : Op → Nat
  | .norm => 16 | .neg => 32 | .add => 160 | .sq | .mul => 96
def Op.out : Op → BitVec 5
  | .add | .mul => 2 | _ => 1
def Op.eval (op : Op) (x y : Nat) : Nat :=
  match op with
  | .norm => feNorm x | .neg => feNeg x | .add => feAdd x y
  | .sq => feSqr x | .mul => feMul x y

/-- Only the numerical and frame components of the leaf contracts are
needed inside a caller. Unary calls use x0 for both logical operands. -/
def Op.rhs (op : Op) : BitVec 5 := if op.out = 2 then 1 else 0

theorem field (op : Op) (hp : WritePre text_program op.pc op.out op.spill s)
    (hy : mem_separate' (reg op.rhs s) 32 (stack s op.spill) op.spill)
    (hr : t = run op.steps s) :
    Returns s t ∧ MEM_UNCHANGED_EXCEPT [(reg op.out s, 32), (stack s op.spill, op.spill)] (t,s) ∧
    word t.mem (reg op.out s) = op.eval (arg s 0) (arg s op.rhs) := by
  cases op
  · obtain ⟨ha, hb, hc, _⟩ := r4s_fe_normalize_correct s t hp hr
    exact ⟨ha, hb, hc⟩
  · obtain ⟨ha, hb, hc, _⟩ := r4s_fe_negate_correct s t hp hr
    exact ⟨ha, hb, hc⟩
  · obtain ⟨ha, hb, hc, _⟩ := r4s_fe_add_correct s t hp hy hr
    exact ⟨ha, hb, hc⟩
  · have hk : Secp256k1Mul.Kernel Secp256k1Mul.sqr :=
      ⟨Secp256k1Mul.prologues.2, Secp256k1Mul.bodies.2, Secp256k1Mul.branches.2⟩
    obtain ⟨ha, hb, hc⟩ := Secp256k1Mul.kernel_result hk Secp256k1Mul.tails.2 hp hy hr
    exact ⟨ha, hc, (congrArg val hb).trans (Secp256k1Mul.result_val _ _)⟩
  · have hk : Secp256k1Mul.Kernel Secp256k1Mul.mul :=
      ⟨Secp256k1Mul.prologues.1, Secp256k1Mul.bodies.1, Secp256k1Mul.branches.1⟩
    obtain ⟨ha, hb, hc⟩ := Secp256k1Mul.kernel_result hk Secp256k1Mul.tails.1 hp hy hr
    exact ⟨ha, hc, (congrArg val hb).trans (Secp256k1Mul.result_val _ _)⟩

/-! ## The caller invariant -/

abbrev Values := Slot → Nat
def initial (c : Caller) (e : ArmState) : Values := fun x => word e.mem (ptr c e x)
def update (m : Values) (op : Op) (x y d : Slot) : Values :=
  fun i => if i = d then op.eval (m x) (m y) else m i

def Saved (c : Caller) (e : ArmState) (m : Memory) : Prop :=
  (match c with
   | .neg => Memory.read_bytes 8 (saved c e) m = reg 30 e
   | .curve => Memory.read_bytes 8 (saved c e) m = reg 29 e
   | .dbl => Memory.read_bytes 16 (saved c e) m = reg 30 e ++ reg 29 e) ∧
  Memory.read_bytes 16 (saved c e + 16#64) m =
    reg 19 e ++ (if c = .curve then reg 30 e else reg 20 e)

def kept := [StateField.GPR 19, .GPR 20, .GPR 30, .GPR 31] ++ volatile

structure Live (c : Caller) (e s : ArmState) (pc : Addr) (m : Values) : Prop where
  entry : Entry text_program pc s
  sp : reg 31 s = Secp256k1Curve.sp c e
  r19 : reg 19 s = if c = .curve then reg 0 e else reg 1 e
  r20 : reg 20 s = if c = .curve then reg 20 e else reg 0 e
  regs : ∀ f, f ∉ kept → r f s = r f e
  save : Saved c e s.mem
  frame : Frame c e s
  slots : ∀ x, valid c x → word s.mem (ptr c e x) = m x

variable {pc : Addr} {m : Values} {x y d : Slot} {op : Op}

theorem Saved.move {m m' : Memory} (h : Saved c e m)
    (he : ∀ n p, mem_subset' p n (saved c e) 32 →
      Memory.read_bytes n p m' = Memory.read_bytes n p m)
    (hl : mem_legal' (saved c e) 32) : Saved c e m' := by
  have front (n : Nat) (hn : n ≤ 32) : Memory.read_bytes n (saved c e) m' =
      Memory.read_bytes n (saved c e) m := he _ _ (by mem_omega)
  refine ⟨?_, (he 16 _ (slice hl 16 16 (by decide) (by decide))).trans h.2⟩
  have h1 := h.1
  cases c <;> first | exact (front 8 (by decide)).trans h1 | exact (front 16 (by decide)).trans h1

/-- Abstract a call's write set. It can overwrite the destination and the
callee's private stack. In particular the initialized destination of a
multiply need not be tracked between its two paired stores and its BL. -/
def Effect (c : Caller) (e : ArmState) (d : Slot) (m m' : Memory) :=
  ∀ n p, mem_separate' p n (ptr c e d) 32 →
    mem_separate' p n (stack e c.depth) c.child →
    Memory.read_bytes n p m' = Memory.read_bytes n p m

def clear (p : Addr) (m : Memory) :=
  Memory.write_bytes 16 p 0#128 (Memory.write_bytes 16 (p + 16#64) 0#128 m)

def initDest (op : Op) (p : Addr) (m : Memory) :=
  if op.spill = 96 then clear p m else m

theorem init_effect (op : Op) (c : Caller) (e : ArmState) (d : Slot) (m : Memory) :
    Effect c e d m (initDest op (ptr c e d) m) := by
  intro n p h _
  simp (config := {decide := true}) only [initDest, clear, rdn_wr_sep_ab h, rdn_wr_sep_a h,
    Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff,
    apply_ite (Memory.read_bytes n p), ite_self]

theorem Effect.keep (hp : Pre c e) {a b : Memory} (h : Effect c e d a b)
    (hi : valid c x) (hne : x ≠ d) (hd : valid c d) :
    word b (ptr c e x) = word a (ptr c e x) := by
  apply sub_word (hp.sub hi).ha
  apply h _ _ (hp.distinct hi hd hne)
  have hz := hp.work hi 0 c.child (by cases c <;> decide) (.inl (by omega))
  simpa only [show off 0 = 0#64 by rfl, BitVec.add_zero] using hz

theorem Effect.frame (hp : Pre c e) {a b : Memory} (h : Effect c e d a b)
    (hd : valid c d) (hw : writable d) {n : Nat} {p : Addr} (ho : Outside c e p n) :
    Memory.read_bytes n p b = Memory.read_bytes n p a := by
  apply h _ _ (ho.write hp hd hw)
  exact separate_sub ho.1 (by
    have := ho.1.hb.omega_def
    apply mem_subset'.of_omega
    unfold Caller.depth at *
    omega)

theorem Effect.save (hp : Pre c e) {a b : Memory} (h : Effect c e d a b)
    (hd : valid c d) (hs : Saved c e a) : Saved c e b := by
  apply hs.move _ hp.saved_sub.ha
  intro n p hsub
  apply h _ _ (mem_separate'_of_mem_separate'_of_mem_subset' (hp.save hd).symm hsub)
  apply mem_separate'_of_mem_separate'_of_mem_subset' _ hsub
  rw [saved_eq]
  have ha := apart (hp.legal .work) (c.child + c.locals) 0 32 c.child (by decide)
    (by cases c <;> decide) (by cases c <;> decide) (by cases c <;> decide) (by omega)
  simpa only [base, show off 0 = 0#64 by rfl, BitVec.add_zero] using ha

def Safe (c : Caller) (op : Op) (x y d : Slot) : Bool :=
  valid c x && valid c y && valid c d && writable d && decide (x ≠ d ∧ y ≠ d ∧ op.spill ≤ c.child)

theorem child_eq (h : reg 31 s = sp c e) (hn : op.spill ≤ c.child) :
    stack s op.spill = stack e c.depth + off (c.child - op.spill) := by
  unfold stack
  change reg 31 s - _ = _
  rw [h, sp]
  have hi := Nat.sub_add_cancel hn
  have he : off (c.child - op.spill) + off op.spill = off c.child := by
    rw [off, off, ← BitVec.ofNat_add, hi]
  rw [← he, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  rfl

theorem field_call (hp : Pre c e) (hs : Live c e s pc m) {u : ArmState}
    (he : Entry text_program op.pc u) (hsp : reg 31 u = reg 31 s)
    (hx : reg 0 u = ptr c e x) (hy : reg op.rhs u = ptr c e y)
    (hd : reg op.out u = ptr c e d) (hm : Effect c e d s.mem u.mem)
    (safe : Safe c op x y d) (hr : t = run op.steps u) :
    Returns u t ∧ Effect c e d s.mem t.mem ∧
    word t.mem (ptr c e d) = op.eval (m x) (m y) := by
  simp only [Safe, Bool.and_eq_true, decide_eq_true_eq] at safe
  obtain ⟨⟨⟨⟨vx, vy⟩, vd⟩, _⟩, nx, ny, le⟩ := safe
  have pos : 0 < op.spill := by cases op <;> decide
  have hc := child_eq (hsp.trans hs.sp) le
  have apart' {i : Slot} (vi : valid c i) :
      mem_separate' (ptr c e i) 32 (stack u op.spill) op.spill := by
    rw [hc]
    exact hp.work vi _ _ pos (.inl (by omega))
  have hdest : mem_separate' (stack u op.spill) op.spill (reg op.out u) 32 := by
    rw [hd]; exact (apart' vd).symm
  obtain ⟨hret, hf, hv⟩ := field op ⟨he, by change mem_separate' (reg 0 u) _ _ _; rw [hx]; exact apart' vx, hdest⟩ (by rw [hy]; exact apart' vy) hr
  refine ⟨hret, ?_, ?_⟩
  · intro n p ho hb
    have hsub := slice hb.hb (c.child - op.spill) op.spill pos (by omega)
    have ho' : mem_separate' p n (reg op.out u) 32 := by rw [hd]; exact ho
    have hb' : mem_separate' p n (stack u op.spill) op.spill := by
      rw [hc]; exact separate_sub hb hsub
    have hf' := hf n p (by
      simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, ho', hb', hdest.symm])
    simp only [memory_rules] at hf'
    exact hf'.trans (hm n p ho hb)
  · change word t.mem (reg op.out u) = op.eval (word u.mem (reg 0 u)) (word u.mem (reg op.rhs u)) at hv
    rw [hd, hx, hy, hm.keep hp vx nx vd, hm.keep hp vy ny vd, hs.slots x vx, hs.slots y vy] at hv
    exact hv

def working (c : Caller) (s : ArmState) (x : Slot) : Addr :=
  (match x.1 with
   | .src => if c = .curve then reg 19 s else reg 20 s
   | .dst => reg 19 s | .work => reg 31 s | .ro => rodata_base | .code => text_base)
    + off (32 * x.2)

theorem Live.addr (h : Live c e s pc m) (vx : valid c x) : working c s x = ptr c e x := by
  rcases x with ⟨z,i⟩
  simp only [working, h.sp, h.r19, h.r20]
  cases z <;> cases c <;> simp [ptr, base, start, Secp256k1Curve.sp, off, BitVec.ofNat_add,
    BitVec.add_assoc, valid, size] at vx ⊢

def Stage (c : Caller) (e : ArmState) (n : Nat) (pc : Addr) (m : Values) :=
  Live c e (run n e) pc m

def Site (c : Caller) (pc : Addr) (n : Nat) (op : Op) (x y d : Slot) : Prop :=
  ∀ s0 sf, Entry text_program pc s0 → sf = run n s0 →
    r .PC sf = op.pc ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = pc + off (4*n) ∧ reg 0 sf = working c s0 x ∧
    reg op.rhs sf = working c s0 y ∧ reg op.out sf = working c s0 d ∧
    sf.mem = initDest op (working c s0 d) s0.mem ∧
    (∀ f, f ∉ StateField.GPR 30 :: volatile → r f sf = r f s0)

theorem Live.advance (hp : Pre c e) (hs : Live c e s pc m) {u : ArmState}
    (he : Entry text_program op.pc u)
    (hreg : ∀ f, f ∉ StateField.GPR 30 :: volatile → r f u = r f s)
    (hx : reg 0 u = ptr c e x) (hy : reg op.rhs u = ptr c e y)
    (hd : reg op.out u = ptr c e d) (hm : Effect c e d s.mem u.mem)
    (safe : Safe c op x y d) (hr : t = run op.steps u) :
    Live c e t (reg 30 u) (update m op x y d) := by
  obtain ⟨⟨err, ret, pg, regs⟩, eff, res⟩ :=
    field_call hp hs he (hreg _ (by decide)) hx hy hd hm safe hr
  have hreg' (f) (hf : f ∉ StateField.GPR 30 :: volatile) : r f t = r f s :=
    (regs f (fun h => hf (.tail _ h))).trans (hreg f hf)
  simp only [Safe, Bool.and_eq_true] at safe
  obtain ⟨⟨⟨_, vd⟩, hw⟩, _⟩ := safe
  refine ⟨⟨ret, pg.trans he.program, sp_aligned_of_sp (hreg' _ (by decide)) hs.entry.sp_aligned, err⟩,
    (hreg' _ (by decide)).trans hs.sp, (hreg' _ (by decide)).trans hs.r19,
    (hreg' _ (by decide)).trans hs.r20, fun f hf =>
      (hreg' f (not_mem_of_subset (by decide) hf)).trans (hs.regs f hf),
    eff.save hp vd hs.save, fun n p ho => (eff.frame hp vd hw ho).trans (hs.frame n p ho), ?_⟩
  intro i vi
  unfold update
  split
  · rename_i hi; subst i; exact res
  · rename_i hi; exact (eff.keep hp vi hi vd).trans (hs.slots i vi)

theorem Stage.call {k n : Nat} (hs : Stage c e k pc m) (hp : Pre c e)
    (site : Site c pc n op x y d) (safe : Safe c op x y d := by decide) :
    Stage c e (k + n + op.steps) (pc + off (4*n)) (update m op x y d) := by
  unfold Stage at *
  rw [run_plus, run_plus k]
  obtain ⟨hpc, herr, pg, lr, hx, hy, hd, hm, regs⟩ := site _ _ hs.entry rfl
  have h := safe
  simp only [Safe, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨vx, vy⟩, vd⟩, _⟩, _⟩ := h
  rw [hs.addr vx] at hx
  rw [hs.addr vy] at hy
  rw [hs.addr vd] at hd hm
  rw [← lr]
  exact hs.advance hp ⟨hpc, pg.trans hs.entry.program,
    sp_aligned_of_sp (regs _ (by decide)) hs.entry.sp_aligned, herr⟩ regs hx hy hd
    (by rw [hm]; exact init_effect _ _ _ _ _) safe rfl

/-- Symbolically check the register setup and BL of one field call. -/
local macro "check_site " st:ident n:tactic : tactic => `(tactic| (
  intro $st sf hp h_run
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  simp only [reg, read_pc, read_err, working, off, Op.rhs, Op.out, Op.pc, Op.spill,
    initDest, clear, BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ⊢
  $n:tactic
  try simp only [memory_rules] at *
  try simp only [BitVec.add_assoc, BitVec.reduceAdd, true_and]
  simp only [volatile, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
    not_false_eq_true, true_implies] at *
  sym_aggregate))

private theorem site_12210 : Site .curve 0x12210 3 .norm (src 1) (src 1) (tmp 0) := by
  check_site s0 (sym_n 3)
private theorem site_1221c : Site .curve 0x1221c 5 .sq (tmp 0) (tmp 0) (tmp 3) := by
  check_site s0 (sym_n 5)
private theorem site_12230 : Site .curve 0x12230 5 .sq (tmp 1) (tmp 1) (tmp 2) := by
  check_site s0 (sym_n 5)
private theorem site_12244 : Site .curve 0x12244 6 .mul (tmp 2) (tmp 1) (tmp 6) := by
  check_site s0 (sym_n 6)
private theorem site_1225c : Site .curve 0x1225c 5 .add (tmp 6) (lit 15) (tmp 5) := by
  check_site s0 (sym_n 5)
private theorem site_12270 : Site .curve 0x12270 3 .neg (tmp 5) (tmp 5) (tmp 7) := by
  check_site s0 (sym_n 3)
private theorem site_1227c : Site .curve 0x1227c 4 .add (tmp 3) (tmp 7) (tmp 4) := by
  check_site s0 (sym_n 4)
private theorem site_12438 : Site .neg 0x12438 3 .norm (src 0) (src 0) (dst 0) := by
  check_site s0 (sym_n 3)
private theorem site_12304 : Site .dbl 0x12304 5 .sq (src 0) (src 0) (tmp 3) := by
  check_site s0 (sym_n 5)
private theorem site_12318 : Site .dbl 0x12318 7 .mul (lit 14) (tmp 3) (tmp 9) := by
  check_site s0 (sym_n 7)
private theorem site_12334 : Site .dbl 0x12334 5 .sq (src 1) (src 1) (tmp 2) := by
  check_site s0 (sym_n 5)
private theorem site_12348 : Site .dbl 0x12348 6 .mul (src 0) (tmp 2) (tmp 8) := by
  check_site s0 (sym_n 6)
private theorem site_12360 : Site .dbl 0x12360 3 .neg (tmp 8) (tmp 8) (tmp 10) := by
  check_site s0 (sym_n 3)
private theorem site_1236c : Site .dbl 0x1236c 5 .sq (tmp 9) (tmp 9) (tmp 1) := by
  check_site s0 (sym_n 5)
private theorem site_12380 : Site .dbl 0x12380 4 .add (tmp 10) (tmp 10) (tmp 6) := by
  check_site s0 (sym_n 4)
private theorem site_12390 : Site .dbl 0x12390 4 .add (tmp 1) (tmp 6) (dst 0) := by
  check_site s0 (sym_n 4)
private theorem site_123a0 : Site .dbl 0x123a0 4 .add (dst 0) (tmp 10) (tmp 5) := by
  check_site s0 (sym_n 4)
private theorem site_123b0 : Site .dbl 0x123b0 6 .mul (tmp 9) (tmp 5) (tmp 7) := by
  check_site s0 (sym_n 6)
private theorem site_123c8 : Site .dbl 0x123c8 5 .sq (tmp 2) (tmp 2) (tmp 0) := by
  check_site s0 (sym_n 5)
private theorem site_123dc : Site .dbl 0x123dc 4 .add (tmp 7) (tmp 0) (tmp 4) := by
  check_site s0 (sym_n 4)
private theorem site_123ec : Site .dbl 0x123ec 3 .neg (tmp 4) (tmp 4) (dst 1) := by
  check_site s0 (sym_n 3)

/-! ## Saving the caller and reaching the first BL -/

def spill (c : Caller) (e : ArmState) : Memory :=
  let p := saved c e
  let m := match c with
    | .neg => Memory.write_bytes 8 p (reg 30 e) e.mem
    | .curve => Memory.write_bytes 8 p (reg 29 e) e.mem
    | .dbl => Memory.write_bytes 16 p (reg 30 e ++ reg 29 e) e.mem
  Memory.write_bytes 16 (p + 16#64) (reg 19 e ++ (if c = .curve then reg 30 e else reg 20 e)) m

theorem spill_saved (hp : Pre c e) : Saved c e (spill c e) := by
  have h := hp.saved_sub.ha
  cases c <;> simp (config := {decide := true}) only [Saved, spill, rdn_wr_disj_a h,
    read_bytes_write_bytes_self, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLeDiff, _root_.and_self]

theorem spill_other {n : Nat} {p : Addr} (h : mem_separate' p n (saved c e) 32) :
    Memory.read_bytes n p (spill c e) = Memory.read_bytes n p e.mem := by
  cases c <;> simp (config := {decide := true}) only [spill, rdn_wr_sep_a h, rdn_wr_sep_ab h,
    Nat.le_refl, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]

def Start (c : Caller) (n : Nat) (pc lr : Addr) (x d : Slot) : Prop :=
  ∀ s0 sf, Entry text_program c.pc s0 → sf = run n s0 →
    r .PC sf = pc ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 31 sf = sp c s0 ∧ reg 30 sf = lr ∧
    reg 19 sf = (if c = .curve then reg 0 s0 else reg 1 s0) ∧
    reg 20 sf = (if c = .curve then reg 20 s0 else reg 0 s0) ∧
    reg 0 sf = ptr c s0 x ∧ (c ≠ .dbl → reg 1 sf = ptr c s0 d) ∧
    sf.mem = spill c s0 ∧ (∀ f, f ∉ kept → r f sf = r f s0)

local macro "check_regs" : tactic => `(tactic| (
  simp only [kept, volatile, List.cons_append, List.nil_append, List.mem_cons, _root_.not_or,
    and_imp, List.not_mem_nil, not_false_eq_true, true_implies] at *
  sym_aggregate))

theorem starts :
    Start .curve 6 entry_r4s_fe_normalize 0x12210 (src 0) (tmp 1) ∧
    Start .neg 7 entry_r4s_fe_negate 0x12438 (src 1) (dst 1) ∧
    Start .dbl 7 entry_r4s_fe_is_zero 0x122c0 (src 2) (dst 0) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro s0 sf hp h_run
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
    simp (config := {decide := true}) only [reg, read_pc, read_err, Caller.pc, entry_r4s_gej_double,
      entry_r4s_gej_negate, entry_r4s_ge_is_on_curve, spill, saved, sp_eq, ptr, base, start,
      Caller.locals, Caller.child, Caller.depth, stack, off, BitVec.ofNat_eq_ofNat,
      true_implies, false_implies, true_and] at h_s0_pc h_s0_err ⊢
  · sym_n 6
    case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
    simp only [memory_rules, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at *
    check_regs
  · sym_n 7
    case h_s1_sp_aligned => exact sp_aligned_add h_s0_sp_aligned _ (by decide)
    simp only [memory_rules, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at *
    check_regs
  · sym_n 7
    case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
    simp only [memory_rules, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at *
    check_regs

theorem Start.live {n : Nat} {lr : Addr} (h : Start c n pc lr x d) (hp : Pre c e) :
    Stage c e n pc (initial c e) ∧ reg 30 (run n e) = lr ∧
    reg 0 (run n e) = ptr c e x ∧ (c ≠ .dbl → reg 1 (run n e) = ptr c e d) := by
  obtain ⟨hpc, err, pg, hs, hl, h19, h20, hx, hd, hm, regs⟩ := h e _ hp.toEntry rfl
  refine ⟨⟨⟨hpc, pg.trans hp.program, ?_, err⟩, hs, h19, h20, regs, ?_, ?_, ?_⟩, hl, hx, hd⟩
  · simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq]
    rw [show r (.GPR 31#5) (run n e) = _ from hs, sp_eq]
    exact sp_aligned_sub hp.sp_aligned _ (by cases c <;> decide)
  · rw [hm]; exact spill_saved hp
  · intro k p ho
    rw [hm]; exact spill_other (separate_sub ho.1 hp.saved_sub)
  · intro i vi
    rw [hm]
    exact sub_word (hp.sub vi).ha (spill_other (hp.save vi))

theorem Stage.first {n : Nat} {lr : Addr} (hs : Stage c e n op.pc m)
    (hp : Pre c e) (hl : reg 30 (run n e) = lr) (hx : reg 0 (run n e) = ptr c e x)
    (hd : reg 1 (run n e) = ptr c e d) (hu : op.out = 1 := by decide)
    (safe : Safe c op x x d := by decide) :
    Stage c e (n + op.steps) lr (update m op x x d) := by
  unfold Stage at *
  rw [run_plus, ← hl]
  exact hs.advance hp hs.entry (fun _ _ => rfl) hx
    (by rw [Op.rhs, hu]; exact hx) (by rw [hu]; exact hd) (fun _ _ _ _ => rfl) safe rfl

/-! ## Branches, tail calls and register restoration -/

def bit (b : Bool) : Addr := if b then 1 else 0

theorem test_zero (hp : Pre c e) (hs : Live c e s entry_r4s_fe_is_zero m)
    (hx : reg 0 s = ptr c e x) (vx : valid c x) (hr : t = run 50 s) :
    Live c e t (reg 30 s) m ∧ reg 0 t = bit (feIsZero (m x)) := by
  obtain ⟨⟨err, ret, pg, regs⟩, hm, hv, _⟩ :=
    r4s_fe_is_zero_correct s t hs.entry (by
      change mem_legal' (reg 0 s) _
      rw [hx]; exact (hp.sub vx).ha) hr
  refine ⟨⟨⟨ret, pg.trans hs.entry.program, sp_aligned_of_sp (regs _ (by decide)) hs.entry.sp_aligned,
    err⟩, (regs _ (by decide)).trans hs.sp, (regs _ (by decide)).trans hs.r19,
    (regs _ (by decide)).trans hs.r20, fun f hf =>
      (regs f (not_mem_of_subset (by decide) hf)).trans (hs.regs f hf),
    by rw [hm]; exact hs.save, ?_, ?_⟩, ?_⟩
  · intro n p h; rw [hm]; exact hs.frame n p h
  · intro i vi; rw [hm]; exact hs.slots i vi
  · change reg 0 t = bit (feIsZero (word s.mem (reg 0 s))) at hv
    rw [hx, hs.slots x vx] at hv
    exact hv

theorem Live.jump (h : Live c e s pc m) (p : Addr) : Live c e (w .PC p s) p m := by
  obtain ⟨hent, hs, h19, h20, regs, save, frame, slots⟩ := h
  obtain ⟨_, pg, align, err⟩ := hent
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) only [reg, state_simp_rules, CheckSPAlignment_w_different_eq]
  all_goals try assumption
  · intro f hf
    have hn : f ≠ .PC := fun he => hf (by rw [he]; decide)
    simpa only [state_simp_rules, hn, ne_eq, not_false_eq_true] using regs f hf
  · simpa only [Frame, state_simp_rules] using frame

theorem dbl_branch (hp : Pre .dbl e) :
    Stage .dbl e 58 (if feIsZero (initial .dbl e (src 2)) then 0x122c4 else 0x12304)
      (initial .dbl e) := by
  obtain ⟨h, hl, hx, _⟩ := starts.2.2.live hp
  obtain ⟨hs, hv⟩ := test_zero hp h hx (by decide) rfl
  rw [hl, ← run_plus] at hs
  rw [← run_plus] at hv
  unfold Stage
  rw [show 58 = 57 + 1 by rfl, run_plus]
  change Live .dbl e (run 57 e) 0x122c0 _ at hs
  generalize run 57 e = s0 at hs hv ⊢
  have he := hs.entry
  obtain ⟨hpc, hpg, hsp, herr⟩ := he
  simp only [read_pc, read_err, reg] at hpc herr hv
  change r (.GPR 0#5) s0 = _ at hv
  rw [show run 1 s0 = stepi s0 by rfl, text_program.stepi_eq_0x122c0 hpg hpc herr, hv]
  cases feIsZero (initial .dbl e (src 2)) <;> exact hs.jump _

def Restored (e s : ArmState) (pc : Addr) : Prop :=
  r .PC s = pc ∧ r .ERR s = .None ∧ s.program = e.program ∧
  (∀ f, f ∉ volatile → r f s = r f e)

theorem restore {p : Addr}
    (h : r .PC t = p ∧ r .ERR t = .None ∧ t.program = s.program ∧
      reg 31 t = reg 31 e ∧ reg 30 t = reg 30 e ∧ reg 19 t = reg 19 e ∧
      reg 20 t = reg 20 e ∧ reg 29 t = reg 29 e ∧
      (∀ f, f ∉ StateField.GPR 29 :: kept → r f t = r f s))
    (hs : Live c e s pc m) (hp : Pre c e) : Restored e t p := by
  obtain ⟨hpc, he, pg, h31, h30, h19, h20, h29, hr⟩ := h
  refine ⟨hpc, he, pg.trans (hs.entry.program.trans hp.program.symm), ?_⟩
  intro f hf
  by_cases h : f ∈ [StateField.GPR 29, .GPR 19, .GPR 20, .GPR 30, .GPR 31]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hn : f ∉ StateField.GPR 29 :: kept := by
      simp only [kept, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, hf] at h ⊢
      exact h
    exact (hr f hn).trans (hs.regs f (fun hh => hn (.tail _ hh)))

def Pop (c : Caller) (e s t : ArmState) (p : Addr) :=
  r .PC t = p ∧ r .ERR t = .None ∧ t.program = s.program ∧
  reg 31 t = reg 31 s + off (c.locals + 32) ∧ reg 30 t = reg 30 e ∧ reg 19 t = reg 19 e ∧
  reg 20 t = reg 20 e ∧ reg 29 t = reg 29 e ∧
  (∀ f, f ∉ StateField.GPR 29 :: kept → r f t = r f s)

theorem Pop.restored {p : Addr} (h : Pop c e s t p) (hs : Live c e s pc m) (hp : Pre c e) :
    Restored e t p := by
  unfold Pop at h
  rw [hs.sp, sp_eq, BitVec.sub_add_cancel] at h
  exact restore h hs hp

theorem neg_tail (s0 sf : ArmState) (h : Live .neg e s0 0x12444 m) (h_run : sf = run 5 s0) :
    Pop .neg e s0 sf entry_r4s_fe_normalize ∧ sf.mem = s0.mem ∧
      reg 0 sf = reg 0 e + 64#64 ∧ reg 1 sf = reg 1 e + 64#64 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h.entry
  have h19 := h.r19
  have h20 := h.r20
  have h29 := h.regs (.GPR 29) (by decide)
  have hs := h.save
  simp (config := {decide := true}) only [Saved, saved, ← h.sp, Caller.locals, off, reg,
    BitVec.ofNat_eq_ofNat, BitVec.add_zero, read_pc, read_err, Pop] at hs h19 h20 h29 h_s0_pc h_s0_err ⊢
  sym_n 5
  case h_s4_sp_aligned => exact sp_aligned_add h_s3_sp_aligned _ (by decide)
  obtain ⟨hl, hk⟩ := hs
  simp only [memory_rules, hl, hk, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  check_regs

theorem dbl_tail (s0 sf : ArmState) (h : Live .dbl e s0 0x123f8 m) (h_run : sf = run 7 s0) :
    Pop .dbl e s0 sf entry_r4s_fe_multiply ∧ sf.mem = s0.mem ∧
      reg 0 sf = reg 0 e + 32#64 ∧ reg 1 sf = reg 0 e + 64#64 ∧ reg 2 sf = reg 1 e + 64#64 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h.entry
  have h19 := h.r19
  have h20 := h.r20
  have h29 := h.regs (.GPR 29) (by decide)
  have hs := h.save
  simp (config := {decide := true}) only [Saved, saved, ← h.sp, Caller.locals, off, reg,
    BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, read_pc, read_err, Pop] at hs h19 h20 h29 h_s0_pc h_s0_err ⊢
  sym_n 7
  case h_s6_sp_aligned => exact sp_aligned_add h_s5_sp_aligned _ (by decide)
  obtain ⟨hl, hk⟩ := hs
  simp only [memory_rules, hl, hk, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  check_regs

theorem curve_exit (s0 sf : ArmState) (h : Live .curve e s0 0x12294 m) (h_run : sf = run 4 s0) :
    Pop .curve e s0 sf (reg 30 e) ∧ sf.mem = s0.mem ∧
      reg 0 sf = reg 0 s0 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h.entry
  have h19 := h.r19
  have h20 := h.r20
  have h29 := h.regs (.GPR 29) (by decide)
  have hs := h.save
  simp (config := {decide := true}) only [Saved, saved, ← h.sp, Caller.locals, off, reg,
    BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, read_pc, read_err, Pop] at hs h19 h20 h29 h_s0_pc h_s0_err ⊢
  sym_n 4
  case h_s3_sp_aligned => exact sp_aligned_add h_s2_sp_aligned _ (by decide)
  obtain ⟨hl, hk⟩ := hs
  simp only [memory_rules, hl, hk, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
  check_regs

def affine (a : Addr) (m : Memory) : Ge := (word m a, word m (a + 32#64))
def point (a : Addr) (m : Memory) : Gej := (affine a m, word m (a + 64#64))

/-- The last operation of both writers is a tail call. The restored SP
places its frame at the top of the caller's old frame. -/
theorem tail_call (hp : Pre c e) (hs : Live c e s pc m) {u : ArmState}
    (pop : Pop c e s u op.pc) (hm : u.mem = s.mem)
    (hx : reg 0 u = ptr c e x) (hy : reg op.rhs u = ptr c e y)
    (hd : reg op.out u = ptr c e (dst 2)) (hr : t = run op.steps u)
    (safe : Safe c op x y (dst 2) := by decide)
    (sx : x.1 ≠ .work := by decide) (sy : y.1 ≠ .work := by decide) :
    Post c e t ∧ point (reg 1 e) t.mem = ((m (dst 0), m (dst 1)), op.eval (m x) (m y)) := by
  obtain ⟨hpc, err, pg, regs⟩ := pop.restored hs hp
  simp only [Safe, Bool.and_eq_true, decide_eq_true_eq] at safe
  obtain ⟨⟨⟨⟨vx, vy⟩, vd⟩, hw⟩, _, _, le⟩ := safe
  have hc : c ≠ .curve := by intro he; subst c; exact (by decide : ¬ valid .curve (dst 2)) vd
  have v0 : valid c (dst 0) := by cases c <;> first | decide | contradiction
  have v1 : valid c (dst 1) := by cases c <;> first | decide | contradiction
  have sub : mem_subset' (stack u op.spill) op.spill (stack e c.depth) c.depth := by
    have hl := hp.legal .work
    have he : reg 31 u = reg 31 e := regs _ (by decide)
    change mem_legal' (stack e c.depth) c.depth at hl
    change mem_subset' (reg 31 u - _) _ _ _
    rw [he, show reg 31 e - off op.spill = stack e c.depth + off (c.depth - op.spill) by
      change reg 31 e - off op.spill = reg 31 e - off c.depth + _
      have he : off (c.depth - op.spill) + off op.spill = off c.depth := by
        rw [off, off, ← BitVec.ofNat_add, Nat.sub_add_cancel (by unfold Caller.depth; omega)]
      rw [← he, BitVec.add_comm (off (c.depth - op.spill)), ← BitVec.sub_sub,
        BitVec.sub_add_cancel]]
    exact slice hl _ _ (by cases op <;> decide) (by unfold Caller.depth; omega)
  have sep {i : Slot} (vi : valid c i) (hi : i.1 ≠ .work) :
      mem_separate' (ptr c e i) 32 (stack u op.spill) op.spill :=
    (hp.sep _ .work hi (by have := (of_decide_eq_true vi).1; omega)
      (by cases c <;> decide)).of_subset'_of_subset' (hp.sub vi) sub
  have out : mem_separate' (stack u op.spill) op.spill (reg op.out u) 32 := by
    rw [hd]; exact (sep vd (by decide)).symm
  have he : Entry text_program op.pc u :=
    ⟨hpc, pg.trans hp.program, sp_aligned_of_sp (regs _ (by decide)) hp.sp_aligned, err⟩
  obtain ⟨⟨herr, ret, pr, rr⟩, hf, hz⟩ :=
    field op ⟨he, by change mem_separate' (reg 0 u) _ _ _; rw [hx]; exact sep vx sx, out⟩
      (by rw [hy]; exact sep vy sy) hr
  have same (n p) (h1 : mem_separate' p n (ptr c e (dst 2)) 32)
      (h2 : mem_separate' p n (stack u op.spill) op.spill) :
      Memory.read_bytes n p t.mem = Memory.read_bytes n p s.mem := by
    rw [← hd] at h1
    have h := hf n p (by simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, h1, h2, out.symm])
    simp only [memory_rules, hm] at h
    exact h
  have keptWord {i : Slot} (vi : valid c i) (hi : i.1 ≠ .work) (hne : i ≠ dst 2) :
      word t.mem (ptr c e i) = m i :=
    (sub_word (hp.sub vi).ha (same _ _ (hp.distinct vi vd hne) (sep vi hi))).trans (hs.slots i vi)
  change word t.mem (reg op.out u) = op.eval (word u.mem (reg 0 u)) (word u.mem (reg op.rhs u)) at hz
  rw [hd, hx, hy, hm, hs.slots x vx, hs.slots y vy] at hz
  refine ⟨post hp ⟨herr, ret.trans (regs _ (by decide)), pr.trans pg,
    fun f h => (rr f h).trans (regs f h)⟩ ?_, ?_⟩
  · intro n p ho
    exact (same _ _ (ho.write hp vd hw) (separate_sub ho.1 sub)).trans (hs.frame n p ho)
  · have h0 := keptWord v0 (by decide) (by decide)
    change word t.mem (reg 1 e + 0#64) = _ at h0
    rw [BitVec.add_zero] at h0
    have h1 := keptWord v1 (by decide) (by decide)
    change word t.mem (reg 1 e + 32#64) = _ at h1
    change word t.mem (reg 1 e + 64#64) = _ at hz
    rw [point, affine, h0, h1, hz]

/-- The infinity path clears all twelve pairs of limbs, even for an input
with nonzero X and Y. -/
def zeros (p : Addr) (m : Memory) :=
  Memory.write_bytes 8 p (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 8#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 16#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 24#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 32#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 40#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 48#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 56#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 64#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 72#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 80#64) (0#32 ++ 0#32) <|
  Memory.write_bytes 8 (p + 88#64) (0#32 ++ 0#32) m

theorem zeros_point (p : Addr) (h : mem_legal' p 96) (m : Memory) :
    point p (zeros p m) = Secp.gejInfinity := by
  simp (config := {decide := true}) only [point, affine, word, load, zeros, BitVec.add_assoc,
    BitVec.reduceAdd, rdn_wr_disj h, rdn_wr_disj_b h, rd4_wr8_lo_a h, rd4_wr8_lo h,
    rd4_wr8_hi h, rd4_wr8_hi_a h, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLeDiff]

theorem zeros_frame {p q : Addr} {n : Nat} (h : mem_separate' q n p 96) (m : Memory) :
    Memory.read_bytes n q (zeros p m) = Memory.read_bytes n q m := by
  simp (config := {decide := true}) only [zeros, rdn_wr_sep_a h, rdn_wr_sep_ab h, Nat.le_refl,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]

theorem infinity_exit (s0 sf : ArmState) (hp : Pre .dbl e) (h : Live .dbl e s0 0x122c4 m)
    (h_run : sf = run 16 s0) :
    Pop .dbl e s0 sf (reg 30 e) ∧ sf.mem = zeros (reg 1 e) s0.mem := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h.entry
  have h19 := h.r19
  have hs := h.save
  have sep : mem_separate' (saved .dbl e) 32 (reg 1 e) 96 :=
    mem_separate'_of_mem_separate'_of_mem_subset'
      (hp.sep .work .dst (by decide) (by decide) (by decide)) hp.saved_sub
  have sep2 := mem_separate'_of_mem_separate'_of_mem_subset' sep (slice sep.ha 16 16 (by decide) (by decide))
  simp (config := {decide := true}) only [Saved, saved, ← h.sp, Caller.locals, off, reg,
    BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, read_pc, read_err, Pop, zeros] at hs h19 sep sep2 h_s0_pc h_s0_err ⊢
  sym_n 16
  case h_s15_sp_aligned => exact sp_aligned_add h_s14_sp_aligned _ (by decide)
  obtain ⟨hl, hk⟩ := hs
  simp only [memory_rules] at *
  simp (config := {decide := true}) only [rdn_wr_sep_a sep, rdn_wr_sep_a sep2, rdn_wr_sep_ab sep2, hl, hk,
    extractLsb'_append_lo64, extractLsb'_append_hi64, true_and,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff]
  check_regs

theorem last_test (s0 sf : ArmState) (h : Live .curve e s0 0x1228c m)
    (h_run : sf = run 2 s0) :
    Live .curve e sf entry_r4s_fe_is_zero m ∧ reg 0 sf = ptr .curve e (tmp 4) ∧
      reg 30 sf = 0x12294 := by
  have setup : r .PC sf = entry_r4s_fe_is_zero ∧ r .ERR sf = .None ∧
      sf.program = s0.program ∧ reg 0 sf = reg 31 s0 + 128#64 ∧
      reg 30 sf = 0x12294 ∧ sf.mem = s0.mem ∧
      (∀ f, f ∉ StateField.GPR 30 :: volatile → r f sf = r f s0) := by
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := h.entry
    simp only [reg, read_pc, read_err] at h_s0_pc h_s0_err ⊢
    sym_n 2
    check_regs
  obtain ⟨hpc, err, pg, hx, hl, hm, regs⟩ := setup
  refine ⟨⟨⟨hpc, pg.trans h.entry.program,
    sp_aligned_of_sp (regs _ (by decide)) h.entry.sp_aligned, err⟩,
    (regs _ (by decide)).trans h.sp, (regs _ (by decide)).trans h.r19,
    (regs _ (by decide)).trans h.r20, fun f hf =>
      (regs f (not_mem_of_subset (by decide) hf)).trans (h.regs f hf),
    by rw [hm]; exact h.save, ?_, ?_⟩, hx.trans (h.addr (x := tmp 4) (by decide)), hl⟩
  · intro n p ho; rw [hm]; exact h.frame n p ho
  · intro i vi; rw [hm]; exact h.slots i vi

/-! ## Decoding the frame and the two linked field constants -/

def normGe (a : Ge) : Ge := (feNorm a.1, feNorm a.2)
def normGej (a : Gej) : Gej := (normGe a.1, feNorm a.2)
def input (s : ArmState) := point (reg 0 s) s.mem
def output (e t : ArmState) := point (reg 1 e) t.mem

theorem read_word (m : Memory) (p : Addr) :
    SecpJet.read (SecpJet.write (word m p)) = word m p := by
  unfold SecpJet.read SecpJet.write
  rw [(Ty.wordEquiv 8).right_inv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (val_lt _)

theorem decode_ge (m : Memory) (p : Addr) :
    CurveJet.affine (CurveJet.putGe (affine p m)) = normGe (affine p m) := by
  simp only [CurveJet.affine, CurveJet.putGe, CurveJet.field, affine, read_word, normGe]

theorem decode_gej (e : ArmState) :
    CurveJet.jacobian (CurveJet.putGej (input e)) = normGej (input e) := by
  simp only [CurveJet.jacobian, CurveJet.putGej, CurveJet.field, input, point, decode_ge,
    read_word, normGej]

theorem bit_read (b : Bool) : (bit b != 0#64) = b := by cases b <;> rfl

theorem first_word (c : Caller) (e : ArmState) :
    initial c e (src 0) = word e.mem (reg 0 e) := by
  change word _ (reg 0 e + 0#64) = _
  rw [BitVec.add_zero]

theorem second_word (c : Caller) (e : ArmState) :
    initial c e (src 1) = word e.mem (reg 0 e + 32#64) := rfl

theorem third_word (c : Caller) (e : ArmState) :
    initial c e (src 2) = word e.mem (reg 0 e + 64#64) := rfl

def asLimbs (h : Hash256) : Limbs := ⟨h.w0, h.w1, h.w2, h.w3, h.w4, h.w5, h.w6, h.w7⟩

theorem literal (hp : Pre c e) (o : Nat) (ho : o + 32 ≤ rodata_size) :
    word e.mem (rodata_base + off o) = val (asLimbs (rodataHash o)) := by
  rw [← rodata_state_at e hp.image o ho]
  simp only [state_at, memory_rules]
  rfl

theorem seven (hp : Pre .curve e) : initial .curve e (lit 15) = 7 :=
  (literal hp 480 (by decide)).trans (by decide +kernel)

theorem halves (hp : Pre .dbl e) : initial .dbl e (lit 14) = (secpP + 3) / 2 :=
  (literal hp 448 (by decide)).trans (by decide +kernel)

theorem neg_norm (x : Nat) : feNeg (feNorm x) = feNeg x := by
  simp only [feNeg, feNorm, Nat.mod_mod]

/-! ## Public contracts -/

theorem r4s_gej_negate_correct (e t : ArmState) (hp : Pre .neg e) (hr : t = run 218 e) :
    Post .neg e t ∧ output e t = Secp.gejNegate (normGej (input e)) ∧
    CoreJet.eval (.curve .gejNegate) (CurveJet.putGej (input e)) =
      some (CurveJet.putGej (output e t)) := by
  obtain ⟨h, hl, hx, hd⟩ := starts.2.1.live hp
  have h1 := Stage.first (op := .neg) h hp hl hx (hd (by decide))
  have h2 := h1.call hp site_12438
  obtain ⟨pop, hm, a, b⟩ := neg_tail _ _ h2 rfl
  have res := tail_call (op := .norm) (x := src 2) (y := src 2) hp h2 pop hm a a b rfl
  simp only [← run_plus, Op.steps, Nat.reduceAdd] at res
  rw [← hr] at res
  simp (config := {decide := true}) only [update, Op.eval, ↓reduceIte, first_word, second_word, third_word] at res
  have eq : output e t = Secp.gejNegate (normGej (input e)) := by
    simp only [Secp.gejNegate, Secp.geNegate, normGej, normGe, neg_norm, input, output, point, affine]
    exact res.2
  refine ⟨res.1, eq, ?_⟩
  exact congrArg (fun a => some (CurveJet.putGej a))
    ((congrArg Secp.gejNegate (decode_gej e)).trans eq.symm)

theorem infinity_jump (s0 sf : ArmState) (hp : Entry text_program entry_r4s_gej_is_infinity s0)
    (h_run : sf = run 2 s0) :
    Entry text_program entry_r4s_fe_is_zero sf ∧ reg 0 sf = reg 0 s0 + 64#64 ∧
      sf.mem = s0.mem ∧ (∀ f, f ∉ volatile → r f sf = r f s0) := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  simp only [read_pc, read_err, reg, entry_r4s_gej_is_infinity] at h_s0_pc h_s0_err ⊢
  have setup : r .PC sf = entry_r4s_fe_is_zero ∧ r .ERR sf = .None ∧
      sf.program = s0.program ∧ r (.GPR 0) sf = r (.GPR 0) s0 + 64#64 ∧
      sf.mem = s0.mem ∧ (∀ f, f ∉ volatile → r f sf = r f s0) := by
    sym_n 2
    check_regs
  obtain ⟨hpc, err, pg, hx, hm, regs⟩ := setup
  exact ⟨⟨hpc, pg.trans h_s0_program, sp_aligned_of_sp (regs _ (by decide)) h_s0_sp_aligned,
    err⟩, hx, hm, regs⟩

theorem r4s_gej_is_infinity_correct (e t : ArmState)
    (hp : Entry text_program entry_r4s_gej_is_infinity e) (ha : mem_legal' (reg 0 e) 96)
    (hr : t = run 52 e) :
    Returns e t ∧ t.mem = e.mem ∧
    read_mem_bytes text_size text_base t = read_mem_bytes text_size text_base e ∧
    read_mem_bytes rodata_size rodata_base t = read_mem_bytes rodata_size rodata_base e ∧
    reg 0 t = bit (Secp.gejIsInfinity (normGej (input e))) ∧
    CoreJet.eval (.curve .gejIsInfinity) (CurveJet.putGej (input e)) =
      some (CoreJet.ofBit (reg 0 t != 0#64)) := by
  obtain ⟨he, hx, hm, regs⟩ := infinity_jump e _ hp rfl
  rw [show 52 = 2 + 50 by rfl, run_plus] at hr
  have hz : mem_legal' (reg 0 (run 2 e)) 32 := by
    rw [hx]; exact (slice ha 64 32 (by decide) (by decide)).ha
  obtain ⟨⟨err, ret, pg, rr⟩, hmem, hv, _⟩ := r4s_fe_is_zero_correct _ t he hz hr
  have same := hmem.trans hm
  change reg 0 t = bit (feIsZero (word (run 2 e).mem (reg 0 (run 2 e)))) at hv
  rw [hx, hm] at hv
  have eq : reg 0 t = bit (Secp.gejIsInfinity (normGej (input e))) := hv
  refine ⟨⟨err, ret.trans (regs _ (by decide)), pg.trans (he.program.trans hp.program.symm),
    fun f h => (rr f h).trans (regs f h)⟩, same, ?_, ?_, eq, ?_⟩
  · simp only [memory_rules, same]
  · simp only [memory_rules, same]
  · rw [eq, bit_read]
    exact congrArg (fun a => some (CoreJet.ofBit (Secp.gejIsInfinity a))) (decode_gej e)

/-- The comparison in the binary tests whether the field difference is zero. -/
theorem difference_zero (a b : Nat) (ha : a < secpP) (hb : b < secpP) :
    feIsZero (feAdd a (feNeg b)) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [feIsZero, feAdd, feNeg, feNorm, Nat.mod_mod, Nat.add_mod_mod,
    Nat.mod_eq_of_lt hb, beq_iff_eq]
  unfold secpP at *
  omega

theorem curve_test (a : Ge) :
    feIsZero (feAdd (feSqr a.2) (feNeg (feAdd (Secp.cube a.1) 7))) = Secp.geIsOnCurve a := by
  rw [difference_zero (feSqr a.2) (feAdd (Secp.cube a.1) 7) (Nat.mod_lt _ (by decide : 0 < secpP))
    (Nat.mod_lt _ (by decide : 0 < secpP))]
  rfl

theorem r4s_ge_is_on_curve_correct (e t : ArmState) (hp : Pre .curve e)
    (hr : t = run 1850 e) :
    Post .curve e t ∧ reg 0 t = bit (Secp.geIsOnCurve (normGe (affine (reg 0 e) e.mem))) ∧
    CoreJet.eval (.curve .geIsOnCurve) (CurveJet.putGe (affine (reg 0 e) e.mem)) =
      some (CoreJet.ofBit (reg 0 t != 0#64)) := by
  obtain ⟨h, hl, hx, hd⟩ := starts.1.live hp
  have h1 := Stage.first (op := .norm) h hp hl hx (hd (by decide))
  have h2 := h1.call hp site_12210
  have h3 := h2.call hp site_1221c
  have h4 := h3.call hp site_12230
  have h5 := h4.call hp site_12244
  have h6 := h5.call hp site_1225c
  have h7 := h6.call hp site_12270
  have h8 := h7.call hp site_1227c
  obtain ⟨h9, ha, lr⟩ := last_test _ _ h8 rfl
  obtain ⟨h10, hv⟩ := test_zero hp h9 ha (by decide) rfl
  rw [lr] at h10
  obtain ⟨pop, hm, h0⟩ := curve_exit _ _ h10 rfl
  obtain ⟨pc, err, pg, regs⟩ := pop.restored h10 hp
  have hf : Frame .curve e t := by
    rw [hr]
    intro n p ho
    simp only [← run_plus, Op.steps, Nat.reduceAdd] at hm
    rw [hm]
    exact h10.frame n p ho
  have ret : Returns e t := by
    rw [hr]
    simp only [← run_plus, Op.steps, Nat.reduceAdd] at pc err pg regs
    exact ⟨err, pc, pg, regs⟩
  have eq : reg 0 t = bit (Secp.geIsOnCurve (normGe (affine (reg 0 e) e.mem))) := by
    rw [← curve_test, hr]
    have res := h0.trans hv
    simp only [← run_plus, Op.steps, Nat.reduceAdd] at res
    simp (config := {decide := true}) only [update, Op.eval, ↓reduceIte, first_word,
      second_word, seven hp] at res
    exact res
  refine ⟨post hp ret hf, eq, ?_⟩
  rw [eq, bit_read]
  exact congrArg (fun a => some (CoreJet.ofBit (Secp.geIsOnCurve a))) (decode_ge _ _)

theorem sq_norm (x : Nat) : feSqr (feNorm x) = feSqr x := by
  simp only [feSqr, feNorm, Nat.mul_mod_mod, Nat.mod_mul_mod]

theorem mul_norm_left (x y : Nat) : feMul (feNorm x) y = feMul x y := by
  simp only [feMul, feNorm, Nat.mod_mul_mod]

theorem mul_norm_right (x y : Nat) : feMul x (feNorm y) = feMul x y := by
  simp only [feMul, feNorm, Nat.mul_mod_mod]

theorem double_nonzero (hp : Pre .dbl e) (h : Stage .dbl e 58 0x12304 (initial .dbl e))
    (hz : feIsZero (initial .dbl e (src 2)) = false) (hr : t = run 4260 e) :
    Post .dbl e t ∧ output e t = Secp.gejDouble (normGej (input e)) := by
  have h1 := h.call hp site_12304
  have h2 := h1.call hp site_12318
  have h3 := h2.call hp site_12334
  have h4 := h3.call hp site_12348
  have h5 := h4.call hp site_12360
  have h6 := h5.call hp site_1236c
  have h7 := h6.call hp site_12380
  have h8 := h7.call hp site_12390
  have h9 := h8.call hp site_123a0
  have h10 := h9.call hp site_123b0
  have h11 := h10.call hp site_123c8
  have h12 := h11.call hp site_123dc
  have h13 := h12.call hp site_123ec
  obtain ⟨pop, hm, a, b, d⟩ := dbl_tail _ _ h13 rfl
  have res := tail_call (op := .mul) (x := src 1) (y := src 2) hp h13 pop hm a b d rfl
  simp only [← run_plus, Op.steps, Nat.reduceAdd] at res
  rw [← hr] at res
  simp (config := {decide := true}) only [update, Op.eval, ↓reduceIte, first_word, second_word,
    third_word, halves hp] at res
  have nz : Secp.gejIsInfinity (normGej (input e)) = false := hz
  rw [Secp.gejDouble, nz, ite_eq_right (by decide : ¬ false = true)]
  simp only [normGej, normGe, input, point, affine, sq_norm, mul_norm_left, mul_norm_right]
  exact res

theorem double_zero (hp : Pre .dbl e) (h : Stage .dbl e 58 0x122c4 (initial .dbl e))
    (hr : t = run 74 e) : Post .dbl e t ∧ output e t = Secp.gejInfinity := by
  rw [show 74 = 58 + 16 by rfl, run_plus] at hr
  obtain ⟨pop, hm⟩ := infinity_exit _ _ hp h hr
  obtain ⟨pc, err, pg, regs⟩ := pop.restored h hp
  refine ⟨post hp ⟨err, pc, pg, regs⟩ ?_, ?_⟩
  · intro n p ho
    rw [hm, zeros_frame (ho.2 (by decide))]
    exact h.frame n p ho
  · rw [output, hm]
    exact zeros_point _ (hp.legal .dst) _

def doubleSteps (e : ArmState) : Nat :=
  if Secp.gejIsInfinity (normGej (input e)) then 74 else 4260

theorem r4s_gej_double_correct (e t : ArmState) (hp : Pre .dbl e)
    (hr : t = run (doubleSteps e) e) :
    Post .dbl e t ∧ output e t = Secp.gejDouble (normGej (input e)) ∧
    CoreJet.eval (.curve .gejDouble) (CurveJet.putGej (input e)) =
      some (CurveJet.putGej (output e t)) ∧
    (Secp.gejIsInfinity (normGej (input e)) →
      CoreJet.eval (.curve .gejInfinity) () = some (CurveJet.putGej (output e t))) := by
  have h := dbl_branch hp
  have res : Post .dbl e t ∧ output e t = Secp.gejDouble (normGej (input e)) := by
    change t = run (if feIsZero (initial .dbl e (src 2)) then 74 else 4260) e at hr
    cases hz : feIsZero (initial .dbl e (src 2))
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h hr
      exact double_nonzero hp h hz hr
    · simp only [hz, ↓reduceIte] at h hr
      have hi : Secp.gejIsInfinity (normGej (input e)) = true := hz
      rw [Secp.gejDouble, ite_eq_left hi]
      exact double_zero hp h hr
  refine ⟨res.1, res.2, ?_, ?_⟩
  · exact congrArg (fun a => some (CurveJet.putGej a))
      ((congrArg Secp.gejDouble (decode_gej e)).trans res.2.symm)
  · intro hi
    rw [res.2, Secp.gejDouble, ite_eq_left hi]
    rfl

/-! ## Parametric entry witnesses -/

def Coordinates (e : ArmState) (x y z : Limbs) :=
  load (reg 0 e) e.mem = x ∧ load (reg 0 e + 32#64) e.mem = y ∧
    load (reg 0 e + 64#64) e.mem = z

private theorem inputs (pc : Addr) (x y z : Limbs) :
    ∃ e, Entry text_program pc e ∧ RodataLoaded e ∧ Coordinates e x y z ∧
      reg 0 e = 0x30000 ∧ reg 1 e = 0x40000 ∧ reg 31 e = 0x300000000 := by
  obtain ⟨e, he, h0, h1, _, _, hsp, hm⟩ :=
    CoreJets.args_witness text_program pc 0x30000#64 0x40000#64 0#64 0#64
      (store 0x30000#64 x (store 0x30020#64 y (store 0x30040#64 z rodataMem)))
  refine ⟨e, he, ?_, ?_, h0, h1, hsp⟩
  · intro i hi
    have h := slice (p := rodata_base) (n := rodata_size) (by decide) i 1 (by decide) hi
    unfold off at h
    have sep (a : Addr) (ha : mem_separate' rodata_base rodata_size a 32) :=
      mem_separate'_of_mem_separate'_of_mem_subset' ha h
    rw [hm, store, CoreJets.stp4_seq_frame _ _ _ _ (sep 0x30000#64 (by decide)),
      store, CoreJets.stp4_seq_frame _ _ _ _ (sep 0x30020#64 (by decide)),
      store, CoreJets.stp4_seq_frame _ _ _ _ (sep 0x30040#64 (by decide)), Memory.read_bytes_one_eq]
    have hs : rodata_base + off i - rodata_base = off i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have hn : (off i).toNat = i := by
      simp only [off, BitVec.toNat_ofNat, rodata_size] at *
      omega
    change rodataMem (rodata_base + off i) = _
    simp only [rodataMem, hs, hn, hi, ↓reduceIte]
  · have hyx : mem_separate' 0x30020#64 32 0x30000#64 32 := by decide
    have hzx : mem_separate' 0x30040#64 32 0x30000#64 32 := by decide
    have hzy : mem_separate' 0x30040#64 32 0x30020#64 32 := by decide
    simp only [memory_rules] at hm
    simp only [Coordinates, reg, h0, BitVec.reduceAdd, load, hm]
    exact ⟨load_stores hyx.hb _ x.a x.b x.c x.d x.e x.f x.g x.h,
      (load_other hyx x _).trans (load_stores hyx.ha _ y.a y.b y.c y.d y.e y.f y.g y.h),
      (load_other hzx x _).trans ((load_other hzy y _).trans
        (load_stores hzx.ha rodataMem z.a z.b z.c z.d z.e z.f z.g z.h))⟩

private theorem witness (c : Caller) (x y z : Limbs) :
    ∃ e, Pre c e ∧ Coordinates e x y z := by
  obtain ⟨e, he, hi, hv, h0, h1, hsp⟩ := inputs c.pc x y z
  refine ⟨e, ⟨he, hi, ?_, ?_⟩, hv⟩
  · intro a
    unfold reg at h0 h1 hsp
    cases c <;> cases a <;> simp only [base, reg, stack, h0, h1, hsp] <;> decide
  · intro a b
    unfold reg at h0 h1 hsp
    cases c <;> cases a <;> cases b <;> simp only [base, reg, stack, h0, h1, hsp] <;> decide

theorem r4s_gej_is_infinity_pre_satisfiable (x y z : Limbs) :
    ∃ e, Entry text_program entry_r4s_gej_is_infinity e ∧ mem_legal' (reg 0 e) 96 ∧
      Coordinates e x y z := by
  obtain ⟨e, he, _, hv, h0, _⟩ := inputs entry_r4s_gej_is_infinity x y z
  exact ⟨e, he, by rw [h0]; decide, hv⟩

theorem r4s_gej_negate_pre_satisfiable (x y z : Limbs) :
    ∃ e, Pre .neg e ∧ Coordinates e x y z := witness _ x y z

theorem r4s_ge_is_on_curve_pre_satisfiable (x y : Limbs) :
    ∃ e, Pre .curve e ∧ load (reg 0 e) e.mem = x ∧ load (reg 0 e + 32#64) e.mem = y := by
  obtain ⟨e, hp, hx, hy, _⟩ := witness .curve x y x
  exact ⟨e, hp, hx, hy⟩

theorem r4s_gej_double_pre_satisfiable (x y z : Limbs) :
    ∃ e, Pre .dbl e ∧ Coordinates e x y z := witness _ x y z

end SimplicityBin.Secp256k1Curve
