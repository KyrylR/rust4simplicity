import SimplicityBin.Secp256k1Curve

/-! # Linked Jacobian addition and equivalence

The two writers return the Z ratio and the three coordinates; mixed addition supplies an affine
operand at scale one. Both equivalence tests check Z of the sum with the negated left operand. -/

namespace SimplicityBin.Secp256k1Add

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.SHA256
open Secp256k1Curve (Addr reg off word affine point normGe normGej input Op bit field
  slice apart separate_sub sub_word bit_read decode_ge decode_gej read_word
  put put_loads put_frame rodata_mem_loaded literal_rodata)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

inductive Kind | add | mixed | equiv (mixed : Bool) deriving DecidableEq
inductive Block | lhs | rhs | out | work | ro | code deriving DecidableEq

def Kind.pc : Kind → Addr
  | .add => entry_r4s_gej_add | .mixed => entry_r4s_gej_add_ge
  | .equiv false => entry_r4s_gej_equiv | .equiv true => entry_r4s_gej_ge_equiv

def writer (b : Bool) : Kind := if b then .mixed else .add
def Kind.rhs : Kind → Nat | .mixed | .equiv true => 64 | _ => 96
def Kind.out : Kind → Nat | .equiv _ => 0 | _ => 128
def Kind.locals : Kind → Nat | .add => 768 | .mixed => 96 | .equiv _ => 224
def Kind.saves : Kind → Nat | .equiv _ => 32 | _ => 48
def Kind.child : Kind → Nat | .add => 544 | .mixed => 1360 | .equiv false => 1360 | .equiv true => 1504
def Kind.depth (k : Kind) := k.child + k.locals + k.saves

def size (k : Kind) : Block → Nat
  | .lhs => 96 | .rhs => k.rhs | .out => k.out | .work => k.depth | .ro => rodata_size | .code => text_size
def base (k : Kind) (e : ArmState) : Block → Addr
  | .lhs => reg 0 e | .rhs => reg 1 e | .out => reg 2 e
  | .work => stack e k.depth | .ro => rodata_base | .code => text_base

structure Pre (k : Kind) (e : ArmState) : Prop extends Entry text_program k.pc e where
  image : RodataLoaded e
  legal : ∀ a, mem_legal' (base k e a) (size k a)
  sep : ∀ a b, a ≠ b → 0 < size k a → 0 < size k b →
    mem_separate' (base k e a) (size k a) (base k e b) (size k b)

def Outside (k : Kind) (e : ArmState) (p : Addr) (n : Nat) :=
  mem_separate' p n (stack e k.depth) k.depth ∧ (0 < k.out → mem_separate' p n (reg 2 e) k.out)

def Frame (k : Kind) (e s : ArmState) :=
  ∀ n p, Outside k e p n → Memory.read_bytes n p s.mem = Memory.read_bytes n p e.mem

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

private theorem positive (k : Kind) : 0 < k.child ∧ 0 < k.saves ∧ 0 < k.depth ∧ 0 < k.rhs := by
  cases k using Kind.each <;> decide

private theorem Pre.outside (hp : Pre k e) (a : Block) (hw : a ≠ .work) (ho : a ≠ .out)
    (hn : 0 < size k a) : Outside k e (base k e a) (size k a) :=
  ⟨hp.sep a .work hw hn (positive k).2.2.1, hp.sep a .out ho hn⟩

private theorem post (hp : Pre k e) (hr : Returns e s) (hf : Frame k e s) : Post k e s := by
  refine ⟨hr, hf, ?_, ?_, ?_, ?_⟩
  all_goals simp only [memory_rules]
  · exact hf _ _ (hp.outside .code (by decide) (by decide) (by simp [size, text_size]))
  · exact hf _ _ (hp.outside .ro (by decide) (by decide) (by simp [size, rodata_size]))
  · exact hf _ _ (hp.outside .lhs (by decide) (by decide) (by simp [size]))
  · exact hf _ _ (hp.outside .rhs (by decide) (by decide) (positive k).2.2.2)

/-! ## Byte ranges, call frames, and field call sites -/

private abbrev Place := Block × Nat
private def addr (k : Kind) (e : ArmState) (x : Place) := base k e x.1 + off x.2
private def Fits (k : Kind) (x : Place) (n : Nat) := 0 < n ∧ x.2 + n ≤ size k x.1
private def Apart (x : Place) (n : Nat) (y : Place) (l : Nat) :=
  x.1 ≠ y.1 ∨ x.2 + n ≤ y.2 ∨ y.2 + l ≤ x.2
private instance (k : Kind) (x : Place) (n : Nat) : Decidable (Fits k x n) := by unfold Fits; infer_instance
private instance (x : Place) (n : Nat) (y : Place) (l : Nat) : Decidable (Apart x n y l) := by unfold Apart; infer_instance

variable {x y d : Place}

private theorem Pre.sub (hp : Pre k e) (hx : Fits k x n) :
    mem_subset' (addr k e x) n (base k e x.1) (size k x.1) := slice (hp.legal _) _ _ hx.1 hx.2

private theorem Pre.distinct (hp : Pre k e) (hx : Fits k x n) (hy : Fits k y l) (h : Apart x n y l) :
    mem_separate' (addr k e x) n (addr k e y) l := by
  obtain ⟨hn, hi⟩ := hx; obtain ⟨hl, hj⟩ := hy
  by_cases he : x.1 = y.1
  · unfold addr; rw [he] at hi ⊢; exact apart (hp.legal _) _ _ _ _ hn hl hi hj (h.resolve_left (fun hn => hn he))
  · exact (hp.sep _ _ he (by omega) (by omega)).of_subset'_of_subset' (hp.sub ⟨hn, hi⟩) (hp.sub ⟨hl, hj⟩)

private abbrev a (i : Nat) : Place := (.lhs, 32*i)
private abbrev b (i : Nat) : Place := (.rhs, 32*i)
private abbrev out (i : Nat) : Place := (.out, 32*i)
private abbrev lit (i : Nat) : Place := (.ro, 32*i)
private abbrev tmp (k : Kind) (i : Nat) : Place := (.work, k.child + 32*i)
private abbrev saves (k : Kind) : Place := (.work, k.child + k.locals)
private abbrev below : Place := (.work, 0)
private def sp (k : Kind) (e : ArmState) := stack e k.depth + off k.child
private def saved (k : Kind) (e : ArmState) := addr k e (saves k)

private theorem sp_eq (k : Kind) (e : ArmState) : sp k e = reg 31 e - off (k.locals + k.saves) := by
  cases k using Kind.each
  all_goals simp only [sp, stack, Kind.depth, Kind.child, Kind.locals, Kind.saves, reg, off,
    BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

private theorem saved_eq (k : Kind) (e : ArmState) : saved k e = sp k e + off k.locals := by
  simp only [saved, addr, base, sp, off, BitVec.ofNat_add, BitVec.add_assoc]

private theorem child_eq (h : reg 31 s = sp k e) (hn : n ≤ k.child) :
    stack s n = addr k e (.work, k.child - n) := by
  change reg 31 s - off n = stack e k.depth + off (k.child - n)
  have he : off (k.child - n) + off n = off k.child := by rw [off, off, ← BitVec.ofNat_add, Nat.sub_add_cancel hn]
  rw [h, sp, ← he, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem fit_save (k : Kind) : Fits k (saves k) k.saves := ⟨(positive k).2.1, Nat.le_refl _⟩
private theorem fit_below (k : Kind) : Fits k below k.child := ⟨(positive k).1, by simp [size, Kind.depth]; omega⟩

private theorem Outside.write (h : Outside k e p n) (hp : Pre k e) (hd : Fits k d l)
    (hw : d.1 = .work ∨ d.1 = .out) : mem_separate' p n (addr k e d) l := by
  apply separate_sub _ (hp.sub hd)
  rcases hw with he | he
  · rw [he]; exact h.1
  · obtain ⟨hl, hi⟩ := hd; rw [he, size] at hi; rw [he]; exact h.2 (by omega)

private theorem Frame.image (hf : Frame k e s) (hp : Pre k e) : RodataLoaded s := fun i hi => by
  have sub := slice (hp.legal .ro) i 1 (by decide) hi
  have h := hp.outside .ro (by decide) (by decide) (by simp [size, rodata_size])
  exact (hf _ _ ⟨mem_separate'_of_mem_separate'_of_mem_subset' h.1 sub,
    fun ho => mem_separate'_of_mem_separate'_of_mem_subset' (h.2 ho) sub⟩).trans (hp.image i hi)

private def spill (k : Kind) (e : ArmState) : Memory :=
  let p := saved k e
  let m := Memory.write_bytes 8 p (if k = .add then reg 29 e else reg 30 e) e.mem
  let m := match k with
    | .add => Memory.write_bytes 16 (p + 16#64) (reg 21 e ++ reg 30 e) m
    | .mixed => Memory.write_bytes 16 (p + 16#64) (reg 21 e ++ reg 22 e) m
    | .equiv _ => m
  Memory.write_bytes 16 (p + off (k.saves - 16)) (reg 19 e ++ reg 20 e) m

private def Saved (k : Kind) (e : ArmState) (m : Memory) :=
  ∀ n p, mem_subset' p n (saved k e) k.saves → Memory.read_bytes n p m = Memory.read_bytes n p (spill k e)

private theorem spill_other (h : mem_separate' p n (saved k e) k.saves) :
    Memory.read_bytes n p (spill k e) = Memory.read_bytes n p e.mem := by
  cases k <;> simp only [Kind.saves] at h <;>
    mem_simp [spill, Kind.saves, off, rdn_wr_sep_ab h, rdn_wr_sep_a h, Nat.le_refl, Nat.reduceSub]

private theorem Saved.read (hs : Saved k e s.mem) (hp : Pre k e) :
    Memory.read_bytes 8 (saved k e) s.mem = (if k = .add then reg 29 e else reg 30 e) ∧
    Memory.read_bytes 16 (saved k e + off (k.saves - 16)) s.mem = reg 19 e ++ reg 20 e ∧
    (match k with
     | .add => Memory.read_bytes 16 (saved k e + 16#64) s.mem = reg 21 e ++ reg 30 e
     | .mixed => Memory.read_bytes 16 (saved k e + 16#64) s.mem = reg 21 e ++ reg 22 e
     | .equiv _ => True) := by
  have hl : mem_legal' (saved k e) k.saves := (hp.sub (fit_save k)).ha
  have h0 := hs _ _ (slice hl 0 8 (by decide) (by cases k using Kind.each <;> decide))
  have h1 := hs _ _ (slice hl 16 16 (by decide) (by cases k using Kind.each <;> decide))
  have h2 := hs _ _ (slice hl (k.saves - 16) 16 (by decide) (by cases k using Kind.each <;> decide))
  cases k <;> simp only [Kind.saves] at hl <;>
    simp (config := {decide := true}) only [Kind.saves, off, Nat.reduceSub, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero, spill, rdn_wr_disj_a hl, rdn_wr_disj hl, read_bytes_write_bytes_self,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff] at h0 h1 h2 ⊢ <;>
    exact ⟨h0, h2, by first | exact h1 | trivial⟩

private def changed (k : Kind) :=
  [StateField.GPR 19, .GPR 20, .GPR 30, .GPR 31] ++
    (match k with | .add => [.GPR 21] | .mixed => [.GPR 21, .GPR 22] | .equiv _ => []) ++ volatile

private def Preserve (s t : ArmState) := ∀ f, f ∉ StateField.GPR 30 :: volatile → r f t = r f s

private structure Ctx (k : Kind) (e s : ArmState) (pc : Addr) : Prop where
  entry : Entry text_program pc s
  sp : reg 31 s = Secp256k1Add.sp k e
  regs : ∀ f, f ∉ changed k → r f s = r f e
  save : Saved k e s.mem
  frame : Frame k e s

private theorem start (hp : Pre k e) (he : r .PC s = pc ∧ r .ERR s = .None ∧ s.program = e.program ∧
    reg 31 s = sp k e ∧ s.mem = spill k e ∧ (∀ f, f ∉ changed k → r f s = r f e)) : Ctx k e s pc := by
  obtain ⟨hpc, err, pg, hsp, hm, regs⟩ := he
  refine ⟨⟨hpc, pg.trans hp.program, ?_, err⟩, hsp, regs, by rw [hm]; intro _ _ _; rfl,
    fun n p ho => by rw [hm]; exact spill_other (separate_sub ho.1 (hp.sub (fit_save k)))⟩
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq]
  rw [show r (.GPR 31#5) s = _ from hsp, sp_eq]
  exact sp_aligned_sub hp.sp_aligned _ (by cases k using Kind.each <;> decide)

private def Change (k : Kind) (e : ArmState) (d : Place) (l : Nat) (m m' : Memory) :=
  ∀ n p, mem_separate' p n (addr k e d) l → mem_separate' p n (addr k e below) k.child →
    Memory.read_bytes n p m' = Memory.read_bytes n p m

private def Writable (k : Kind) (d : Place) (l : Nat) :=
  Fits k d l ∧ (d.1 = .work ∨ d.1 = .out) ∧ Apart d l (saves k) k.saves

private theorem Ctx.next (hs : Ctx k e s pc) {pc' : Addr}
    (he : Entry text_program pc' t) (hr : Preserve s t)
    (hsave : ∀ n p, mem_subset' p n (saved k e) k.saves → Memory.read_bytes n p t.mem = Memory.read_bytes n p s.mem)
    (hf : ∀ n p, Outside k e p n → Memory.read_bytes n p t.mem = Memory.read_bytes n p s.mem) : Ctx k e t pc' :=
  ⟨he, (hr _ (by decide)).trans hs.sp,
   fun f h => (hr f (not_mem_of_subset (by cases k using Kind.each <;> decide) h)).trans (hs.regs f h),
   fun n p h => (hsave n p h).trans (hs.save n p h), fun n p h => (hf n p h).trans (hs.frame n p h)⟩

private theorem Ctx.call (hs : Ctx k e s pc) (hp : Pre k e) (hu : Entry text_program p u)
    (hr : Preserve s u) (ht : Returns u t) (hc : Change k e d l s.mem t.mem) (hw : Writable k d l) :
    Ctx k e t (reg 30 u) := by
  obtain ⟨err, hpc, pg, regs⟩ := ht
  exact hs.next ⟨hpc, pg.trans hu.program, sp_aligned_of_sp (regs _ (by decide)) hu.sp_aligned, err⟩
    (fun f h => (regs f (fun hh => h (.tail _ hh))).trans (hr f h))
    (fun n p h => hc _ _ (mem_separate'_of_mem_separate'_of_mem_subset' (hp.distinct hw.1 (fit_save _) hw.2.2).symm h)
      (mem_separate'_of_mem_separate'_of_mem_subset' (hp.distinct (fit_save _) (fit_below _) (.inr (.inr (by simp)))) h))
    (fun n p h => hc _ _ (h.write hp hw.1 hw.2.1) (separate_sub h.1 (hp.sub (fit_below _))))

private theorem entry_of (hs : Entry text_program pc s) (hpc : r .PC t = p) (herr : r .ERR t = .None)
    (pg : t.program = s.program) (hr : Preserve s t) : Entry text_program p t :=
  ⟨hpc, pg.trans hs.program, sp_aligned_of_sp (hr _ (by decide)) hs.sp_aligned, herr⟩

private abbrev Values := Place → Nat
private def initial (k : Kind) (e : ArmState) : Values := fun x => word e.mem (addr k e x)
private def set (m : Values) (op : Op) (x y d : Place) : Values := fun i => if i = d then op.eval (m x) (m y) else m i

private def Valid (k : Kind) (x : Place) := Fits k x 32 ∧
  (x.1 = .work → k.child ≤ x.2 ∧ x.2 + 32 ≤ k.child + k.locals) ∧ x.2 % 32 = (if x.1 = .work then k.child % 32 else 0)

private structure Pins (k : Kind) (e s : ArmState) : Prop where
  dest : reg 19 s = reg 2 e
  left : reg (if k = .mixed then 21 else 20) s = reg 0 e
  right : reg (if k = .mixed then 20 else 21) s = reg 1 e
  temp : k = .mixed → reg 22 s = sp k e

private structure Live (k : Kind) (e s : ArmState) (pc : Addr) (m : Values) : Prop extends Ctx k e s pc where
  pins : Pins k e s
  slots : ∀ x, Valid k x → word s.mem (addr k e x) = m x

variable {m : Values} {op : Op}

private theorem Pins.move (h : Pins k e s) (hr : Preserve s t) : Pins k e t :=
  ⟨(hr _ (by decide)).trans h.dest, (hr _ (by split <;> decide)).trans h.left,
    (hr _ (by split <;> decide)).trans h.right, fun he => (hr _ (by decide)).trans (h.temp he)⟩

private theorem Valid.distinct (hx : Valid k x) (hy : Valid k y) (hne : x ≠ y) : Apart x 32 y 32 := by
  by_cases h : x.1 = y.1
  · have hne' : x.2 ≠ y.2 := fun he => hne (Prod.ext h he)
    have hi := hx.2.2; rw [h] at hi; have := hy.2.2; right; omega
  · exact .inl h

private theorem Valid.child (hx : Valid k x) (hn : n ≤ k.child) : Apart x 32 (.work, k.child - n) n := by
  by_cases he : x.1 = .work
  · have := (hx.2.1 he).1; exact .inr (.inr (by simp; omega))
  · exact .inl he

private theorem Valid.save (hx : Valid k x) : Apart x 32 (saves k) k.saves := by
  by_cases he : x.1 = .work
  · exact .inr (.inl (hx.2.1 he).2)
  · exact .inl he

private theorem Change.keep {m₁ m₂ : Memory} (hc : Change k e d 32 m₁ m₂) (hp : Pre k e)
    (hx : Valid k x) (hd : Valid k d) (hne : x ≠ d) : word m₂ (addr k e x) = word m₁ (addr k e x) :=
  sub_word (hp.sub hx.1).ha (hc _ _ (hp.distinct hx.1 hd.1 (hx.distinct hd hne))
    (hp.distinct hx.1 (fit_below _) (by simpa only [Nat.sub_self] using hx.child (Nat.le_refl k.child))))

private theorem live (hs : Ctx k e s pc) (hp : Pre k e) (h : Pins k e s) (hm : s.mem = spill k e) :
    Live k e s pc (initial k e) :=
  ⟨hs, h, fun i hi => by rw [hm]; exact sub_word (hp.sub hi.1).ha (spill_other (hp.distinct hi.1 (fit_save _) hi.save))⟩

private def working (k : Kind) (s : ArmState) (x : Place) : Addr :=
  match x.1 with
  | .lhs => reg (if k = .mixed then 21 else 20) s + off x.2
  | .rhs => reg (if k = .mixed then 20 else 21) s + off x.2
  | .out => reg 19 s + off x.2
  | .work => reg (if k = .mixed then 22 else 31) s + off (x.2 - k.child)
  | .ro => rodata_base + off x.2 | .code => text_base + off x.2

private theorem Live.address (h : Live k e s pc m) (hx : Valid k x) : working k s x = addr k e x := by
  unfold working; cases he : x.1 <;> simp only [h.pins.dest, h.pins.left, h.pins.right, addr, he, base]
  have hsp : reg (if k = .mixed then 22 else 31) s = sp k e := by
    by_cases hm : k = .mixed
    · rw [ite_eq_left hm]; exact h.pins.temp hm
    · rw [ite_eq_right hm]; exact h.sp
  rw [hsp, sp, BitVec.add_assoc, off, off, ← BitVec.ofNat_add, Nat.add_sub_of_le (hx.2.1 he).1]

private def initDest (op : Op) (d : Place) (p : Addr) (m : Memory) :=
  if op.spill = 96 ∧ d.1 = .work then
    if d.2 ≥ Kind.add.child + 512 then
      Memory.write_bytes 8 p 0#64 <| Memory.write_bytes 8 (p + 8#64) 0#64 <|
      Memory.write_bytes 8 (p + 16#64) 0#64 <| Memory.write_bytes 8 (p + 24#64) 0#64 m
    else Secp256k1Curve.clear p m
  else m

private theorem init_change (op : Op) (k : Kind) (e : ArmState) (d : Place) (m : Memory) :
    Change k e d 32 m (initDest op d (addr k e d) m) := fun n p h _ => by
  unfold initDest; split
  · split <;> mem_simp [Secp256k1Curve.clear, rdn_wr_sep_ab h, rdn_wr_sep_a h, Nat.le_refl]
  · rfl

private def Site (k : Kind) (pc : Addr) (n : Nat) (op : Op) (x y d : Place) : Prop :=
  ∀ s0 sf, Entry text_program pc s0 → sf = run n s0 →
    r .PC sf = op.pc ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = pc + off (4*n) ∧ reg 0 sf = working k s0 x ∧
    reg op.rhs sf = working k s0 y ∧ reg op.out sf = working k s0 d ∧
    sf.mem = initDest op d (working k s0 d) s0.mem ∧ Preserve s0 sf

private def Safe (k : Kind) (op : Op) (x y d : Place) :=
  Valid k x ∧ Valid k y ∧ Valid k d ∧ (d.1 = .work ∨ d.1 = .out) ∧ x ≠ d ∧ y ≠ d ∧ op.spill ≤ k.child
private instance (k : Kind) (op : Op) (x y d : Place) : Decidable (Safe k op x y d) := by
  unfold Safe Valid; infer_instance

private theorem Live.advance (hs : Live k e s pc m) (hp : Pre k e)
    (he : Entry text_program op.pc u) (hr : Preserve s u)
    (hx : reg 0 u = addr k e x) (hy : reg op.rhs u = addr k e y)
    (hd : reg op.out u = addr k e d) (hm : Change k e d 32 s.mem u.mem)
    (ht : t = run op.steps u) (safe : Safe k op x y d := by decide) :
    Live k e t (reg 30 u) (set m op x y d) := by
  obtain ⟨vx, vy, vd, hw, nx, ny, le⟩ := safe
  have pos : 0 < op.spill := by cases op <;> decide
  have hc := child_eq ((hr _ (by decide)).trans hs.sp) le
  have sep {i : Place} (hi : Valid k i) : mem_separate' (addr k e i) 32 (stack u op.spill) op.spill := by
    rw [hc]; exact hp.distinct hi.1 ⟨pos, by simp only [size, Kind.depth]; omega⟩ (hi.child le)
  have dest : mem_separate' (stack u op.spill) op.spill (reg op.out u) 32 := by rw [hd]; exact (sep vd).symm
  obtain ⟨ret, hf, hv⟩ := field op ⟨he, by change mem_separate' (reg 0 u) _ _ _; rw [hx]; exact sep vx, dest⟩
    (by rw [hy]; exact sep vy) ht
  have eff : Change k e d 32 s.mem t.mem := fun n p ho hb => by
    have ho' : mem_separate' p n (reg op.out u) 32 := by rw [hd]; exact ho
    have hb' : mem_separate' p n (stack u op.spill) op.spill := by
      rw [hc]; change mem_separate' _ _ (stack e k.depth + 0#64) _ at hb; rw [BitVec.add_zero] at hb
      exact separate_sub hb (slice hb.hb _ _ pos (by omega))
    have h := hf n p (pairwiseSeparate_three ho' hb' dest.symm); simp only [memory_rules] at h
    exact h.trans (hm _ _ ho hb)
  refine ⟨hs.toCtx.call hp he hr ret eff ⟨vd.1, hw, vd.save⟩,
    hs.pins.move (fun f h => (ret.2.2.2 f (fun hh => h (.tail _ hh))).trans (hr f h)), fun i vi => ?_⟩
  unfold set; split
  · rename_i hi; subst i
    change word t.mem (reg op.out u) = op.eval (word u.mem (reg 0 u)) (word u.mem (reg op.rhs u)) at hv
    rw [hd, hx, hy, hm.keep hp vx vd nx, hm.keep hp vy vd ny, hs.slots x vx, hs.slots y vy] at hv; exact hv
  · rename_i hi; exact (eff.keep hp vi vd hi).trans (hs.slots i vi)

private def Stage (k : Kind) (e : ArmState) (n : Nat) (pc : Addr) (m : Values) := Live k e (run n e) pc m

private theorem Stage.call (hs : Stage k e l pc m) (hp : Pre k e) (site : Site k pc n op x y d)
    (safe : Safe k op x y d := by decide) :
    Stage k e (l+n+op.steps) (pc + off (4*n)) (set m op x y d) := by
  unfold Stage at *; rw [run_plus, run_plus l]
  obtain ⟨hpc, herr, pg, lr, hx, hy, hd, hm, regs⟩ := site _ _ hs.entry rfl
  rw [hs.address safe.1] at hx; rw [hs.address safe.2.1] at hy; rw [hs.address safe.2.2.1] at hd hm; rw [← lr]
  exact hs.advance hp (entry_of hs.entry hpc herr pg regs) regs hx hy hd
    (by rw [hm]; exact init_change _ _ _ _ _) rfl safe

set_option hygiene false in
local macro "step_call " h:ident n:num op:term:max x:term:max y:term:max d:term:max : tactic => `(tactic|
  replace $h := Stage.call $h hp (n := $n) (op := $op) (x := $x) (y := $y) (d := $d) (by
    intro s0 sf hp' h_run; obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp'
    simp (config := {decide := true}) only [reg, read_pc, read_err, working, off, Op.rhs, Op.out,
      Op.pc, Op.spill, and_true, and_false, initDest, Secp256k1Curve.clear, tmp, Kind.child, a, b, lit, out,
      BitVec.ofNat_eq_ofNat, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, BitVec.reduceAdd] at h_s0_pc h_s0_err ⊢
    sym_n $n:num
    try simp only [memory_rules] at *
    try simp only [BitVec.add_assoc, BitVec.reduceAdd, true_and]
    sym_regs [Preserve, changed, volatile]))

/-! ## Entry, conditional transfers, and tails -/

private def Start (k : Kind) (s t : ArmState) (pc : Addr) :=
  r .PC t = pc ∧ r .ERR t = .None ∧ t.program = s.program ∧
  reg 31 t = sp k s ∧ t.mem = spill k s ∧ (∀ f, f ∉ changed k → r f t = r f s)

local macro "unfold_start" : tactic => `(tactic|
  simp (config := {decide := true}) only [Start, reg, read_pc, read_err, Kind.pc,
    entry_r4s_gej_add, entry_r4s_gej_add_ge, entry_r4s_gej_equiv, entry_r4s_gej_ge_equiv,
    spill, saved_eq, sp_eq, Kind.saves, Kind.locals, off, BitVec.ofNat_eq_ofNat,
    Nat.reduceAdd, Nat.reduceSub] at *)

local macro "finish_start" : tactic => `(tactic| (
  simp only [memory_rules, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero] at *
  sym_regs [Preserve, changed, volatile]))

private theorem add_start (s0 sf : ArmState) (hp : Entry text_program entry_r4s_gej_add s0) (h_run : sf = run 9 s0) :
    Start .add s0 sf entry_r4s_fe_is_zero ∧ reg 19 sf = reg 2 s0 ∧ reg 20 sf = reg 0 s0 ∧
    reg 21 sf = reg 1 s0 ∧ reg 30 sf = 0x1247c ∧ reg 0 sf = reg 0 s0 + 64#64 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp; unfold_start; sym_n 9
  case h_s1_sp_aligned => exact sp_aligned_add h_s0_sp_aligned _ (by decide)
  case h_s4_sp_aligned => exact sp_aligned_sub h_s3_sp_aligned _ (by decide)
  finish_start

private theorem mixed_start (s0 sf : ArmState) (hp : Entry text_program entry_r4s_gej_add_ge s0) (h_run : sf = run 11 s0) :
    Start .mixed s0 sf entry_r4s_fe_normalize ∧ reg 19 sf = reg 2 s0 ∧ reg 20 sf = reg 1 s0 ∧
    reg 21 sf = reg 0 s0 ∧ reg 22 sf = sp .mixed s0 ∧ reg 30 sf = 0x127c4 ∧
    reg 0 sf = reg 1 s0 ∧ reg 1 sf = sp .mixed s0 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp; unfold_start; sym_n 11
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
  finish_start

private theorem zero (hp : Pre k e) (hs : Live k e s pc m) (he : Entry text_program entry_r4s_fe_is_zero u)
    (hr : Preserve s u) (hm : u.mem = s.mem) (hx : reg 0 u = addr k e x) (ht : t = run 50 u) (vx : Valid k x) :
    Live k e t (reg 30 u) m ∧ reg 0 t = bit (feIsZero (m x)) := by
  obtain ⟨⟨err, ret, pg, regs⟩, mem, hv, _⟩ :=
    r4s_fe_is_zero_correct u t he (by change mem_legal' (reg 0 u) _; rw [hx]; exact (hp.sub vx.1).ha) ht
  have same := mem.trans hm; have keep : Preserve s t := fun f h => (regs f (fun hh => h (.tail _ hh))).trans (hr f h)
  refine ⟨⟨hs.toCtx.next ⟨ret, pg.trans he.program, sp_aligned_of_sp (regs _ (by decide)) he.sp_aligned, err⟩
      keep (by intros; rw [same]) (by intros; rw [same]), hs.pins.move keep, by rw [same]; exact hs.slots⟩, ?_⟩
  change reg 0 t = bit (feIsZero (word u.mem (reg 0 u))) at hv; rw [hx, hm, hs.slots x vx] at hv; exact hv

private theorem Live.jump (hs : Live k e s pc m) (p : Addr) : Live k e (w .PC p s) p m := by
  have hr : Preserve s (w .PC p s) := fun f hf => by
    have hn : f ≠ .PC := fun he => hf (by rw [he]; decide)
    simp only [state_simp_rules, hn, ne_eq, not_false_eq_true]
  have he := entry_of (t := w .PC p s) (p := p) hs.entry (by simp [state_simp_rules])
    (by simpa [state_simp_rules] using hs.entry.err) (by simp [state_simp_rules]) hr
  refine ⟨hs.toCtx.next he hr ?_ ?_, hs.pins.move hr, ?_⟩
  all_goals simp only [state_simp_rules, implies_true]
  exact hs.slots

private def Test (pc : Addr) (x : Place) :=
  ∀ s0 sf, Entry text_program pc s0 → sf = run 2 s0 →
    r .PC sf = entry_r4s_fe_is_zero ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = pc + 8#64 ∧ reg 0 sf = working .add s0 x ∧ sf.mem = s0.mem ∧ Preserve s0 sf

private theorem tests : Test 0x124b0 (b 2) ∧ Test 0x12608 (tmp .add 8) ∧ Test 0x12614 (tmp .add 7) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro s0 sf hp h_run; obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
    simp (config := {decide := true}) only [reg, read_pc, read_err, working, off, Kind.child,
      BitVec.ofNat_eq_ofNat, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] at h_s0_pc h_s0_err ⊢
    sym_n 2; sym_regs [Preserve, changed, volatile]

private def Branch (pc yes no : Addr) :=
  ∀ (s : ArmState) (v : Bool), Entry text_program pc s → reg 0 s = bit v → run 1 s = w .PC (if v then yes else no) s

private theorem branches : Branch 0x1247c 0x12480 0x124b0 ∧ Branch 0x124b8 0x124bc 0x12500 ∧
    Branch 0x12610 0x12614 0x12638 ∧ Branch 0x1261c 0x12620 0x12764 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro s v ⟨hpc, hpg, _, herr⟩ hv
    simp only [read_pc, read_err, reg] at hpc herr hv; change r (.GPR 0#5) s = bit v at hv
    rw [show run 1 s = stepi s by rfl]
  · rw [text_program.stepi_eq_0x1247c hpg hpc herr, hv]; cases v <;> rfl
  · rw [text_program.stepi_eq_0x124b8 hpg hpc herr, hv]; cases v <;> rfl
  · rw [text_program.stepi_eq_0x12610 hpg hpc herr, hv]; cases v <;> rfl
  · rw [text_program.stepi_eq_0x1261c hpg hpc herr, hv]; cases v <;> rfl

private theorem Stage.test {yes no : Addr} (hs : Stage .add e n pc m) (hp : Pre .add e)
    (h : Test pc x) (hb : Branch (pc + 8#64) yes no) (vx : Valid .add x) :
    Stage .add e (n+53) (if feIsZero (m x) then yes else no) m := by
  unfold Stage at *; obtain ⟨hpc, err, pg, lr, hx, hm, hr⟩ := h _ _ hs.entry rfl; rw [hs.address vx] at hx
  obtain ⟨hc, hv⟩ := zero hp hs (entry_of hs.entry hpc err pg hr) hr hm hx rfl vx; rw [lr] at hc
  rw [show n+53 = n+2+50+1 by omega, run_plus, run_plus _ 50, run_plus n, hb _ _ hc.entry hv]; exact hc.jump _

private theorem first (hp : Pre .add e) :
    Stage .add e 60 (if feIsZero (initial .add e (a 2)) then 0x12480 else 0x124b0) (initial .add e) := by
  obtain ⟨he, h19, h20, h21, lr, hx⟩ := add_start e _ hp.toEntry rfl
  have hs := live (start hp he) hp ⟨h19, h20, h21, by simp⟩ he.2.2.2.2.1
  obtain ⟨hc, hv⟩ := zero (x := a 2) hp hs hs.entry (fun _ _ => rfl) rfl hx rfl (by unfold Valid; decide)
  rw [lr] at hc; unfold Stage; rw [show 60 = 9+50+1 by rfl, run_plus, run_plus 9, branches.1 _ _ hc.entry hv]
  exact hc.jump _

private def Pop (k : Kind) (e s t : ArmState) (pc : Addr) :=
  r .PC t = pc ∧ r .ERR t = .None ∧ t.program = s.program ∧
  reg 31 t = reg 31 s + off (k.locals + k.saves) ∧ reg 30 t = reg 30 e ∧
  reg 19 t = reg 19 e ∧ reg 20 t = reg 20 e ∧
  (match k with
   | .add => reg 21 t = reg 21 e ∧ reg 29 t = reg 29 e
   | .mixed => reg 21 t = reg 21 e ∧ reg 22 t = reg 22 e | .equiv _ => True) ∧
  (∀ f, f ∉ (if k = .add then StateField.GPR 29 :: changed k else changed k) → r f t = r f s)

private theorem Pop.restore (h : Pop k e s t p) (hs : Ctx k e s pc) (hp : Pre k e) :
    Secp256k1Curve.Restored e t p := by
  obtain ⟨hpc, err, pg, hsp, h30, h19, h20, more, hr⟩ := h; rw [hs.sp, sp_eq, BitVec.sub_add_cancel] at hsp
  refine ⟨hpc, err, pg.trans (hs.entry.program.trans hp.program.symm), fun f hf => ?_⟩
  by_cases hh : f ∈ (if k = .add then StateField.GPR 29 :: changed k else changed k)
  · cases k <;> simp [changed, hf] at hh more
    · obtain ⟨h21, h29⟩ := more; rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · obtain ⟨h21, h22⟩ := more; rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rcases hh with rfl | rfl | rfl | rfl <;> assumption
  · exact (hr f hh).trans (hs.regs f (fun hn => by apply hh; split; exact .tail _ hn; exact hn))

private def Tail (pc : Addr) (n : Nat) (op : Op) (x y d : Place) :=
  ∀ e s0 sf, Pre .add e → Ctx .add e s0 pc → Pins .add e s0 → sf = run n s0 →
    Pop .add e s0 sf op.pc ∧ sf.mem = s0.mem ∧ reg 0 sf = addr .add e x ∧
      reg op.rhs sf = addr .add e y ∧ reg op.out sf = addr .add e d

set_option hygiene false in
local macro "check_tail " n:num : tactic => `(tactic| (
  intro e s0 sf hp hs pins h_run
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hs.entry
  obtain ⟨h19, h20, h21, _⟩ := pins; change reg 20 s0 = reg 0 e at h20; change reg 21 s0 = reg 1 e at h21
  have sv := hs.save.read hp; have sp0 := hs.sp
  simp (config := {decide := true}) only [show Kind.add ≠ Kind.mixed by decide, Pop, reg, read_pc, read_err, saved_eq, ← sp0,
    addr, base, Op.rhs, Op.out, Op.pc, Kind.saves, Kind.locals, off, BitVec.ofNat_eq_ofNat,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, BitVec.add_zero, ↓reduceIte] at h_s0_pc h_s0_err h19 h20 h21 sv ⊢
  sym_n $n:num
  all_goals first | exact sp_aligned_add (by assumption) _ (by decide) | skip
  obtain ⟨hl, hk, hj⟩ := sv
  simp only [memory_rules, BitVec.add_assoc, BitVec.reduceAdd, hl, hk, hj,
    extractLsb'_append_lo64, extractLsb'_append_hi64, true_and] at *
  sym_regs [Preserve, changed, volatile]
  simp only [extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]))

private theorem tails :
    Tail 0x124a8 8 .norm (b 2) (b 2) (out 3) ∧ Tail 0x124e4 7 .norm (a 2) (a 2) (out 3) ∧
    Tail 0x1278c 8 .norm (out 0) (out 0) (out 3) ∧ Tail 0x12744 8 .mul (a 2) (out 0) (out 3) ∧
    Tail 0x1262c 8 .norm (a 1) (a 1) (out 0) :=
  ⟨by check_tail 8, by check_tail 7, by check_tail 8, by check_tail 8, by check_tail 8⟩

def result (e t : ArmState) : Nat × Gej := (word t.mem (reg 2 e), point (reg 2 e + 32#64) t.mem)
private def pack (m : Values) : Nat × Gej := (m (out 0), ((m (out 1), m (out 2)), m (out 3)))

private theorem pack_result (e t : ArmState) : result e t = pack (fun i => word t.mem (addr .add e i)) := by
  simp only [result, point, affine, pack, addr, base, off, BitVec.ofNat_eq_ofNat, Nat.reduceMul,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]

private theorem tail (hp : Pre .add e) (hs : Ctx .add e s pc) (pins : Pins .add e s)
    (site : Tail pc n op x y d) (slots : ∀ i, Valid .add i → word s.mem (addr .add e i) = m i)
    (hr : t = run op.steps (run n s)) (safe : Safe .add op x y d := by decide)
    (sx : x.1 ≠ .work := by decide) (sy : y.1 ≠ .work := by decide) (sw : d.1 ≠ .work := by decide) :
    Post .add e t ∧ result e t = pack (set m op x y d) := by
  obtain ⟨pop, hm, hx, hy, hd⟩ := site e s _ hp hs pins rfl
  obtain ⟨hpc, err, pg, regs⟩ := pop.restore hs hp; obtain ⟨vx, vy, vd, hw, _, _, le⟩ := safe
  generalize run n s = u at hm hx hy hd hpc err pg regs hr
  have sub : mem_subset' (stack u op.spill) op.spill (stack e Kind.add.depth) Kind.add.depth := by
    have he : reg 31 u = reg 31 e := regs _ (by decide)
    change mem_subset' (reg 31 u - off op.spill) _ _ _
    rw [he, show reg 31 e - off op.spill = stack e Kind.add.depth + off (Kind.add.depth - op.spill) by
      change reg 31 e - _ = reg 31 e - off Kind.add.depth + _
      have hh : off (Kind.add.depth - op.spill) + off op.spill = off Kind.add.depth := by
        rw [off, off, ← BitVec.ofNat_add, Nat.sub_add_cancel (by unfold Kind.depth; omega)]
      rw [← hh, BitVec.add_comm (off (Kind.add.depth - op.spill)), ← BitVec.sub_sub, BitVec.sub_add_cancel]]
    exact slice (hp.legal .work) _ _ (by cases op <;> decide) (by simp only [size, Kind.depth]; omega)
  have sep {i : Place} (vi : Valid .add i) (hi : i.1 ≠ .work) :
      mem_separate' (addr .add e i) 32 (stack u op.spill) op.spill :=
    (hp.sep _ .work hi (by have := vi.1.2; omega) (by decide)).of_subset'_of_subset' (hp.sub vi.1) sub
  have dest : mem_separate' (stack u op.spill) op.spill (reg op.out u) 32 := by rw [hd]; exact (sep vd sw).symm
  have he : Entry text_program op.pc u := ⟨hpc, pg.trans hp.program, sp_aligned_of_sp (regs _ (by decide)) hp.sp_aligned, err⟩
  obtain ⟨⟨herr, ret, pr, rr⟩, hf, hv⟩ :=
    field op ⟨he, by change mem_separate' (reg 0 u) _ _ _; rw [hx]; exact sep vx sx, dest⟩ (by rw [hy]; exact sep vy sy) hr
  have same (n p) (h1 : mem_separate' p n (addr .add e d) 32) (h2 : mem_separate' p n (stack u op.spill) op.spill) :
      Memory.read_bytes n p t.mem = Memory.read_bytes n p s.mem := by
    rw [← hd] at h1; have h := hf n p (pairwiseSeparate_three h1 h2 dest.symm); simp only [memory_rules, hm] at h; exact h
  change word t.mem (reg op.out u) = op.eval (word u.mem (reg 0 u)) (word u.mem (reg op.rhs u)) at hv
  rw [hd, hx, hy, hm, slots x vx, slots y vy] at hv
  have final (i : Nat) (vi : Valid .add (out i)) : word t.mem (addr .add e (out i)) = set m op x y d (out i) := by
    unfold set; split
    · rename_i hi; rw [hi]; exact hv
    · rename_i hi; exact (sub_word (hp.sub vi.1).ha (same _ _ (hp.distinct vi.1 vd.1 (vi.distinct vd hi))
        (sep vi (by simp)))).trans (slots _ vi)
  refine ⟨post hp ⟨herr, ret.trans (regs _ (by decide)), pr.trans pg, fun f h => (rr f h).trans (regs f h)⟩
    (fun n p ho => (same _ _ (ho.write hp vd.1 hw) (separate_sub ho.1 sub)).trans (hs.frame n p ho)), ?_⟩
  rw [pack_result, pack, pack, final 0 (by unfold Valid; decide), final 1 (by unfold Valid; decide),
    final 2 (by unfold Valid; decide), final 3 (by unfold Valid; decide)]

private theorem Stage.finish (hs : Stage .add e l pc m) (hp : Pre .add e) (site : Tail pc n op x y d)
    (safe : Safe .add op x y d := by decide) (sx : x.1 ≠ .work := by decide)
    (sy : y.1 ≠ .work := by decide) (sd : d.1 ≠ .work := by decide) :
    Post .add e (run (l+n+op.steps) e) ∧ result e (run (l+n+op.steps) e) = pack (set m op x y d) := by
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
  apply hf; refine ⟨?_, fun _ => by rw [hd]; exact ho⟩
  rw [child_eq hsp le]; change mem_separate' _ _ (stack e k.depth + 0#64) _ at hb; rw [BitVec.add_zero] at hb
  exact separate_sub hb (slice hb.hb _ _ pos (by omega))

private def binary (x y d : Place) : Block → Place
  | .lhs => x | .rhs => y | .out => d | .work => below | .ro => (.ro, 0) | .code => (.code, 0)

private theorem binary_pre {c : Kind} (hp : Pre k e) (he : Entry text_program c.pc u)
    (hf : Frame k e u) (hsp : reg 31 u = sp k e) (hx : reg 0 u = addr k e x) (hy : reg 1 u = addr k e y)
    (hd : reg 2 u = addr k e d) (depth : c.depth = k.child) (hl : Layout k (size c) (binary x y d)) : Pre c u := by
  have bot : stack u c.depth = addr k e below := by rw [depth, child_eq hsp (Nat.le_refl _), Nat.sub_self]
  have eq (i) : base c u i = addr k e (binary x y d i) := by
    cases i <;> simp only [base, binary, hx, hy, hd, bot, addr, show off 0 = 0#64 by rfl, BitVec.add_zero]
  exact ⟨he, hf.image hp, (nested hp hl eq).1, (nested hp hl eq).2⟩

private theorem binary_change {c : Kind} (hf : Frame c u t) (hsp : reg 31 u = sp k e)
    (hd : reg 2 u = addr k e d) (depth : c.depth = k.child) (ho : c.out = 128) :
    Change k e d 128 u.mem t.mem := fun n p h hb =>
  hf n p ⟨by rw [depth, child_eq hsp (Nat.le_refl _), Nat.sub_self]; exact hb, fun _ => by rw [hd, ho]; exact h⟩

private theorem Frame.word_eq (hf : Frame k e s) (hp : Pre k e) (hx : Fits k x 32)
    (hw : x.1 ≠ .work) (ho : x.1 ≠ .out) : word s.mem (addr k e x) = initial k e x := by
  have sub := hp.sub hx; have h := hp.outside x.1 hw ho (by have := hx.2; omega)
  exact sub_word sub.ha (hf _ _ ⟨mem_separate'_of_mem_separate'_of_mem_subset' h.1 sub,
    fun hl => mem_separate'_of_mem_separate'_of_mem_subset' (h.2 hl) sub⟩)

private theorem Frame.left (hf : Frame k e s) (hp : Pre k e) (hx : reg 0 s = reg 0 e) : input s = input e := by
  have same (i : Nat) (hi : 32*i + 32 ≤ 96) : word s.mem (reg 0 e + off (32*i)) = word e.mem (reg 0 e + off (32*i)) :=
    hf.word_eq hp (x := a i) ⟨by decide, hi⟩ (by simp) (by simp)
  have h0 := same 0 (by decide); rw [show off (32*0) = 0#64 by rfl, BitVec.add_zero] at h0
  simp only [input, point, affine, hx, h0, Prod.mk.injEq, true_and]; exact ⟨same 1 (by decide), same 2 (by decide)⟩

local macro "layout" : tactic => `(tactic| (
  constructor
  · intro i; cases i <;> decide
  · intro i j; cases i <;> cases j <;> decide))

private theorem double_call (hp : Pre .add e) (hs : Live .add e s 0x12620 m)
    (hn : Secp.gejIsInfinity (normGej (input e)) = false) (hr : t = run 4260 (run 3 s)) :
    Ctx .add e t 0x1262c ∧ Pins .add e t ∧ point (reg 2 e + 32#64) t.mem = Secp.gejDouble (normGej (input e)) := by
  have setup : ∀ s0 sf, Entry text_program 0x12620 s0 → sf = run 3 s0 →
      r .PC sf = entry_r4s_gej_double ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
      reg 30 sf = 0x1262c ∧ reg 0 sf = reg 20 s0 ∧ reg 1 sf = reg 19 s0 + 32#64 ∧
      sf.mem = s0.mem ∧ Preserve s0 sf := by
    intro s0 sf hp' h_run; obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp'
    simp only [reg, read_pc, read_err] at h_s0_pc h_s0_err ⊢; sym_n 3; sym_regs [Preserve, changed, volatile]
  obtain ⟨hpc, err, pg, lr, hx, hd, hm, keep⟩ := setup s _ hs.entry rfl
  generalize run 3 s = u at hr hpc err pg lr hx hd hm keep
  have he := entry_of hs.entry hpc err pg keep
  have hsp := (keep _ (by decide : StateField.GPR 31 ∉ StateField.GPR 30 :: volatile)).trans hs.sp
  have ha : reg 0 u = reg 0 e := hx.trans hs.pins.left; rw [hs.pins.dest] at hd
  have hf : Frame .add e u := by unfold Frame; rw [hm]; exact hs.frame
  have hu := unary_pre (c := .dbl) (d := out 1) hp he hf hsp ha hd (by decide) (by layout)
  have hi := hf.left hp ha
  have steps : Secp256k1Curve.doubleSteps u = 4260 := by
    simp only [Secp256k1Curve.doubleSteps, hi, hn, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨post, hv, _⟩ := Secp256k1Curve.r4s_gej_double_correct u t hu (by rw [steps]; exact hr)
  have hc := unary_change (d := out 1) post.frame hsp hd (by decide) (by decide); rw [hm] at hc
  have h := hs.toCtx.call hp he keep post.returns hc (by unfold Writable; decide); rw [lr] at h
  rw [Secp256k1Curve.output, hd, hi] at hv
  exact ⟨h, hs.pins.move (fun f h => (post.returns.2.2.2 f (fun hh => h (.tail _ hh))).trans (keep f h)), hv⟩

/-! ## Observable coordinates and the five addition paths -/

def cross (p : Ge) (z : Nat) : Ge := (feMul p.1 (feSqr z), feMul p.2 (Secp.cube z))
def sub (x y : Nat) := feAdd x (feNeg y)
def hDiff (p q : Gej) := sub (cross q.1 p.2).1 (cross p.1 q.2).1
def iDiff (p q : Gej) := sub (cross p.1 q.2).2 (cross q.1 p.2).2

private def general (u : Ge) (h i z w : Nat) : Nat × Gej :=
  let h₂ := feSqr h; let h₃ := feMul h₂ h; let v := feMul u.1 h₂
  let x := sub (feSqr i) (feAdd h₃ (feAdd v v))
  let y := sub (feMul (sub x v) i) (feMul u.2 h₃)
  let ratio := feMul h w
  (ratio, ((x, y), feMul z ratio))

private theorem norm_norm (x : Nat) : feNorm (feNorm x) = feNorm x := Nat.mod_mod _ _
private theorem norm_zero (x y : Nat) : feIsZero (sub x y) = (sub x y == 0) := by simp only [feIsZero, sub, feAdd, norm_norm]
private theorem sub_eq (x y : Nat) (hy : y < secpP) : Secp.feSub x y = sub x y := by
  simp only [Secp.feSub, sub, feAdd, feNeg, feNorm, Nat.add_mod_mod, Nat.mod_eq_of_lt hy,
    Nat.add_sub_assoc (Nat.le_of_lt hy)]

private theorem cross_eq (p : Ge) (z : Nat) : Secp.scaleXY (normGe p) (feNorm z) = cross p z := by
  have h : cross (normGe p) (feNorm z) = cross p z := by
    simp only [cross, normGe, Secp.cube, Secp256k1Curve.sq_norm,
      Secp256k1Curve.mul_norm_left, Secp256k1Curve.mul_norm_right]
  rw [← h, Secp.scaleXY]; split
  · rename_i hz; rw [beq_iff_eq] at hz; rw [hz]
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

private theorem field_zero (hp : Pre k e) : initial k e (lit 16) = 0 := (literal_rodata hp.image 512 (by decide)).trans (by decide +kernel)
private theorem field_one (hp : Pre k e) : initial k e (lit 17) = 1 := (literal_rodata hp.image 544 (by decide)).trans (by decide +kernel)
private theorem lhs (k : Kind) (e : ArmState) : initial k e (a 0) = word e.mem (reg 0 e) := by change word _ (reg 0 e + 0#64) = _; rw [BitVec.add_zero]
private theorem rhs (k : Kind) (e : ArmState) : initial k e (b 0) = word e.mem (reg 1 e) := by change word _ (reg 1 e + 0#64) = _; rw [BitVec.add_zero]

private theorem add_left (hp : Pre .add e) (hs : Stage .add e 60 0x12480 (initial .add e)) :
    Post .add e (run 266 e) ∧ result e (run 266 e) = (0, normGej (second e)) := by
  step_call hs 4 .norm (lit 16) (lit 16) (out 0)
  step_call hs 3 .norm (b 0) (b 0) (out 1)
  step_call hs 3 .norm (b 1) (b 1) (out 2)
  have r := hs.finish hp tails.1
  simp (config := {decide := true}) only [pack, set, Op.eval, ↓reduceIte, rhs, field_zero hp] at r; exact r

private theorem add_right (hp : Pre .add e) (hs : Stage .add e 113 0x124bc (initial .add e)) :
    Post .add e (run 318 e) ∧ result e (run 318 e) = (1, normGej (input e)) := by
  step_call hs 4 .norm (lit 17) (lit 17) (out 0)
  step_call hs 3 .norm (a 0) (a 0) (out 1)
  step_call hs 3 .norm (a 1) (a 1) (out 2)
  have r := hs.finish hp tails.2.1
  simp (config := {decide := true}) only [pack, set, Op.eval, ↓reduceIte, lhs, field_one hp] at r; exact r

private theorem cancel (hp : Pre .add e) (hs : Stage .add e 4077 0x12764 m) (hzero : m (lit 16) = 0) :
    Post .add e (run 4283 e) ∧ result e (run 4283 e) = (0, Secp.gejInfinity) := by
  step_call hs 4 .norm (lit 16) (lit 16) (out 0)
  step_call hs 3 .norm (out 0) (out 0) (out 1)
  step_call hs 3 .norm (out 0) (out 0) (out 2)
  have r := hs.finish hp tails.2.2.1
  simp (config := {decide := true}) only [pack, set, Op.eval, ↓reduceIte, hzero] at r; exact r

private theorem same (hp : Pre .add e) (hs : Stage .add e 4077 0x12620 m) (hn : feIsZero (input e).2 = false) :
    Post .add e (run 8395 e) ∧ result e (run 8395 e) = (feNorm (input e).1.2, Secp.gejDouble (normGej (input e))) := by
  obtain ⟨hc, pins, hv⟩ := double_call hp hs hn rfl
  have res := tail (m := fun i => word (run 4260 (run 3 (run 4077 e))).mem (addr .add e i))
    hp hc pins tails.2.2.2.2 (fun _ _ => rfl) rfl
  simp only [← run_plus, Op.steps, Nat.reduceAdd] at hv hc res
  have hi := hc.frame.word_eq hp (x := a 1) (by decide) (by decide) (by decide)
  simp (config := {decide := true}) only [pack, set, Op.eval, ↓reduceIte, hi] at res
  rw [← hv]; simp only [point, affine, BitVec.add_assoc, BitVec.reduceAdd]; exact res

private def Scaled (e : ArmState) (m : Values) : Prop :=
  m (tmp .add 8) = hDiff (input e) (second e) ∧ m (tmp .add 7) = iDiff (input e) (second e) ∧
  m (tmp .add 18) = (cross (input e).1 (second e).2).1 ∧ m (tmp .add 16) = (cross (input e).1 (second e).2).2 ∧
  m (a 2) = (input e).2 ∧ m (b 2) = (second e).2 ∧ m (lit 16) = 0

set_option maxHeartbeats 0 in
private theorem scale_inputs (hp : Pre .add e) (hs : Stage .add e 113 0x12500 (initial .add e)) :
    ∃ m, Stage .add e 3971 0x12608 m ∧ Scaled e m := by
  step_call hs 5 .sq (b 2) (b 2) (tmp .add 3)
  step_call hs 8 .mul (a 0) (tmp .add 3) (tmp .add 18)
  step_call hs 8 .mul (tmp .add 3) (b 2) (tmp .add 17)
  step_call hs 8 .mul (a 1) (tmp .add 17) (tmp .add 16)
  step_call hs 5 .sq (a 2) (a 2) (tmp .add 2)
  step_call hs 6 .mul (b 0) (tmp .add 2) (tmp .add 15)
  step_call hs 6 .mul (tmp .add 2) (a 2) (tmp .add 14)
  step_call hs 6 .mul (b 1) (tmp .add 14) (tmp .add 13)
  step_call hs 3 .neg (tmp .add 18) (tmp .add 18) (tmp .add 23)
  step_call hs 4 .add (tmp .add 15) (tmp .add 23) (tmp .add 8)
  step_call hs 3 .neg (tmp .add 13) (tmp .add 13) (tmp .add 22)
  step_call hs 4 .add (tmp .add 16) (tmp .add 22) (tmp .add 7)
  refine ⟨_, hs, ?_⟩
  simp (config := {decide := true}) only [Scaled, set, Op.eval, ↓reduceIte, lhs, rhs, field_zero hp]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

set_option maxHeartbeats 0 in
private theorem distinct (hp : Pre .add e) (hs : Stage .add e 4024 0x12638 m) (hm : Scaled e m) :
    Post .add e (run 8513 e) ∧ result e (run 8513 e) =
      general (cross (input e).1 (second e).2) (hDiff (input e) (second e))
        (iDiff (input e) (second e)) (input e).2 (second e).2 := by
  step_call hs 5 .sq (tmp .add 8) (tmp .add 8) (tmp .add 1)
  step_call hs 6 .mul (tmp .add 1) (tmp .add 8) (tmp .add 12)
  step_call hs 6 .mul (tmp .add 18) (tmp .add 1) (tmp .add 11)
  step_call hs 5 .sq (tmp .add 7) (tmp .add 7) (tmp .add 0)
  step_call hs 4 .add (tmp .add 11) (tmp .add 11) (tmp .add 6)
  step_call hs 4 .add (tmp .add 12) (tmp .add 6) (tmp .add 5)
  step_call hs 3 .neg (tmp .add 5) (tmp .add 5) (tmp .add 21)
  step_call hs 4 .add (tmp .add 0) (tmp .add 21) (out 1)
  step_call hs 3 .neg (tmp .add 11) (tmp .add 11) (tmp .add 20)
  step_call hs 4 .add (out 1) (tmp .add 20) (tmp .add 4)
  step_call hs 6 .mul (tmp .add 4) (tmp .add 7) (tmp .add 10)
  step_call hs 6 .mul (tmp .add 16) (tmp .add 12) (tmp .add 9)
  step_call hs 3 .neg (tmp .add 9) (tmp .add 9) (tmp .add 19)
  step_call hs 4 .add (tmp .add 10) (tmp .add 19) (out 2)
  step_call hs 4 .mul (tmp .add 8) (b 2) (out 0)
  have r := hs.finish hp tails.2.2.2.1; obtain ⟨hh, hi, hu, hv, hz, hw, _⟩ := hm
  simp (config := {decide := true}) only [pack, set, Op.eval, ↓reduceIte, hh, hi, hu, hv, hz, hw] at r; exact r

private theorem sum_correct (hp : Pre .add e) (hr : t = run (steps (input e) (second e)) e) :
    Post .add e t ∧ result e t = Secp.addEx (normGej (input e)) (normGej (second e)) := by
  subst t; rw [add_eq, steps]
  have ha := first hp; change Stage .add e 60 (if feIsZero (input e).2 then 0x12480 else 0x124b0) _ at ha
  cases hz : feIsZero (input e).2 <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at ha ⊢
  case true => exact add_left hp ha
  have hb := ha.test hp tests.1 branches.2.1 (by unfold Valid; decide)
  change Stage .add e 113 (if feIsZero (second e).2 then 0x124bc else 0x12500) _ at hb
  cases hw : feIsZero (second e).2 <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  case true => exact add_right hp hb
  obtain ⟨m, hs, hm⟩ := scale_inputs hp hb
  have hh := hs.test hp tests.2.1 branches.2.2.1 (by unfold Valid; decide); rw [hm.1] at hh
  cases he : feIsZero (hDiff (input e) (second e)) <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hh ⊢
  case false => exact distinct hp hh hm
  have hi := hh.test hp tests.2.2 branches.2.2.2 (by unfold Valid; decide); rw [hm.2.1] at hi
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
  have hs := live (start hp he) hp ⟨h19, h21, h20, fun _ => h22⟩ he.2.2.2.2.1
  have x : reg 0 (run 11 e) = addr .mixed e (b 0) := by change _ = reg 1 e + 0#64; rw [BitVec.add_zero, hx]
  have h := hs.advance (op := .norm) (x := b 0) (y := b 0) (d := tmp .mixed 0)
    hp hs.entry (fun _ _ => rfl) x x hd (fun _ _ _ _ => rfl) rfl
  rw [lr, ← run_plus] at h; have h1 : Stage .mixed e 58 0x127c4 _ := h
  step_call h1 3 .norm (b 1) (b 1) (tmp .mixed 1)
  step_call h1 4 .norm (lit 17) (lit 17) (tmp .mixed 2)
  refine ⟨_, h1, ?_⟩
  simp (config := {decide := true}) only [set, Op.eval, ↓reduceIte, rhs, field_one hp]; exact ⟨rfl, rfl, trivial⟩

private theorem norm_point (p : Gej) : normGej (normGej p) = normGej p := by simp only [normGej, normGe, norm_norm]

private theorem mixed_correct (hp : Pre .mixed e) (hr : t = run (steps (input e) (lift e) + 168) e) :
    Post .mixed e t ∧ result e t = Secp.addEx (normGej (input e)) (normGej (lift e)) := by
  obtain ⟨m, hs, h0, h1, h2⟩ := mixed_inputs hp
  have msetup : ∀ s0 sf, Entry text_program 0x127e0 s0 → sf = run 4 s0 →
      r .PC sf = entry_r4s_gej_add ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
      reg 30 sf = 0x127f0 ∧ reg 0 sf = reg 21 s0 ∧ reg 1 sf = reg 31 s0 ∧
      reg 2 sf = reg 19 s0 ∧ sf.mem = s0.mem ∧ Preserve s0 sf := by
    intro s0 sf hp' h_run; obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp'
    simp only [reg, read_pc, read_err] at h_s0_pc h_s0_err ⊢; sym_n 4; sym_regs [Preserve, changed, volatile]
  obtain ⟨hpc, err, pg, lr, hx, hy, hd, hm, keep⟩ := msetup _ _ hs.entry rfl
  have hc_hv : Ctx .mixed e (run (steps (input e) (lift e)) (run 4 (run 159 e))) 0x127f0 ∧
      result e (run (steps (input e) (lift e)) (run 4 (run 159 e))) = Secp.addEx (normGej (input e)) (normGej (lift e)) := by
    generalize run 4 (run 159 e) = u at hpc err pg lr hx hy hd hm keep ⊢
    have he := entry_of hs.entry hpc err pg keep
    have hsp := (keep _ (by decide : StateField.GPR 31 ∉ StateField.GPR 30 :: volatile)).trans hs.sp
    have ha : reg 0 u = reg 0 e := hx.trans hs.pins.left; rw [hs.pins.dest] at hd; rw [hs.sp] at hy
    have hf : Frame .mixed e u := by unfold Frame; rw [hm]; exact hs.frame
    have hu := binary_pre (c := .add) (x := a 0) (y := tmp .mixed 0) (d := out 0) hp he hf hsp
      (by change _ = reg 0 e + 0#64; rw [ha, BitVec.add_zero]) hy
      (by change _ = reg 2 e + 0#64; rw [hd, BitVec.add_zero]) (by decide) (by layout)
    have hi := hf.left hp ha
    have hj : second u = normGej (lift e) := by
      rw [second, hy, hm, point, affine]
      have w0 := (hs.slots _ (by unfold Valid; decide : Valid .mixed (tmp .mixed 0))).trans h0
      have w1 := (hs.slots _ (by unfold Valid; decide : Valid .mixed (tmp .mixed 1))).trans h1
      have w2 := (hs.slots _ (by unfold Valid; decide : Valid .mixed (tmp .mixed 2))).trans h2
      simp only [sp, BitVec.add_assoc, off, BitVec.ofNat_eq_ofNat, Kind.child, BitVec.reduceAdd]
      exact Prod.ext (Prod.ext w0 w1) w2
    have hn : steps (input u) (second u) = steps (input e) (lift e) := by
      rw [hi, hj, ← steps_norm (input e) (normGej _), norm_point, steps_norm]
    obtain ⟨post, hv⟩ := sum_correct hu (t := run (steps (input e) (lift e)) u) (by rw [hn])
    have hc := binary_change (d := out 0) post.frame hsp
      (by change _ = reg 2 e + 0#64; rw [hd, BitVec.add_zero]) (by decide) (by decide)
    rw [hm] at hc
    have h := hs.toCtx.call hp he keep post.returns hc (by unfold Writable; decide); rw [lr] at h
    rw [result, hd, hi, hj, norm_point] at hv; exact ⟨h, hv⟩
  obtain ⟨hc, hv⟩ := hc_hv
  rw [show steps (input e) (lift e) + 168 = 159 + 4 + steps (input e) (lift e) + 5 by omega,
    run_plus, run_plus _ (steps _ _), run_plus 159] at hr
  have mexit : ∀ s0 sf, Ctx .mixed e s0 0x127f0 → sf = run 5 s0 → Pop .mixed e s0 sf (reg 30 e) ∧ sf.mem = s0.mem := by
    intro s0 sf hc' h_run; obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hc'.entry
    have sv := hc'.save.read hp
    simp (config := {decide := true}) only [Pop, reg, read_pc, read_err, saved_eq, ← hc'.sp, Kind.saves,
      Kind.locals, off, BitVec.ofNat_eq_ofNat, Nat.reduceAdd, Nat.reduceSub, BitVec.add_assoc,
      BitVec.reduceAdd, ↓reduceIte] at h_s0_pc h_s0_err sv ⊢
    sym_n 5; case h_s4_sp_aligned => exact sp_aligned_add h_s3_sp_aligned _ (by decide)
    obtain ⟨hl, hk, hj⟩ := sv
    simp only [memory_rules, hl, hk, hj, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
    sym_regs [Preserve, changed, volatile]
  obtain ⟨pop, hm'⟩ := mexit _ _ hc hr; obtain ⟨hpc', err', pg', regs'⟩ := pop.restore hc hp
  exact ⟨post hp ⟨err', hpc', pg', regs'⟩ (by unfold Frame; rw [hm']; exact hc.frame), by rw [result, hm']; exact hv⟩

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

private theorem equiv_start (mix : Bool) (s0 sf : ArmState) (hp : Entry text_program (Kind.equiv mix).pc s0)
    (h_run : sf = run 6 s0) :
    Start (.equiv mix) s0 sf entry_r4s_gej_negate ∧ reg 19 sf = reg 1 s0 ∧
    reg 30 sf = afterNeg mix ∧ reg 0 sf = reg 0 s0 ∧ reg 1 sf = sp (.equiv mix) s0 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp; cases mix <;> unfold_start
  all_goals sym_n 6; case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
  all_goals finish_start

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
  all_goals sym_n 13; simp only [memory_rules] at *; sym_regs [Preserve, changed, volatile]

private theorem equiv_test (mix : Bool) (s0 sf : ArmState) (hp : Entry text_program (afterSum mix) s0)
    (h_run : sf = run 2 s0) :
    r .PC sf = entry_r4s_fe_is_zero ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    reg 30 sf = afterZero mix ∧ reg 0 sf = reg 20 s0 + 96#64 ∧ sf.mem = s0.mem ∧ Preserve s0 sf := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
  cases mix <;> simp only [afterSum, afterZero, Bool.false_eq_true, ↓reduceIte, reg, read_pc, read_err] at h_s0_pc h_s0_err ⊢
  all_goals sym_n 2; sym_regs [Preserve, changed, volatile]

private theorem equiv_exit (s0 sf : ArmState) (hp : Pre (.equiv mix) e)
    (hs : Ctx (.equiv mix) e s0 (afterZero mix)) (h_run : sf = run 4 s0) :
    Pop (.equiv mix) e s0 sf (reg 30 e) ∧ sf.mem = s0.mem ∧ reg 0 sf = reg 0 s0 := by
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hs.entry; have sv := hs.save.read hp
  cases mix <;> simp (config := {decide := true}) only [afterZero, Pop, reg, read_pc, read_err, saved_eq, ← hs.sp,
    Kind.saves, Kind.locals, off, BitVec.ofNat_eq_ofNat, Nat.reduceAdd, Nat.reduceSub, BitVec.add_assoc,
    BitVec.reduceAdd, ↓reduceIte] at h_s0_pc h_s0_err sv ⊢
  all_goals
    sym_n 4; case h_s3_sp_aligned => exact sp_aligned_add h_s2_sp_aligned _ (by decide)
    obtain ⟨hl, hk, _⟩ := sv
    simp only [memory_rules, hl, hk, extractLsb'_append_lo64, extractLsb'_append_hi64, true_and]
    sym_regs [Preserve, changed, volatile]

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
    (by cases mix <;> decide) (by cases mix <;> layout)
  obtain ⟨post, hv, _⟩ := Secp256k1Curve.r4s_gej_negate_correct u s hu hr
  have hc := unary_change (d := tmp (.equiv mix) 0) post.frame hs.sp hd (by cases mix <;> decide) (by decide)
  have h := hs.call hp hs.entry (fun _ _ => rfl) post.returns hc (by unfold Writable; cases mix <;> decide)
  rw [lr] at h; rw [Secp256k1Curve.output, hd, hs.frame.left hp hx] at hv
  exact ⟨h, (post.returns.2.2.2 _ (by decide)).trans h19, hv⟩

private theorem tmp_eq (k : Kind) (e : ArmState) (i : Nat) : addr k e (tmp k i) = sp k e + off (32*i) := by
  simp only [addr, base, sp, off, BitVec.ofNat_add, BitVec.add_assoc]

private theorem equiv_prepare (hp : Pre (.equiv mix) e) (hs : Ctx (.equiv mix) e s (afterNeg mix))
    (h19 : reg 19 s = reg 1 e) (hv : point (sp (.equiv mix) e) s.mem = negated e) (hr : u = run 13 s) :
    Ctx (.equiv mix) e u (writer mix).pc ∧ Pre (writer mix) u ∧ reg 30 u = afterSum mix ∧
    reg 2 u = addr (.equiv mix) e (tmp (.equiv mix) 3) ∧ reg 20 u = reg 2 u ∧
    input u = negated e ∧ rightPoint mix u = rightPoint mix e := by
  obtain ⟨pc, err, pg, lr, hx, hy, hd, h20, hm, regs⟩ := equiv_setup mix s u hs.entry hr
  rw [hs.sp] at hx hd h20 hm; rw [h19] at hy
  have he : Entry text_program (writer mix).pc u :=
    ⟨pc, pg.trans hs.entry.program, sp_aligned_of_sp (regs _ (by decide)) hs.entry.sp_aligned, err⟩
  have ho : reg 2 u = addr (.equiv mix) e (tmp (.equiv mix) 3) := by rw [tmp_eq]; exact hd
  have hw : Fits (.equiv mix) (tmp (.equiv mix) 3) 128 := by cases mix <;> decide
  have same (n p) (h : mem_separate' p n (addr (.equiv mix) e (tmp (.equiv mix) 3)) 128) :
      Memory.read_bytes n p u.mem = Memory.read_bytes n p s.mem := by rw [← ho, hd] at h; rw [hm]; exact clear_frame h _
  have hc : Ctx (.equiv mix) e u (writer mix).pc :=
    ⟨he, (regs _ (by decide)).trans hs.sp,
     fun f hf => (regs f (not_mem_of_subset (by cases mix <;> decide) hf)).trans (hs.regs f hf),
     fun n p h => (same n p (mem_separate'_of_mem_separate'_of_mem_subset'
       (hp.distinct (fit_save _) hw (by cases mix <;> decide)) h)).trans (hs.save n p h),
     fun n p h => (same n p (h.write hp hw (.inl rfl))).trans (hs.frame n p h)⟩
  have pre := binary_pre (c := writer mix) (x := tmp (.equiv mix) 0) (y := b 0) (d := tmp (.equiv mix) 3)
    hp he hc.frame hc.sp hx (by change _ = reg 1 e + 0#64; rw [hy, BitVec.add_zero]) ho
    (by cases mix <;> decide) (by cases mix <;> layout)
  refine ⟨hc, pre, lr, ho, h20.trans hd.symm, ?_, frame_right hp hc.frame hy⟩
  have eq (i : Nat) (hi : i < 3) : word u.mem (addr (.equiv mix) e (tmp (.equiv mix) i)) =
      word s.mem (addr (.equiv mix) e (tmp (.equiv mix) i)) := by
    have va : Fits (.equiv mix) (tmp (.equiv mix) i) 32 :=
      ⟨by decide, by change _ + 32*i + 32 ≤ _; simp only [size, Kind.depth, Kind.locals]; omega⟩
    exact sub_word (hp.sub va).ha (same _ _ (hp.distinct va hw (.inr (.inl (by change _ + 32*i + 32 ≤ _ + 32*3; omega)))))
  simp only [tmp_eq, off, BitVec.ofNat_eq_ofNat] at eq
  have h0 := eq 0 (by decide); rw [show BitVec.ofNat 64 (32*0) = 0#64 by rfl, BitVec.add_zero] at h0
  rw [input, hx, ← hv, point, point, affine, affine, h0]
  exact Prod.ext (Prod.ext rfl (eq 1 (by decide))) (eq 2 (by decide))

private def WriterContract (k : Kind) (rhs : ArmState → Gej) (extra : Nat) :=
  ∀ e t, Pre k e → t = run (steps (input e) (rhs e) + extra) e →
    Post k e t ∧ result e t = Secp.addEx (normGej (input e)) (normGej (rhs e))

private theorem writer_correct (mix : Bool) : WriterContract (writer mix) (rightPoint mix) (overhead mix) := by
  cases mix
  · have h1 : rightPoint false = second := rfl; have h2 : overhead false = 0 := rfl; rw [h1, h2]
    exact fun _ _ hp hr => sum_correct hp (by rw [Nat.add_zero] at hr; exact hr)
  · have h1 : rightPoint true = lift := rfl; have h2 : overhead true = 168 := rfl; rw [h1, h2]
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
    · rw [Secp.gejDouble]; split <;> first | rfl | exact congrArg (· == 0) (hn _ _)
    · rfl
  · exact congrArg (· == 0) (hn _ _)

private theorem equiv_correct (hp : Pre (.equiv mix) e) (hr : t = run (equivSteps mix e) e) :
    Post (.equiv mix) e t ∧ reg 0 t = bit (Secp.gejEquiv (normGej (input e)) (normGej (rightPoint mix e))) := by
  have esum : ∀ t1, t1 = run (steps (negated e) (rightPoint mix e) + overhead mix) (run 13 (run 224 e)) →
      Ctx (.equiv mix) e t1 (afterSum mix) ∧ reg 20 t1 = addr (.equiv mix) e (tmp (.equiv mix) 3) ∧
      word t1.mem (reg 20 t1 + 96#64) = (Secp.gejAdd (negated e) (normGej (rightPoint mix e))).2 := by
    intro t1 hr1
    obtain ⟨hs, h19, hv⟩ := equiv_neg hp rfl
    obtain ⟨hc, hu, lr, hd, h20, hi, hj⟩ := equiv_prepare hp hs h19 hv rfl
    generalize run 13 (run 224 e) = u at hr1 hc hu lr hd h20 hi hj
    obtain ⟨post, res⟩ := writer_correct mix u t1 hu (by rw [hi, hj]; exact hr1)
    have eff := binary_change post.frame hc.sp hd (by cases mix <;> decide) (by cases mix <;> decide)
    have h := hc.call hp hc.entry (fun _ _ => rfl) post.returns eff (by unfold Writable; cases mix <;> decide)
    rw [lr] at h; have hreg : reg 20 t1 = reg 2 u := (post.returns.2.2.2 _ (by decide)).trans h20
    rw [hi, hj, neg_norm] at res
    refine ⟨h, hreg.trans hd, ?_⟩
    rw [hreg, Secp.gejAdd, ← res]; simp only [result, point, BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨h, h20, hz⟩ := esum _ rfl
  have ebit : ∀ t2, t2 = run 50 (run 2 (run (steps (negated e) (rightPoint mix e) + overhead mix) (run 13 (run 224 e)))) →
      Ctx (.equiv mix) e t2 (afterZero mix) ∧
      reg 0 t2 = bit (Secp.gejEquiv (normGej (input e)) (normGej (rightPoint mix e))) := by
    intro t2 hr2
    generalize run (steps (negated e) (rightPoint mix e) + overhead mix) (run 13 (run 224 e)) = s at hr2 h h20 hz
    obtain ⟨pc, err, pg, lr, hx, hm, keep⟩ := equiv_test mix s _ h.entry rfl
    generalize run 2 s = u at hr2 pc err pg lr hx hm keep
    have he := entry_of h.entry pc err pg keep
    have hl : mem_legal' (reg 0 u) 32 := by
      rw [hx, h20, tmp_eq, show off (32*3) = 96#64 by rfl, BitVec.add_assoc]
      have sub := hp.sub (x := tmp (.equiv mix) 6) (n := 32) (by cases mix <;> decide)
      rw [tmp_eq] at sub; exact sub.ha
    obtain ⟨⟨herr, ret, pr, regs⟩, mem, hv, _⟩ := r4s_fe_is_zero_correct u t2 he hl hr2
    have same := mem.trans hm; rw [show r (.GPR 30) u = _ from lr] at ret
    refine ⟨h.next ⟨ret, pr.trans he.program, sp_aligned_of_sp (regs _ (by decide)) he.sp_aligned, herr⟩
      (fun f hf => (regs f (fun hn => hf (.tail _ hn))).trans (keep f hf)) (by intros; rw [same]) (by intros; rw [same]), ?_⟩
    change reg 0 t2 = bit (feIsZero (word u.mem (reg 0 u))) at hv
    have zero := sum_zero (negated e) (rightPoint mix e); rw [neg_norm] at zero
    rw [hx, hm, hz, zero] at hv; exact hv
  obtain ⟨hs, hv⟩ := ebit _ rfl
  rw [equivSteps, show ∀ n : Nat, n+293 = 224+13+n+2+50+4 by intro n; omega, run_plus,
    run_plus _ 50, run_plus (224+13+_) 2, run_plus (224+13), run_plus 224] at hr
  obtain ⟨pop, hm, hx⟩ := equiv_exit _ _ hp hs hr; obtain ⟨hpc, err, pg, regs⟩ := pop.restore hs hp
  exact ⟨post hp ⟨err, hpc, pg, regs⟩ (by unfold Frame; rw [hm]; exact hs.frame), hx.trans hv⟩

private theorem refine_equiv (p q : gejTy.Sem) :
    CoreJet.eval (.curve .gejEquiv) (pair p q) =
      some (CoreJet.ofBit (Secp.gejEquiv (CurveJet.jacobian p) (CurveJet.jacobian q))) := by
  simp only [pair, CoreJet.eval, CurveJet.eval]; rfl

private theorem refine_ge_equiv (p : gejTy.Sem) (q : geTy.Sem) :
    CoreJet.eval (.curve .gejGeEquiv) (pair p q) =
      some (CoreJet.ofBit (Secp.gejGeEquiv (CurveJet.jacobian p) (CurveJet.affine q))) := by
  simp only [pair, CoreJet.eval, CurveJet.eval]; rfl

theorem r4s_gej_equiv_correct (e t : ArmState) (hp : Pre (.equiv false) e) (hr : t = run (equivSteps false e) e) :
    Post (.equiv false) e t ∧ reg 0 t = bit (Secp.gejEquiv (normGej (input e)) (normGej (second e))) ∧
    CoreJet.eval (.curve .gejEquiv) (pair (CurveJet.putGej (input e)) (CurveJet.putGej (second e))) =
      some (CoreJet.ofBit (reg 0 t != 0#64)) := by
  obtain ⟨post, hv⟩ := equiv_correct hp hr; simp only [rightPoint, Bool.false_eq_true, ↓reduceIte] at hv
  exact ⟨post, hv, by rw [refine_equiv, decode_gej, decode_second, hv, bit_read]⟩

theorem r4s_gej_ge_equiv_correct (e t : ArmState) (hp : Pre (.equiv true) e) (hr : t = run (equivSteps true e) e) :
    Post (.equiv true) e t ∧ reg 0 t = bit (Secp.gejGeEquiv (normGej (input e)) (normGe (affineRhs e))) ∧
    CoreJet.eval (.curve .gejGeEquiv) (pair (CurveJet.putGej (input e)) (CurveJet.putGe (affineRhs e))) =
      some (CoreJet.ofBit (reg 0 t != 0#64)) := by
  obtain ⟨post, hv⟩ := equiv_correct hp hr; simp only [rightPoint, lift, ↓reduceIte] at hv
  have eq : reg 0 t = bit (Secp.gejGeEquiv (normGej (input e)) (normGe (affineRhs e))) := hv
  exact ⟨post, eq, by rw [refine_ge_equiv, decode_gej, eq, bit_read, affineRhs, decode_ge]⟩

/-! ## Arbitrary-limb and branch-reachability witnesses -/

def triple (x y z : Limbs) : Gej := ((val x, val y), val z)

private theorem put_read {p : Addr} (hp : mem_legal' p 96) (x y z : Limbs) (mem : Memory) :
    point p (put p x y z mem) = triple x y z := by
  obtain ⟨h0, h1, h2⟩ := put_loads hp x y z mem; simp only [point, affine, word, triple, h0, h1, h2]

private theorem witness (k : Kind) (x y z u v w : Limbs) :
    ∃ e, Pre k e ∧ input e = triple x y z ∧ second e = triple u v w := by
  obtain ⟨e, he, h0, h1, h2, _, hsp, hm⟩ :=
    CoreJets.args_witness text_program k.pc 0x30000#64 0x40000#64 0x50000#64 0#64
      (put 0x30000#64 x y z (put 0x40000#64 u v w rodataMem))
  refine ⟨e, ⟨he, rodata_mem_loaded fun i hi => by
      have sub := slice (p := rodata_base) (n := rodata_size) (by decide) i 1 (by decide) hi
      rw [hm, put_frame (mem_separate'_of_mem_separate'_of_mem_subset' (by decide) sub),
        put_frame (mem_separate'_of_mem_separate'_of_mem_subset' (by decide) sub)],
    fun i => by cases i <;> simp only [base, reg, stack, h0, h1, h2, hsp] <;> cases k using Kind.each <;> decide,
    fun i j => by cases i <;> cases j <;> simp only [base, reg, stack, h0, h1, h2, hsp] <;> cases k using Kind.each <;> decide⟩,
    ?_, ?_⟩
  · have h := put_read (p := 0x30000#64) (by decide) x y z (put 0x40000#64 u v w rodataMem)
    simp only [memory_rules] at hm; simp only [input, reg, h0, word, point, affine, load, hm] at h ⊢; exact h
  · have h := put_read (p := 0x40000#64) (by decide) u v w rodataMem
    have same (p : Addr) (hp : mem_separate' p 32 0x30000#64 96) : word e.mem p = word (put 0x40000#64 u v w rodataMem) p :=
      sub_word hp.ha (by simp only [memory_rules] at hm; rw [hm, put_frame hp])
    rw [second, reg, h1, point, affine, same _ (by decide), same _ (by decide), same _ (by decide)]; exact h

theorem r4s_gej_add_pre_satisfiable (x y z u v w : Limbs) :
    ∃ e, Pre .add e ∧ input e = triple x y z ∧ second e = triple u v w := witness _ x y z u v w

theorem r4s_gej_add_ge_pre_satisfiable (x y z u v : Limbs) :
    ∃ e, Pre .mixed e ∧ input e = triple x y z ∧ affineRhs e = (val u, val v) := by
  obtain ⟨e, hp, ha, hb⟩ := witness .mixed x y z u v z; exact ⟨e, hp, ha, congrArg Prod.fst hb⟩

theorem r4s_gej_equiv_pre_satisfiable (x y z u v w : Limbs) :
    ∃ e, Pre (.equiv false) e ∧ input e = triple x y z ∧ second e = triple u v w := witness _ x y z u v w

theorem r4s_gej_ge_equiv_pre_satisfiable (x y z u v : Limbs) :
    ∃ e, Pre (.equiv true) e ∧ input e = triple x y z ∧ affineRhs e = (val u, val v) := by
  obtain ⟨e, hp, ha, hb⟩ := witness (.equiv true) x y z u v z; exact ⟨e, hp, ha, congrArg Prod.fst hb⟩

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
