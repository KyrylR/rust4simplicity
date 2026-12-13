import SimplicityCore.Spec.Jets.Secp256k1Arith

import SimplicityBin.ByteMem

/-! # Linked secp256k1 field and scalar primitives

Eight little-endian 32-bit limbs encode each operand.
Carry, borrow and conditional reduction lemmas connect each leaf routine to its arithmetic specification and `SecpJet.eval`. -/

namespace SimplicityBin.Secp256k1Arith

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.SHA256

set_option maxHeartbeats 400000
set_option maxRecDepth 8192

/-- Limb zero holds the least significant 32 bits of the eight-limb value. -/
structure Limbs where mk :: (a b c d e f g h : BitVec 32)

def val (x : Limbs) : Nat :=
  x.a.toNat + x.b.toNat * 2^32 + x.c.toNat * 2^64 + x.d.toNat * 2^96 +
  x.e.toNat * 2^128 + x.f.toNat * 2^160 + x.g.toNat * 2^192 + x.h.toNat * 2^224

theorem val_lt (x : Limbs) : val x < 2^256 := by
  unfold val
  omega

def P : Limbs := ⟨0xfffffc2f, 0xfffffffe, -1, -1, -1, -1, -1, -1⟩
def N : Limbs := ⟨0xd0364141, 0xbfd25e8c, 0xaf48a03b, 0xbaaedce6, 0xfffffffe, -1, -1, -1⟩
def CP : Limbs := ⟨977, 1, 0, 0, 0, 0, 0, 0⟩
def CN : Limbs := ⟨0x2fc9bebf, 0x402da173, 0x50b75fc4, 0x45512319, 1, 0, 0, 0⟩

/-- Add a row of widened limbs, propagating the high word to the next column. -/
def addRow (x y : Limbs) (k : BitVec 32) : Limbs × BitVec 64 :=
  let term := fun v : BitVec 32 => setWidth 64 k * setWidth 64 v
  let a := setWidth 64 x.a + term y.a
  let b := setWidth 64 x.b + (a >>> 32) + term y.b
  let c := setWidth 64 x.c + (b >>> 32) + term y.c
  let d := setWidth 64 x.d + (c >>> 32) + term y.d
  let e := setWidth 64 x.e + (d >>> 32) + term y.e
  let f := setWidth 64 x.f + (e >>> 32) + term y.f
  let g := setWidth 64 x.g + (f >>> 32) + term y.g
  let h := setWidth 64 x.h + (g >>> 32) + term y.h
  (⟨setWidth 32 a, setWidth 32 b, setWidth 32 c, setWidth 32 d,
    setWidth 32 e, setWidth 32 f, setWidth 32 g, setWidth 32 h⟩, h >>> 32)

private theorem column (s x d : BitVec 32) (t : BitVec 64) (ht : t.toNat ≤ d.toNat) :
    let z := setWidth 64 s + t + setWidth 64 d * setWidth 64 x
    (z >>> 32).toNat ≤ d.toNat ∧
    (setWidth 32 z).toNat + 2^32 * (z >>> 32).toNat = s.toNat + t.toNat + d.toNat * x.toNat := by
  have bound : x.toNat ≤ 2^32 - 1 := by omega
  have hm := Nat.mul_le_mul (show d.toNat ≤ 2^32 - 1 by omega) bound
  have hxmul := Nat.mul_le_mul_left d.toNat bound
  simp only [toNat_setWidth, toNat_add, toNat_mul, toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega), Nat.mod_eq_of_lt (show d.toNat < 2^64 by omega)]
  omega

theorem addRow_val (x y : Limbs) (k : BitVec 32) :
    (addRow x y k).2.toNat ≤ k.toNat ∧
    val (addRow x y k).1 + 2^256 * (addRow x y k).2.toNat = val x + k.toNat * val y := by
  have ha := column x.a y.a k 0#64 (Nat.zero_le _)
  simp only [BitVec.add_zero, toNat_zero, Nat.add_zero] at ha
  have hb := column x.b y.b k _ ha.1
  have hc := column x.c y.c k _ hb.1
  have hd := column x.d y.d k _ hc.1
  have he := column x.e y.e k _ hd.1
  have hf := column x.f y.f k _ he.1
  have hg := column x.g y.g k _ hf.1
  have hh := column x.h y.h k _ hg.1

  refine ⟨hh.1, ?_⟩
  simp only [val, addRow, Nat.mul_add, ← Nat.mul_assoc]
  omega

def plus (x y : Limbs) := addRow x y 1#32

theorem plus_val (x y : Limbs) :
    (plus x y).2.toNat ≤ 1 ∧ val (plus x y).1 + 2^256 * (plus x y).2.toNat = val x + val y := by
  simpa only [plus, show (1#32).toNat = 1 from rfl, Nat.one_mul] using addRow_val x y 1#32

def blend (t x y : BitVec 32) := (x &&& (t - 1#32)) ||| (y &&& (0#32 - t))

def select (t : BitVec 64) (x y : Limbs) : Limbs :=
  let k := setWidth 32 t
  ⟨blend k x.a y.a, blend k x.b y.b, blend k x.c y.c, blend k x.d y.d,
   blend k x.e y.e, blend k x.f y.f, blend k x.g y.g, blend k x.h y.h⟩

def reduce (c x : Limbs) (top : BitVec 64) : Limbs :=
  let (y, carry) := plus x c
  select (carry ||| top) x y

def norm (c x : Limbs) : Limbs := reduce c x 0#64

def addMod (c x y : Limbs) : Limbs :=
  let (z, t) := plus (norm c x) (norm c y)
  reduce c z t

private theorem select_zero (x y : Limbs) : select 0#64 x y = x := by
  simp only [select, blend, show setWidth 32 0#64 = 0#32 by rfl,
    show 0#32 - 1#32 = allOnes 32 by rfl, BitVec.sub_self, and_allOnes, and_zero, or_zero]

private theorem select_one (x y : Limbs) : select 1#64 x y = y := by
  simp only [select, blend, show setWidth 32 1#64 = 1#32 by rfl,
    show 0#32 - 1#32 = allOnes 32 by rfl, BitVec.sub_self, and_allOnes, and_zero, zero_or]

private theorem bit_cases (t : BitVec 64) (ht : t.toNat ≤ 1) : t = 0#64 ∨ t = 1#64 := by
  simp only [← BitVec.toNat_inj, toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem reduce_val {c : Limbs} {m : Nat} (hc : val c + m = 2^256) (x : Limbs)
    (t : BitVec 64) (ht : t.toNat ≤ 1) (hx : val x + 2^256 * t.toNat < 2 * m) :
    val (reduce c x t) = (val x + 2^256 * t.toNat) % m := by
  obtain ⟨hb, hs⟩ := plus_val x c
  have hl := val_lt (plus x c).1
  rcases hp : plus x c with ⟨z, k⟩
  simp only [reduce, hp] at hb hs hl ⊢
  have h0 : (0#64).toNat = 0 := rfl
  have h1 : (1#64).toNat = 1 := rfl

  rcases bit_cases k hb with h | h <;> rcases bit_cases t ht with rfl | rfl
  all_goals
    rw [h] at hs
    simp only [h, BitVec.reduceOr, select_zero, select_one]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  case inr.inr => omega
  all_goals
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem norm_val {c : Limbs} {m : Nat} (hc : val c + m = 2^256)
    (hm : 2^256 ≤ 2 * m) (x : Limbs) : val (norm c x) = val x % m := by
  have he : val x + 2^256 * (0#64).toNat = val x := by
    rw [show (0#64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  exact (reduce_val hc x 0#64 (by decide) (he.symm ▸ Nat.lt_of_lt_of_le (val_lt x) hm)).trans
    (congrArg (· % m) he)

theorem addMod_val {c : Limbs} {m : Nat} (hc : val c + m = 2^256)
    (hm : 2^256 ≤ 2 * m) (x y : Limbs) : val (addMod c x y) = (val x + val y) % m := by
  obtain ⟨ht, hz⟩ := plus_val (norm c x) (norm c y)
  rw [norm_val hc hm, norm_val hc hm] at hz
  have hx := Nat.mod_lt (val x) (show 0 < m by omega)
  have hy := Nat.mod_lt (val y) (show 0 < m by omega)
  have hlt : val (plus (norm c x) (norm c y)).1 + 2^256 * (plus (norm c x) (norm c y)).2.toNat < 2 * m := by
    rw [hz]
    omega
  exact (reduce_val hc _ _ ht hlt).trans ((congrArg (· % m) hz).trans (Nat.add_mod _ _ _).symm)

def minus (x : Limbs) : Limbs × BitVec 64 :=
  let a := 0#64 - setWidth 64 x.a
  let b := (0#64 - (a >>> 63)) - setWidth 64 x.b
  let c := (0#64 - (b >>> 63)) - setWidth 64 x.c
  let d := (0#64 - (c >>> 63)) - setWidth 64 x.d
  let e := (0#64 - (d >>> 63)) - setWidth 64 x.e
  let f := (0#64 - (e >>> 63)) - setWidth 64 x.f
  let g := (0#64 - (f >>> 63)) - setWidth 64 x.g
  let t := setWidth 64 x.h + (g >>> 63)
  (⟨setWidth 32 a, setWidth 32 b, setWidth 32 c, setWidth 32 d,
    setWidth 32 e, setWidth 32 f, setWidth 32 g, 0#32 - setWidth 32 t⟩, t)

private theorem limb_sub (x : BitVec 32) (b : BitVec 64) (hb : b.toNat ≤ 1) :
    let z := 0#64 - b - setWidth 64 x
    (z >>> 63).toNat ≤ 1 ∧
    (setWidth 32 z).toNat + x.toNat + b.toNat = 2^32 * (z >>> 63).toNat := by
  have := x.isLt
  simp only [toNat_setWidth, toNat_sub, toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    toNat_ofNat, Nat.reducePow, Nat.zero_mod] at *
  omega

private theorem minus_val (x : Limbs) :
    ((minus x).2 = 0#64 ∧ val x = 0 ∧ val (minus x).1 = 0) ∨
    ((minus x).2 ≠ 0#64 ∧ 0 < val x ∧ val (minus x).1 + val x = 2^256) := by
  have ha := limb_sub x.a 0#64 (by decide)
  simp only [BitVec.sub_self, toNat_ofNat, Nat.zero_mod, Nat.add_zero] at ha
  have hb := limb_sub x.b _ ha.1
  have hc := limb_sub x.c _ hb.1
  have hd := limb_sub x.d _ hc.1
  have he := limb_sub x.e _ hd.1
  have hf := limb_sub x.f _ he.1
  have hg := limb_sub x.g _ hf.1

  have last (u : BitVec 64) (hu : u.toNat ≤ 1) :
      let t := setWidth 64 x.h + u
      (t = 0#64 ∧ x.h.toNat + u.toNat = 0 ∧ (0#32 - setWidth 32 t).toNat = 0) ∨
      (t ≠ 0#64 ∧ (0#32 - setWidth 32 t).toNat + x.h.toNat + u.toNat = 2^32) := by
    simp only [ne_eq, ← BitVec.toNat_inj, toNat_sub, toNat_add, toNat_setWidth, toNat_ofNat, Nat.reducePow]
    omega
  have ht := last _ hg.1

  have hl := val_lt (minus x).1
  simp only [val, minus] at hl ⊢
  rcases ht with ⟨h, h', h''⟩ | ⟨h, h'⟩
  · exact .inl ⟨h, by omega, by omega⟩
  · exact .inr ⟨h, by omega, by omega⟩

def negate (p x : Limbs) : Limbs :=
  let (d, t) := minus x
  if t = 0#64 then d else (plus d p).1

private theorem negate_val {p x : Limbs} (hx : val x < val p) :
    val (negate p x) = (val p - val x) % val p := by
  simp only [negate]
  rcases minus_val x with ⟨h, h0, hd⟩ | ⟨h, hp, hd⟩
  · rw [ite_eq_left h, hd, h0, Nat.sub_zero, Nat.mod_self]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
    have hl := val_lt (plus (minus x).1 p).1
    obtain ⟨hb, hs⟩ := plus_val (minus x).1 p
    omega

private theorem top_adjust (u : BitVec 32) (k : BitVec 64) :
    setWidth 32 (setWidth 64 (0#32 - u) + k + setWidth 64 (-1 : BitVec 32)) =
      setWidth 32 (setWidth 64 (~~~u) + k) := by
  simp only [BitVec.setWidth_add _ _ (show 32 ≤ 64 by decide), sw32_sw64,
    BitVec.not_eq_neg_add, BitVec.zero_add, BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, BitVec.add_comm (setWidth 32 k), ← BitVec.add_assoc]
  rfl

private theorem negate_words (p x : Limbs) (hp : p.h = -1) :
    negate p x =
    let (z, t) := minus x
    let a := setWidth 64 p.a + setWidth 64 z.a
    let b := setWidth 64 z.b + (a >>> 32) + setWidth 64 p.b
    let c := setWidth 64 z.c + (b >>> 32) + setWidth 64 p.c
    let d := setWidth 64 z.d + (c >>> 32) + setWidth 64 p.d
    let e := setWidth 64 z.e + (d >>> 32) + setWidth 64 p.e
    let f := setWidth 64 z.f + (e >>> 32) + setWidth 64 p.f
    let g := setWidth 64 z.g + (f >>> 32) + setWidth 64 p.g
    let h := setWidth 64 (~~~setWidth 32 t) + (g >>> 32)
    ⟨if t = 0#64 then z.a else setWidth 32 a, if t = 0#64 then z.b else setWidth 32 b,
     if t = 0#64 then z.c else setWidth 32 c, if t = 0#64 then z.d else setWidth 32 d,
     if t = 0#64 then z.e else setWidth 32 e, if t = 0#64 then z.f else setWidth 32 f,
     if t = 0#64 then z.g else setWidth 32 g, if t = 0#64 then 0#32 else setWidth 32 h⟩ := by
  have ht : (minus x).1.h = 0#32 - setWidth 32 (minus x).2 := rfl
  rcases hm : minus x with ⟨d, t⟩
  simp only [negate, hm] at ht ⊢

  by_cases h : t = 0#64
  · subst t
    simp only [↓reduceIte]
    exact congrArg (Limbs.mk d.a d.b d.c d.d d.e d.f d.g) (ht.trans rfl)
  · simp only [h, ↓reduceIte, plus, addRow, BitVec.reduceSetWidth, BitVec.one_mul, hp, ht, top_adjust,
      BitVec.add_comm (setWidth 64 p.a) (setWidth 64 d.a)]

/-! ## Instructions and buffer layout -/

def load (addr : BitVec 64) (m : Memory) : Limbs :=
  ⟨Memory.read_bytes 4 addr m, Memory.read_bytes 4 (addr + 4#64) m,
   Memory.read_bytes 4 (addr + 8#64) m, Memory.read_bytes 4 (addr + 12#64) m,
   Memory.read_bytes 4 (addr + 16#64) m, Memory.read_bytes 4 (addr + 20#64) m,
   Memory.read_bytes 4 (addr + 24#64) m, Memory.read_bytes 4 (addr + 28#64) m⟩

theorem load_stores {a : BitVec 64} (h : mem_legal' a 32) (m : Memory)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    load a (Memory.write_bytes 8 (a + 24#64) (a7 ++ a6) (Memory.write_bytes 8 (a + 16#64)
      (a5 ++ a4) (Memory.write_bytes 8 (a + 8#64) (a3 ++ a2) (Memory.write_bytes 8 a (a1 ++ a0) m)))) =
    ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := by
  simp only [load, Limbs.mk.injEq]
  exact stp4_seq_readback m a h a0 a1 a2 a3 a4 a5 a6 a7

private theorem ubfx_hi (v : BitVec 64) (k : Nat) (hk : k < 64) :
    v.rotateRight k &&& 18446744073709551615#64 &&& (allOnes 64 >>> k) = v >>> k := by
  rw [mask_all, and_allOnes]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_and, getLsbD_rotateRight, getLsbD_ushiftRight, getLsbD_allOnes, Nat.mod_eq_of_lt hk]
  by_cases h : k + i < 64
  · simp [h, show i < 64 - k by omega]
  · simp [h, getLsbD_of_ge v (k + i) (by omega)]

theorem lsr32 (v : BitVec 64) :
    v.rotateRight 32 &&& 18446744073709551615#64 &&& 4294967295#64 = v >>> 32 := by
  rw [mask_lo32]
  exact ubfx_hi v 32 (by decide)

private theorem ext_and (x y : BitVec 32) : setWidth 64 x &&& setWidth 64 y = setWidth 64 (x &&& y) := setWidth_and.symm
private theorem ext_or (x y : BitVec 32) : setWidth 64 x ||| setWidth 64 y = setWidth 64 (x ||| y) := setWidth_or.symm

def volatile : List StateField :=
  [.GPR 0, .GPR 1, .GPR 2, .GPR 3, .GPR 4, .GPR 5, .GPR 6, .GPR 7, .GPR 8,
   .GPR 9, .GPR 10, .GPR 11, .GPR 12, .GPR 13, .GPR 14, .GPR 15, .GPR 16, .GPR 17,
   .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

def Returns (s sf : ArmState) : Prop :=
  read_err sf = .None ∧ read_pc sf = r (.GPR 30) s ∧ sf.program = s.program ∧
  ∀ f, f ∉ volatile → r f sf = r f s

theorem Returns.regs {s sf : ArmState} (hr : Returns s sf) :
    ∀ f, f ∉ volatile → r f sf = r f s :=
  let ⟨_, _, _, regs⟩ := hr
  regs

theorem Returns.entry {pc : BitVec 64} {s sf : ArmState} (hr : Returns s sf)
    (he : Entry text_program pc s) : Entry text_program (r (.GPR 30) s) sf :=
  let ⟨err, pc, program, regs⟩ := hr
  ⟨pc, program.trans he.program, sp_aligned_of_sp (regs _ (by decide)) he.sp_aligned, err⟩

theorem Returns.entry_at {pc target : BitVec 64} {s sf : ArmState} (hr : Returns s sf)
    (he : Entry text_program pc s) (hl : r (.GPR 30) s = target) : Entry text_program target sf :=
  hl ▸ hr.entry he

def stack (s : ArmState) (n : Nat) := r (.GPR 31) s - BitVec.ofNat 64 n

theorem stack_aligned {s t : ArmState} {n : Nat} (h : r (.GPR 31) t = stack s n)
    (ha : CheckSPAlignment s) (hn : (BitVec.ofNat 64 n).toNat % 16 = 0 := by decide) :
    CheckSPAlignment t := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq]
  rw [show r (.GPR 31#5) t = stack s n from h]
  exact sp_aligned_sub ha _ hn

structure WritePre (program : Program) (pc : BitVec 64) (out : BitVec 5) (n : Nat)
    (s : ArmState) : Prop extends Entry program pc s where
  x : mem_separate' (r (.GPR 0) s) 32 (stack s n) n
  dest : mem_separate' (stack s n) n (r (.GPR out) s) 32

def Stores (s sf : ArmState) (out : BitVec 5) (n : Nat) (z : Limbs) : Prop :=
  Returns s sf ∧ load (r (.GPR out) s) sf.mem = z ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR out) s, 32), (stack s n, n)] (sf, s)

theorem stores_intro {s sf : ArmState} {out : BitVec 5} {n : Nat} {z : Limbs}
    (h : read_err sf = .None ∧ read_pc sf = r (.GPR 30) s ∧ sf.program = s.program ∧
      r (.GPR 31) sf = r (.GPR 31) s ∧
      r (.GPR 19) sf = r (.GPR 19) s ∧ r (.GPR 20) sf = r (.GPR 20) s ∧
      r (.GPR 21) sf = r (.GPR 21) s ∧ r (.GPR 22) sf = r (.GPR 22) s ∧
      r (.GPR 23) sf = r (.GPR 23) s ∧ r (.GPR 24) sf = r (.GPR 24) s ∧
      r (.GPR 25) sf = r (.GPR 25) s ∧ r (.GPR 26) sf = r (.GPR 26) s ∧
      r (.GPR 27) sf = r (.GPR 27) s ∧ r (.GPR 28) sf = r (.GPR 28) s ∧
      r (.GPR 29) sf = r (.GPR 29) s ∧ r (.GPR 30) sf = r (.GPR 30) s ∧
      (∀ f, f ∉ [.GPR 19, .GPR 20, .GPR 21, .GPR 22, .GPR 23, .GPR 24, .GPR 25,
        .GPR 26, .GPR 27, .GPR 28, .GPR 29, .GPR 30, .GPR 31] ++ volatile → r f sf = r f s) ∧
      (∀ k a, mem_separate' a k (r (.GPR out) s) 32 → mem_separate' a k (stack s n) n →
        Memory.read_bytes k a sf.mem = Memory.read_bytes k a s.mem) ∧
      load (r (.GPR out) s) sf.mem = z) : Stores s sf out n z := by
  obtain ⟨he, hp, hg, hs, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hr, hm, ho⟩ := h
  refine ⟨⟨he, hp, hg, fun f hf => ?_⟩, ho, fun k a ha => by
    simp only [memory_rules]
    exact hm k a (ha.get 0 1) (ha.get 0 2)⟩

  by_cases h : f ∈ [StateField.GPR 19, .GPR 20, .GPR 21, .GPR 22, .GPR 23, .GPR 24, .GPR 25,
      .GPR 26, .GPR 27, .GPR 28, .GPR 29, .GPR 30, .GPR 31]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact hr f (by simp only [List.mem_append, h, hf, _root_.or_self, not_false_eq_true])

theorem high_word (v : BitVec 64) :
    setWidth 32 (v.rotateRight 32) &&& 4294967295#32 &&& 4294967295#32 = setWidth 32 (v >>> 32) := by
  rw [← lsr32]
  simp only [setWidth_and, BitVec.reduceSetWidth]

private theorem stack_lo {a : BitVec 64} {n : Nat} (h : mem_legal' a n) (m : Memory)
    (i : BitVec 64) (hi : i.toNat + 16 ≤ n) :
    extractLsb' 0 64 (Memory.read_bytes 16 (a + i) m) = Memory.read_bytes 8 (a + i) m := by
  have hl : mem_legal' (a + i) 16 := by sep_omega h
  generalize hv : Memory.read_bytes 16 (a + i) m = v
  simp_mem
  simp only [Nat.sub_self, BitVec.extractLsBytes]

private theorem stack_hi {a : BitVec 64} {n : Nat} (h : mem_legal' a n) (m : Memory)
    (i : BitVec 64) (hi : i.toNat + 16 ≤ n) :
    extractLsb' 64 64 (Memory.read_bytes 16 (a + i) m) = Memory.read_bytes 8 (a + (i + 8#64)) m := by
  have hl : mem_legal' (a + i) 16 := by sep_omega h
  have hd : (a + i + 8#64).toNat - (a + i).toNat = 8 := by
    sep_omega hl
  rw [← BitVec.add_assoc]
  generalize hv : Memory.read_bytes 16 (a + i) m = v
  simp_mem
  simp only [hd, BitVec.extractLsBytes]

private theorem spill_lo {a : BitVec 64} {n : Nat} (h : mem_legal' a n) (m : Memory)
    (i : BitVec 64) (hi : i.toNat + 16 ≤ n) (y x : BitVec 64) :
    Memory.read_bytes 8 (a + i) (Memory.write_bytes 16 (a + i) (y ++ x) m) = x := by
  rw [← stack_lo h _ i hi, read_bytes_write_bytes_self (by decide), extractLsb'_append_lo64]

private theorem spill_hi {a : BitVec 64} {n : Nat} (h : mem_legal' a n) (m : Memory)
    (i j : BitVec 64) (hij : i = j + 8#64) (hj : j.toNat + 16 ≤ n) (y x : BitVec 64) :
    Memory.read_bytes 8 (a + i) (Memory.write_bytes 16 (a + j) (y ++ x) m) = y := by
  rw [hij, ← stack_hi h _ j hj, read_bytes_write_bytes_self (by decide), extractLsb'_append_hi64]

private theorem adc_pair (x y a b : BitVec 32) :
    (AddWithCarry (setWidth 64 b) (setWidth 64 a) (AddWithCarry x y 0#1).snd.c).fst =
      setWidth 64 a + ((setWidth 64 x + setWidth 64 y) >>> 32) + setWidth 64 b := by
  rw [awc32_c0]
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry, toNat_setWidth, toNat_add, toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  split <;> simp only [toNat_ofNat, Nat.reducePow] at * <;> omega

private theorem low_add (x y : BitVec 32) : setWidth 32 (setWidth 64 x + setWidth 64 y) = x + y := by
  rw [setWidth_add _ _ (by decide), sw32_sw64, sw32_sw64]

theorem high_or (x y : BitVec 64) :
    setWidth 32 ((x ||| y) >>> 32) = setWidth 32 ((x >>> 32) ||| (y >>> 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [getLsbD_setWidth, getLsbD_or, getLsbD_ushiftRight]

private theorem pop32 (sp : BitVec 64) : sp + 18446744073709551584#64 + 32#64 = sp := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]

theorem low_rotate (x : BitVec 64) :
    setWidth 64 (setWidth 32 (x.rotateRight 32)) &&& 4294967295#64 &&& 4294967295#64 =
      setWidth 64 (setWidth 32 (x >>> 32)) := by
  rw [← high_word, setWidth_and, setWidth_and]
  rfl

private theorem asr63 (x : BitVec 64) :
    (show BitVec 64 from replicate 64 (extractLsb' 63 1 x)) &&& 18446744073709551614#64 |||
      x.rotateRight 63 &&& 18446744073709551615#64 &&& 1#64 = 0#64 - (x >>> 63) := by
  have hr : x.rotateRight 63 &&& 18446744073709551615#64 &&& 1#64 = x >>> 63 := by
    rw [show 1#64 = allOnes 64 >>> 63 by decide]
    exact ubfx_hi x 63 (by decide)
  have he : extractLsb' 63 1 x = setWidth 1 (x >>> 63) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [getLsbD_ushiftRight, hi]

  rw [hr, he]
  have : (x >>> 63).toNat ≤ 1 := by
    rw [toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rcases bit_cases _ this with h | h <;> rw [h] <;> decide +kernel

private theorem adds_zero (x y : BitVec 64) : (AddWithCarry x y 0#1).snd.z = 1#1 ↔ x + y = 0#64 := by
  have hz : (AddWithCarry x y 0#1).snd.z = (if (AddWithCarry x y 0#1).fst = 0#64 then 1#1 else 0#1) := rfl
  rw [hz, fst_AddWithCarry_eq_add]
  split <;> rename_i h <;> simp [h]

private theorem mux (p : Prop) [Decidable p] (a b : BitVec 32) :
    (if p then a else 0#32) ||| (if p then 0#32 else b) = if p then a else b := by
  by_cases h : p <;> simp [h]

theorem swap_mask (t x : BitVec 32) : (t - 1#32) &&& x = x &&& (t - 1#32) := BitVec.and_comm _ _
theorem carry_first (x : BitVec 32) (v : BitVec 64) :
    (v >>> 32) + setWidth 64 x = setWidth 64 x + (v >>> 32) := BitVec.add_comm _ _
theorem arm_shift (x : BitVec 64) (n : Nat) : x.ushiftRight n = x >>> n := rfl

private def zeroBit (x : Limbs) : BitVec 64 :=
  if x.h ||| (x.g ||| (x.f ||| (x.e ||| (x.d ||| (x.c ||| (x.b ||| x.a)))))) = 0#32 then 1#64 else 0#64

private theorem zeroBit_val (x : Limbs) : zeroBit x = if val x == 0 then 1#64 else 0#64 := by
  simp only [zeroBit, BitVec.or_eq_zero_iff]
  simp only [← BitVec.toNat_inj, toNat_ofNat, Nat.zero_mod, val, beq_iff_eq]
  split <;> split <;> first | rfl | omega

private theorem oddBit_val (x : Limbs) :
    setWidth 64 (x.a &&& 1#32) = if val x % 2 == 1 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [val, beq_iff_eq, toNat_sw64, toNat_and, show (1#32).toNat = 1 by rfl, Nat.and_one_is_mod]
  split <;> simp only [toNat_ofNat, Nat.reducePow, Nat.reduceMod] <;> omega

private theorem cset_zero (x : BitVec 32) :
    setWidth 64 (if ¬ (AddWithCarry x 4294967295#32 1#1).snd.z = 1#1 then 0#32 else 1#32) =
      if x = 0#32 then 1#64 else 0#64 := by
  simp only [cmp_zero]
  by_cases h : x = 0#32 <;> simp [h]

private theorem cmp64_zero (x : BitVec 64) :
    (AddWithCarry x 18446744073709551615#64 1#1).snd.z = 1#1 ↔ x = 0#64 := by
  rw [awc_z_eq x 18446744073709551615#64 0 (by decide), ← BitVec.toNat_inj]
  rfl

private theorem parity (a b : BitVec 32) (k : BitVec 64) (hk : k.toNat ≤ 1) :
    setWidth 64 (if k = 0#64 then a &&& 1#32 else 0#32) |||
        setWidth 64 b &&& setWidth 64 (setWidth 32 k) =
      setWidth 64 (blend (setWidth 32 k) a b) &&& 1#64 := by
  rcases bit_cases k hk with rfl | rfl <;>
    simp only [blend, BitVec.reduceSetWidth, BitVec.reduceSub, BitVec.reduceEq, ite_true, ite_false,
      show 4294967295#32 = allOnes 32 by rfl, and_zero, and_allOnes, or_zero, zero_or, setWidth_and]

/-! ## Execution macros and contracts -/

def arg (s : ArmState) (i : BitVec 5) : Nat := val (load (r (.GPR i) s) s.mem)

theorem read_val (x : Limbs) : SecpJet.read (SecpJet.write (val x)) = val x := by
  unfold SecpJet.read SecpJet.write
  rw [(Ty.wordEquiv 8).right_inv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (val_lt x)

theorem read_arg (s : ArmState) (i : BitVec 5) : SecpJet.read (SecpJet.write (arg s i)) = arg s i :=
  read_val _

private theorem cp_val : val CP + secpP = 2^256 := by decide +kernel
private theorem cn_val : val CN + secpN = 2^256 := by decide +kernel
private theorem p_large : 2^256 ≤ 2 * secpP := by decide +kernel
private theorem n_large : 2^256 ≤ 2 * secpN := by decide +kernel

private theorem neg_val {c p : Limbs} {m : Nat} (hc : val c + m = 2^256)
    (hm : 2^256 ≤ 2 * m) (hp : val p = m) (x : Limbs) :
    val (negate p (norm c x)) = (m - val x % m) % m := by
  have h : val (norm c x) < val p := by
    rw [hp, norm_val hc hm]
    exact Nat.mod_lt _ (by omega)
  rw [negate_val h, hp, norm_val hc hm]

def WordResult (s sf : ArmState) (out : BitVec 5) (n expected : Nat) (jet : (Ty.word 8).Sem) : Prop :=
  Returns s sf ∧ MEM_UNCHANGED_EXCEPT [(r (.GPR out) s, 32), (stack s n, n)] (sf, s) ∧
  val (load (r (.GPR out) s) sf.mem) = expected ∧ SecpJet.write (val (load (r (.GPR out) s) sf.mem)) = jet

structure Exclusive (s : ArmState) (out : BitVec 5) (n : Nat) : Prop where
  text : mem_separate' text_base text_size (r (.GPR out) s) 32
  textStack : mem_separate' text_base text_size (stack s n) n
  rodata : mem_separate' rodata_base rodata_size (r (.GPR out) s) 32
  rodataStack : mem_separate' rodata_base rodata_size (stack s n) n
  x : mem_separate' (r (.GPR 0) s) 32 (r (.GPR out) s) 32
  y : out = 2 → mem_separate' (r (.GPR 1) s) 32 (r (.GPR out) s) 32 ∧
    mem_separate' (r (.GPR 1) s) 32 (stack s n) n

def Preserved (s sf : ArmState) (out : BitVec 5) : Prop :=
  read_mem_bytes text_size text_base sf = read_mem_bytes text_size text_base s ∧
  read_mem_bytes rodata_size rodata_base sf = read_mem_bytes rodata_size rodata_base s ∧
  read_mem_bytes 32 (r (.GPR 0) s) sf = read_mem_bytes 32 (r (.GPR 0) s) s ∧
  (out = 2 → read_mem_bytes 32 (r (.GPR 1) s) sf = read_mem_bytes 32 (r (.GPR 1) s) s)

theorem WordResult.preserved {s sf : ArmState} {out : BitVec 5} {n expected : Nat}
    {jet : (Ty.word 8).Sem} {pg : Program} {pc : BitVec 64}
    (h : WordResult s sf out n expected jet) (hp : WritePre pg pc out n s) (he : Exclusive s out n) :
    Preserved s sf out := by
  have frame (a : BitVec 64) (k : Nat) (hd : mem_separate' a k (r (.GPR out) s) 32)
      (hs : mem_separate' a k (stack s n) n) : read_mem_bytes k a sf = read_mem_bytes k a s :=
    h.2.1 _ _ (pairwiseSeparate_three hd hs hp.dest.symm)
  exact ⟨frame _ _ he.text he.textStack, frame _ _ he.rodata he.rodataStack,
    frame _ _ he.x hp.x, fun ho => frame _ _ (he.y ho).1 (he.y ho).2⟩

theorem word_result {s sf : ArmState} {out : BitVec 5} {n expected : Nat} {z : Limbs}
    {jet : (Ty.word 8).Sem} (h : Stores s sf out n z) (hv : val z = expected)
    (he : SecpJet.write expected = jet) : WordResult s sf out n expected jet := by
  obtain ⟨hr, hz, hf⟩ := h
  exact ⟨hr, hf, (congrArg val hz).trans hv, by rw [hz, hv, he]⟩

def BitResult (s sf : ArmState) (expected : Bool) (jet : (Ty.word 0).Sem) : Prop :=
  Returns s sf ∧ sf.mem = s.mem ∧ r (.GPR 0) sf = (if expected then 1#64 else 0#64) ∧
  CoreJet.ofBit (r (.GPR 0) sf != 0#64) = jet

private theorem bit_result {s sf : ArmState} {expected : Bool} {z : BitVec 64}
    {jet : (Ty.word 0).Sem} (h : Returns s sf ∧ sf.mem = s.mem ∧ r (.GPR 0) sf = z)
    (hv : z = if expected then 1#64 else 0#64) (he : CoreJet.ofBit expected = jet) :
    BitResult s sf expected jet := by
  obtain ⟨hr, hm, hz⟩ := h
  refine ⟨hr, hm, hz.trans hv, ?_⟩
  rw [hz, hv, ← he]
  cases expected <;> rfl

local macro "run_store " hp:ident e:ident n:num "with" hx:ident ho:ident hd:ident hf:ident
    "[" pre:Lean.Parser.Tactic.simpLemma,* "]"
    "[" post:Lean.Parser.Tactic.simpLemma,* "]"
    "[" frm:Lean.Parser.Tactic.simpLemma,* "]"
    body:tactic : tactic => `(tactic| (
  obtain ⟨⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩, $hx:ident, $ho:ident⟩ := $hp
  apply stores_intro
  simp only [stack, read_pc, read_err, $e:ident, h_s0_program, BitVec.ofNat_eq_ofNat, $pre,*]
    at $hx:ident $ho:ident h_s0_pc h_s0_err ⊢
  sym_n $n:num
  all_goals first
    | exact sp_aligned_add (by assumption) _ (by decide)
    | exact sp_aligned_sub (by assumption) _ (by decide)
    | skip
  simp only [memory_rules] at *
  mem_simp [$post,*, read_bytes_write_bytes_self, true_and]
  refine ⟨by sym_regs [volatile], fun k a $hd:ident $hf:ident => by mem_simp [$frm,*, Nat.le_refl], ?_⟩
  $body))

local macro "prove_norm " hp:ident e:ident n:num c:ident : tactic => `(tactic|
  run_store $hp $e $n with hx ho hdest hframe [BitVec.sub_eq_add_neg, BitVec.reduceNeg]
    [rdn_wr_sep_a ho, rdn_wr_sep_ab ho, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    [rdn_wr_sep_a hdest, rdn_wr_sep_ab hdest, rdn_wr_sep_ab hframe] (
    mem_simp [load_stores ho.hb, rdn_wr_sep_b hx, rdn_wr_sep_ab hx,
      ldp_lo hx.ha, ldp_lo_a hx.ha, ldp_hi hx.ha, ldp_hi_a hx.ha,
      BitVec.reduceAdd, BitVec.not_not, high_word]
    simp only [load, norm, reduce, select, blend, plus, addRow, BitVec.one_mul, $c:ident, BitVec.or_zero,
      BitVec.reduceSetWidth, BitVec.add_zero, BitVec.add_assoc]
    rfl))

local macro "prove_neg " hp:ident e:ident n:num p:ident c:ident : tactic => `(tactic|
  run_store $hp $e $n with hx ho hdest hframe [BitVec.sub_eq_add_neg, BitVec.reduceNeg]
    [rdn_wr_sep ho, rdn_wr_sep_a ho, rdn_wr_sep_b ho, rdn_wr_sep_ab ho, rdn_wr_disj_a ho.ha,
      extractLsb'_append_lo64, extractLsb'_append_hi64, pop32]
    [rdn_wr_sep_a hdest, rdn_wr_sep_ab hdest, rdn_wr_sep_a hframe, rdn_wr_sep_ab hframe] (
    mem_simp [load_stores ho.hb, rdn_wr_sep hx, rdn_wr_sep_a hx, rdn_wr_sep_b hx, rdn_wr_sep_ab hx,
      ldp_lo hx.ha, ldp_lo_a hx.ha, ldp_hi hx.ha, ldp_hi_a hx.ha,
      BitVec.reduceAdd, BitVec.not_not, high_word, ext_and, ext_or, lsr32]
    rw [negate_words $p _ (by rfl)]
    set_option backward.isDefEq.respectTransparency false in
    simp (config := {maxSteps := 1000000}) only [arm_shift, BitVec.append_zero_width, asr63, adds_zero, mux,
      carry_first, load, norm, reduce, select, blend, plus, addRow, BitVec.one_mul, $c:ident, minus, $p:ident,
      BitVec.or_zero, BitVec.add_zero, BitVec.reduceSetWidth, BitVec.reduceNeg]
    rfl))

local macro "prove_add " hp:ident hy:ident e:ident n:num c:ident : tactic => `(tactic| (
  simp only [stack, BitVec.ofNat_eq_ofNat] at $hy:ident
  run_store $hp $e $n with hx ho hdest hframe [BitVec.ofNat_eq_ofNat]
    [rdn_wr_sep ho, rdn_wr_sep_b ho, rdn_wr_disj ho.ha, extractLsb'_append_lo64,
      extractLsb'_append_hi64, spill_lo ho.ha, spill_hi ho.ha, stack_lo ho.ha, stack_hi ho.ha, BitVec.reduceAdd]
    [rdn_wr_sep_a hdest, rdn_wr_sep_ab hdest, rdn_wr_sep_a hframe] (
    mem_simp [load_stores ho.hb, rdn_wr_sep hx, rdn_wr_sep_a hx,
      ldp_lo hx.ha, ldp_lo_a hx.ha, ldp_hi hx.ha, ldp_hi_a hx.ha,
      rdn_wr_sep $hy, rdn_wr_sep_a $hy, ldp_lo ($hy).ha, ldp_lo_a ($hy).ha, ldp_hi ($hy).ha, ldp_hi_a ($hy).ha,
      BitVec.reduceAdd, BitVec.not_not, high_word, ext_and, ext_or, lsr32]
    set_option backward.isDefEq.respectTransparency false in
    simp (config := {maxSteps := 1000000}) only [arm_shift, sw32_sw64, BitVec.append_zero_width,
      adc_pair, high_or, swap_mask, carry_first, load, norm, reduce, select, blend, plus, addRow,
      BitVec.one_mul, $c:ident, addMod, BitVec.or_zero, BitVec.add_zero, BitVec.reduceSetWidth, low_add]
    rfl)))

local macro "run_predicate " hp:ident hx:ident e:ident n:num : tactic => `(tactic| (
  obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := $hp
  simp only [Returns, read_pc, read_err, $e:ident, h_s0_program, BitVec.ofNat_eq_ofNat] at $hx:ident h_s0_pc h_s0_err ⊢
  sym_n $n:num
  refine ⟨by sym_regs [volatile], ?_⟩))

local macro "prove_is_zero " hp:ident hx:ident e:ident n:num c:ident : tactic => `(tactic| (
  run_predicate $hp $hx $e $n
  mem_simp [ldp_lo $hx:ident, ldp_lo_a $hx:ident, ldp_hi $hx:ident, ldp_hi_a $hx:ident,
    BitVec.reduceAdd, BitVec.not_not, high_word, cset_zero]
  simp only [load, norm, reduce, select, blend, plus, addRow, BitVec.one_mul, $c:ident, zeroBit, BitVec.or_zero,
    BitVec.reduceSetWidth, BitVec.add_zero, BitVec.or_assoc]
  rfl))

section
set_option maxHeartbeats 0

theorem r4s_fe_normalize_correct (s0 sf : ArmState)
    (hp : WritePre text_program entry_r4s_fe_normalize 1 16 s0) (h_run : sf = run 47 s0) :
    WordResult s0 sf 1 16 (feNorm (arg s0 0)) (SecpJet.eval .feNormalize (SecpJet.write (arg s0 0))) :=
  word_result (z := norm CP (load (r (.GPR 0) s0) s0.mem))
    (by prove_norm hp entry_r4s_fe_normalize 47 CP) (norm_val cp_val p_large _) (by simp only [SecpJet.eval, read_arg])

theorem r4s_fe_negate_correct (s0 sf : ArmState)
    (hp : WritePre text_program entry_r4s_fe_negate 1 32 s0) (h_run : sf = run 109 s0) :
    WordResult s0 sf 1 32 (feNeg (arg s0 0)) (SecpJet.eval .feNegate (SecpJet.write (arg s0 0))) :=
  word_result (z := negate P (norm CP (load (r (.GPR 0) s0) s0.mem)))
    (by prove_neg hp entry_r4s_fe_negate 109 P CP)
    (neg_val cp_val p_large (p := P) (by decide +kernel) _) (by simp only [SecpJet.eval, read_arg])

theorem r4s_fe_add_correct (s0 sf : ArmState)
    (hp : WritePre text_program entry_r4s_fe_add 2 160 s0)
    (hy : mem_separate' (r (.GPR 1) s0) 32 (stack s0 160) 160) (h_run : sf = run 171 s0) :
    WordResult s0 sf 2 160 (feAdd (arg s0 0) (arg s0 1))
      (SecpJet.eval .feAdd (SecpJet.write (arg s0 0), SecpJet.write (arg s0 1))) :=
  word_result (z := addMod CP (load (r (.GPR 0) s0) s0.mem) (load (r (.GPR 1) s0) s0.mem))
    (by prove_add hp hy entry_r4s_fe_add 171 CP) (addMod_val cp_val p_large _ _) (by simp only [SecpJet.eval, read_arg])

theorem r4s_fe_is_zero_correct (s0 sf : ArmState)
    (hp : Entry text_program entry_r4s_fe_is_zero s0)
    (hx : mem_legal' (r (.GPR 0) s0) 32) (h_run : sf = run 50 s0) :
    BitResult s0 sf (feIsZero (arg s0 0)) (SecpJet.eval .feIsZero (SecpJet.write (arg s0 0))) :=
  bit_result (z := zeroBit (norm CP (load (r (.GPR 0) s0) s0.mem)))
    (by prove_is_zero hp hx entry_r4s_fe_is_zero 50 CP)
    (by
      rw [zeroBit_val, norm_val cp_val p_large]
      rfl) (by simp only [SecpJet.eval, read_arg])

theorem r4s_fe_is_odd_correct (s0 sf : ArmState)
    (hp : Entry fe_is_odd_program entry_r4s_fe_is_odd s0)
    (hx : mem_legal' (r (.GPR 0) s0) 32) (h_run : sf = run 20 s0) :
    BitResult s0 sf (feIsOdd (arg s0 0)) (SecpJet.eval .feIsOdd (SecpJet.write (arg s0 0))) := by
  refine bit_result (z := setWidth 64 ((norm CP (load (r (.GPR 0) s0) s0.mem)).a &&& 1#32))
    ?_ (by
      rw [oddBit_val, norm_val cp_val p_large]
      rfl) (by simp only [SecpJet.eval, read_arg])

  run_predicate hp hx entry_r4s_fe_is_odd 20
  mem_simp [ldp_lo hx, ldp_lo_a hx, ldp_hi hx, ldp_hi_a hx, BitVec.reduceAdd, lsr32, cmp64_zero, low_rotate]

  let x := load (r (.GPR 0#5) s0) s0.mem
  have h := parity x.a (plus x CP).1.a _ (plus_val x CP).1
  simp only [x, load, norm, reduce, select, plus, addRow, BitVec.one_mul, CP, BitVec.or_zero,
    BitVec.reduceSetWidth, BitVec.add_zero] at h ⊢
  exact h

theorem r4s_scalar_normalize_correct (s0 sf : ArmState)
    (hp : WritePre scalar_normalize_program entry_r4s_scalar_normalize 1 16 s0) (h_run : sf = run 58 s0) :
    WordResult s0 sf 1 16 (scNorm (arg s0 0)) (SecpJet.eval .scalarNormalize (SecpJet.write (arg s0 0))) :=
  word_result (z := norm CN (load (r (.GPR 0) s0) s0.mem))
    (by prove_norm hp entry_r4s_scalar_normalize 58 CN) (norm_val cn_val n_large _)
    (by simp only [SecpJet.eval, read_arg])

theorem r4s_scalar_negate_correct (s0 sf : ArmState)
    (hp : WritePre scalar_negate_program entry_r4s_scalar_negate 1 32 s0) (h_run : sf = run 127 s0) :
    WordResult s0 sf 1 32 (scNeg (arg s0 0)) (SecpJet.eval .scalarNegate (SecpJet.write (arg s0 0))) :=
  word_result (z := negate N (norm CN (load (r (.GPR 0) s0) s0.mem)))
    (by prove_neg hp entry_r4s_scalar_negate 127 N CN)
    (neg_val cn_val n_large (p := N) (by decide +kernel) _) (by simp only [SecpJet.eval, read_arg])

theorem r4s_scalar_add_correct (s0 sf : ArmState)
    (hp : WritePre scalar_add_program entry_r4s_scalar_add 2 176 s0)
    (hy : mem_separate' (r (.GPR 1) s0) 32 (stack s0 176) 176) (h_run : sf = run 196 s0) :
    WordResult s0 sf 2 176 (scAdd (arg s0 0) (arg s0 1))
      (SecpJet.eval .scalarAdd (SecpJet.write (arg s0 0), SecpJet.write (arg s0 1))) :=
  word_result (z := addMod CN (load (r (.GPR 0) s0) s0.mem) (load (r (.GPR 1) s0) s0.mem))
    (by prove_add hp hy entry_r4s_scalar_add 196 CN) (addMod_val cn_val n_large _ _)
    (by simp only [SecpJet.eval, read_arg])

theorem r4s_scalar_is_zero_correct (s0 sf : ArmState)
    (hp : Entry scalar_is_zero_program entry_r4s_scalar_is_zero s0)
    (hx : mem_legal' (r (.GPR 0) s0) 32) (h_run : sf = run 61 s0) :
    BitResult s0 sf (scIsZero (arg s0 0)) (SecpJet.eval .scalarIsZero (SecpJet.write (arg s0 0))) :=
  bit_result (z := zeroBit (norm CN (load (r (.GPR 0) s0) s0.mem)))
    (by prove_is_zero hp hx entry_r4s_scalar_is_zero 61 CN)
    (by
      rw [zeroBit_val, norm_val cn_val n_large]
      rfl) (by simp only [SecpJet.eval, read_arg])

end

/-! ## Realizing arbitrary inputs in a legal entry state -/

def store (a : BitVec 64) (x : Limbs) (m : Memory) : Memory :=
  Memory.write_bytes 8 (a + 24#64) (x.h ++ x.g)
    (Memory.write_bytes 8 (a + 16#64) (x.f ++ x.e)
      (Memory.write_bytes 8 (a + 8#64) (x.d ++ x.c) (Memory.write_bytes 8 a (x.b ++ x.a) m)))

theorem load_store {a : BitVec 64} (h : mem_legal' a 32) (x : Limbs) (m : Memory) :
    load a (store a x m) = x := load_stores h m x.a x.b x.c x.d x.e x.f x.g x.h

theorem store_frame {a b : BitVec 64} {n : Nat} (h : mem_separate' a n b 32) (x : Limbs) (m : Memory) :
    Memory.read_bytes n a (store b x m) = Memory.read_bytes n a m := stp4_seq_frame m b n a h _ _ _ _

theorem load_other {a b : BitVec 64} (h : mem_separate' a 32 b 32) (x : Limbs) (m : Memory) :
    load a (store b x m) = load a m := by
  mem_simp [load, store, rdn_wr_sep h, rdn_wr_sep_a h, rdn_wr_sep_b h, rdn_wr_sep_ab h]

private theorem input_state (program : Program) (entry : BitVec 64) (base : Memory) (x y : Limbs) :
    ∃ s : ArmState, Entry program entry s ∧
      r (.GPR 0) s = 0x30000#64 ∧ r (.GPR 1) s = 0x30020#64 ∧ r (.GPR 2) s = 0x30040#64 ∧
      r (.GPR 31) s = 0x300000000#64 ∧
      load (r (.GPR 0) s) s.mem = x ∧ load (r (.GPR 1) s) s.mem = y ∧
      (∀ k a, mem_separate' a k 0x30000#64 32 → mem_separate' a k 0x30020#64 32 →
        read_mem_bytes k a s = Memory.read_bytes k a base) := by
  obtain ⟨s, he, h0, h1, h2, _, hsp, hm⟩ :=
    args_witness program entry 0x30000#64 0x30020#64 0x30040#64 0#64 (store 0x30000#64 x (store 0x30020#64 y base))
  have h : mem_separate' 0x30020#64 32 0x30000#64 32 := by simp [mem_separate'.iff_omega]

  refine ⟨s, he, h0, h1, h2, hsp, ?_, ?_, fun k a hx hy => by
    rw [hm, store_frame hx, store_frame hy]⟩
  all_goals
    simp only [memory_rules] at hm
    simp only [h0, h1, load, hm]
  · exact load_store h.hb x _
  · exact (load_other h x _).trans (load_store h.ha y base)

private theorem stack_addr {n : Nat} (hn : n ≤ 65536) :
    (0x300000000#64 - BitVec.ofNat 64 n).toNat = 0x300000000 - n := by
  have hn' : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [toNat_sub_of_not_usubOverflow, hn']
  · rfl
  · simp only [usubOverflow, hn', decide_eq_true_eq, show (0x300000000#64).toNat = 0x300000000 by rfl]
    omega

theorem exclusive_pre_satisfiable (program : Program) (entry : BitVec 64) (n : Nat)
    (hn : n ≤ 65536) (base : Memory) (x y : Limbs) :
    ∃ s, WritePre program entry 1 n s ∧ Exclusive s 1 n ∧
      WritePre program entry 2 n s ∧ Exclusive s 2 n ∧
      load (r (.GPR 0) s) s.mem = x ∧ load (r (.GPR 1) s) s.mem = y ∧
      read_mem_bytes text_size text_base s = Memory.read_bytes text_size text_base base ∧
      read_mem_bytes rodata_size rodata_base s = Memory.read_bytes rodata_size rodata_base base := by
  obtain ⟨s, he, h0, h1, h2, hsp, hx, hy, hm⟩ := input_state program entry base x y
  have hl : Memory.Region.pairwiseSeparate
      [(r (.GPR 0) s, 32), (r (.GPR 1) s, 32), (r (.GPR 2) s, 32),
       (stack s n, n), (text_base, text_size), (rodata_base, rodata_size)] := by
    simp only [stack, hsp, h0, h1, h2, Memory.Region.pairwiseSeparate, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Memory.Region.separate,
      mem_separate'.iff_omega, stack_addr hn, text_base, text_size, rodata_base, rodata_size]
    simp
    omega

  exact ⟨s, ⟨he, hl.get 0 3, hl.get 3 1⟩, ⟨hl.get 4 1, hl.get 4 3, hl.get 5 1, hl.get 5 3, hl.get 0 1, by simp⟩,
    ⟨he, hl.get 0 3, hl.get 3 2⟩,
    ⟨hl.get 4 2, hl.get 4 3, hl.get 5 2, hl.get 5 3, hl.get 0 2, fun _ => ⟨hl.get 1 2, hl.get 1 3⟩⟩,
    hx, hy, hm _ _ (by decide) (by decide), hm _ _ (by decide) (by decide)⟩

private theorem write_witness (program : Program) (entry : BitVec 64) (n : Nat) (hn : n ≤ 65536) (x : Limbs) :
    ∃ s, WritePre program entry 1 n s ∧ load (r (.GPR 0) s) s.mem = x := by
  obtain ⟨s, hp, _, _, _, hx, _⟩ := exclusive_pre_satisfiable program entry n hn rodataMem x x
  exact ⟨s, hp, hx⟩

private theorem add_witness (program : Program) (entry : BitVec 64) (n : Nat) (hn : n ≤ 65536) (x y : Limbs) :
    ∃ s, WritePre program entry 2 n s ∧ mem_separate' (r (.GPR 1) s) 32 (stack s n) n ∧
      load (r (.GPR 0) s) s.mem = x ∧ load (r (.GPR 1) s) s.mem = y := by
  obtain ⟨s, _, _, hp, he, hx, hy, _⟩ := exclusive_pre_satisfiable program entry n hn rodataMem x y
  exact ⟨s, hp, (he.y rfl).2, hx, hy⟩

private theorem pred_witness (program : Program) (entry : BitVec 64) (x : Limbs) :
    ∃ s, Entry program entry s ∧ mem_legal' (r (.GPR 0) s) 32 ∧ load (r (.GPR 0) s) s.mem = x := by
  obtain ⟨s, he, h0, _, _, _, hx, _⟩ := input_state program entry rodataMem x x
  refine ⟨s, he, ?_, hx⟩
  rw [h0]
  simp [mem_legal'.iff_omega]

specialize_theorem r4s_fe_normalize_pre_satisfiable :=
  write_witness text_program entry_r4s_fe_normalize 16 (by decide)
specialize_theorem r4s_fe_negate_pre_satisfiable :=
  write_witness text_program entry_r4s_fe_negate 32 (by decide)
specialize_theorem r4s_fe_add_pre_satisfiable :=
  add_witness text_program entry_r4s_fe_add 160 (by decide)
specialize_theorem r4s_fe_is_zero_pre_satisfiable :=
  pred_witness text_program entry_r4s_fe_is_zero
specialize_theorem r4s_fe_is_odd_pre_satisfiable :=
  pred_witness fe_is_odd_program entry_r4s_fe_is_odd
specialize_theorem r4s_scalar_normalize_pre_satisfiable :=
  write_witness scalar_normalize_program entry_r4s_scalar_normalize 16 (by decide)
specialize_theorem r4s_scalar_negate_pre_satisfiable :=
  write_witness scalar_negate_program entry_r4s_scalar_negate 32 (by decide)
specialize_theorem r4s_scalar_add_pre_satisfiable :=
  add_witness scalar_add_program entry_r4s_scalar_add 176 (by decide)
specialize_theorem r4s_scalar_is_zero_pre_satisfiable :=
  pred_witness scalar_is_zero_program entry_r4s_scalar_is_zero

end SimplicityBin.Secp256k1Arith
