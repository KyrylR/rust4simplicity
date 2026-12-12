import SimplicityBin.Secp256k1Arith

/-! # Linked secp256k1 field multiplication and squaring

Both leaf functions accumulate the 512-bit product on the stack across 8 passes, then fold
the high part three times via `2^256 ≡ 2^32 + 977 (mod secpP)` and conditionally reduce. -/

namespace SimplicityBin.Secp256k1Mul

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.SHA256

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-! ## Multiply-add rows and 512-bit product -/

def zero : Limbs := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def mac (s x : Limbs) (digit : BitVec 32) : Limbs × BitVec 64 :=
  addRow s x digit

def shift (z : Limbs × BitVec 64) : Limbs :=
  ⟨z.1.b, z.1.c, z.1.d, z.1.e, z.1.f, z.1.g, z.1.h, setWidth 32 z.2⟩

theorem row_val (s x : Limbs) (d : BitVec 32) :
    (mac s x d).1.a.toNat + 2^32 * val (shift (mac s x d)) = val s + d.toNat * val x := by
  obtain ⟨ht, hv⟩ := addRow_val s x d
  unfold mac
  rw [← hv]
  simp only [shift, val, toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ht d.isLt)]
  omega

def limbAt (y : Limbs) : Nat → BitVec 32
  | 0 => y.a | 1 => y.b | 2 => y.c | 3 => y.d
  | 4 => y.e | 5 => y.f | 6 => y.g | _ => y.h

/-- High 256-bit window after `n` passes of schoolbook multiplication. -/
def wideRow (x y : Limbs) : Nat → Limbs
  | 0 => zero
  | i + 1 => shift (mac (wideRow x y i) x (limbAt y i))

/-- Low 32-bit output digit emitted at pass `i`. -/
def wideDigit (x y : Limbs) (i : Nat) : BitVec 32 :=
  (mac (wideRow x y i) x (limbAt y i)).1.a

def wide (x y : Limbs) : Limbs × Limbs :=
  (⟨wideDigit x y 0, wideDigit x y 1, wideDigit x y 2, wideDigit x y 3,
    wideDigit x y 4, wideDigit x y 5, wideDigit x y 6, wideDigit x y 7⟩, wideRow x y 8)

private def lowVal (d : Nat → BitVec 32) : Nat → Nat
  | 0 => 0
  | i + 1 => lowVal d i + 2 ^ (32 * i) * (d i).toNat

private theorem wideRow_val (x y : Limbs) :
    ∀ n, lowVal (wideDigit x y) n + 2 ^ (32 * n) * val (wideRow x y n) =
      lowVal (limbAt y) n * val x
  | 0 => by simp [wideRow, lowVal, zero, val]
  | i + 1 => by
    have ih := wideRow_val x y i
    have hrow := row_val (wideRow x y i) x (limbAt y i)
    have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by rw [Nat.mul_add, Nat.pow_add]
    simp only [lowVal, wideRow, wideDigit]
    rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hrow, Nat.mul_add,
      ← Nat.add_assoc, ih, Nat.add_mul, Nat.mul_assoc]

private theorem wide_val (x y : Limbs) :
    val (wide x y).1 + 2^256 * val (wide x y).2 = val x * val y := by
  have h8 := wideRow_val x y 8
  have hlo : lowVal (wideDigit x y) 8 = val (wide x y).1 := by simp only [lowVal, wide, val]; omega
  have hy : lowVal (limbAt y) 8 = val y := by simp only [lowVal, limbAt, val]; omega
  rw [hlo, hy, Nat.mul_comm (val y)] at h8
  exact h8

/-! ## Pseudo-Mersenne reduction -/

private def join (lo : BitVec 32) (hi : BitVec 64) := setWidth 32 hi ++ lo
private def splitTop (k : BitVec 64) : Limbs := ⟨setWidth 32 k, setWidth 32 (k >>> 32), 0, 0, 0, 0, 0, 0⟩

private theorem split_val (k : BitVec 64) : val (splitTop k) = k.toNat := by
  have := k.isLt
  simp only [val, splitTop, toNat_setWidth, toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0 : BitVec 32).toNat = 0 by rfl]; omega

private theorem join_val (l : BitVec 32) (h : BitVec 64) (hh : h.toNat < 2^32) :
    (join l h).toNat = l.toNat + 2^32 * h.toNat := by
  rw [join, toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt l.isLt, Nat.shiftLeft_eq,
    toNat_setWidth, Nat.mod_eq_of_lt hh]; omega

private theorem join_parts (x : BitVec 64) : join (setWidth 32 x) (x >>> 32) = x := by
  have := x.isLt; apply BitVec.eq_of_toNat_eq
  rw [join_val _ _ (by rw [toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega)]
  simp only [toNat_setWidth, toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

private def fold (l h : Limbs) : Limbs × BitVec 64 :=
  let a := mac l h 977; let b := plus (shift a) h
  (⟨a.1.a, b.1.a, b.1.b, b.1.c, b.1.d, b.1.e, b.1.f, b.1.g⟩, join b.1.h b.2)

private theorem fold_val (l h : Limbs) :
    val (fold l h).1 + 2^256 * (fold l h).2.toNat = val l + 4294968273 * val h := by
  have ha := row_val l h 977; have hb := plus_val (shift (mac l h 977)) h
  simp only [fold, join_val _ _ (Nat.lt_of_le_of_lt hb.1 (by decide))]
  simp only [val, show (977 : BitVec 32).toNat = 977 by rfl] at ha hb ⊢; omega

private def lastRow (l : Limbs) (k : BitVec 64) : Limbs × BitVec 64 :=
  let a := setWidth 64 l.a + setWidth 64 (setWidth 32 k) * 977#64
  let b := setWidth 64 l.b + (a >>> 32) + k
  let c := setWidth 64 l.c + (b >>> 32); let d := setWidth 64 l.d + (c >>> 32)
  let e := setWidth 64 l.e + (d >>> 32); let f := setWidth 64 l.f + (e >>> 32)
  let g := setWidth 64 l.g + (f >>> 32); let h := setWidth 64 l.h + (g >>> 32)
  (⟨setWidth 32 a, setWidth 32 b, setWidth 32 c, setWidth 32 d,
    setWidth 32 e, setWidth 32 f, setWidth 32 g, setWidth 32 h⟩, h >>> 32)

private theorem last_val (l : Limbs) (k : BitVec 64) (hk : k.toNat ≤ 1) :
    val (lastRow l k).1 + 2^256 * (lastRow l k).2.toNat = val l + 4294968273 * k.toNat := by
  have he : setWidth 64 (setWidth 32 k) = k := by
    apply BitVec.eq_of_toNat_eq
    simp only [toNat_setWidth]
    omega
  have hr : lastRow l k = mac l CP (setWidth 32 k) := by
    simp only [lastRow, mac, addRow, CP, he, BitVec.reduceSetWidth, BitVec.mul_one, BitVec.mul_zero, BitVec.add_zero]
  rw [hr, mac, (addRow_val _ _ _).2, show val CP = 4294968273 by rfl, toNat_setWidth]
  omega

def finish (l h : Limbs) : Limbs :=
  let u := fold l h
  let v := fold u.1 (splitTop u.2)
  let w := lastRow v.1 v.2
  reduce CP w.1 w.2

private theorem fold_mod (l h : Nat) : (l + 4294968273 * h) % secpP = (l + 2^256 * h) % secpP := by
  have he : 2^256 = 4294968273 + secpP := by decide +kernel
  rw [he, Nat.add_mul, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

private theorem finish_val (l h : Limbs) : val (finish l h) = (val l + 2^256 * val h) % secpP := by
  let u := fold l h
  let v := fold u.1 (splitTop u.2)
  let w := lastRow v.1 v.2
  have hu : val u.1 + 2^256 * u.2.toNat = val l + 4294968273 * val h := fold_val _ _
  have hv : val v.1 + 2^256 * v.2.toNat = val u.1 + 4294968273 * u.2.toNat := by
    rw [← split_val u.2]; exact fold_val _ _
  have hl := val_lt l
  have hh := val_lt h
  have hu1 := val_lt u.1
  have hv1 := val_lt v.1
  have h₁ : u.2.toNat ≤ 4294968273 := by omega
  have h₂ : v.2.toNat ≤ 1 := by omega
  have hw : val w.1 + 2^256 * w.2.toNat = val v.1 + 4294968273 * v.2.toNat := last_val _ _ h₂
  have hwlt : val w.1 + 2^256 * w.2.toNat < 2 * secpP := by unfold secpP; omega
  have ht : w.2.toNat ≤ 1 := by unfold secpP at hwlt; omega
  change val (reduce CP w.1 w.2) = _
  rw [reduce_val (show val CP + secpP = 2^256 by decide +kernel) _ _ ht hwlt,
    hw, fold_mod, hv, fold_mod, hu, fold_mod]

/-! ## Machine state, loop passes, and tail reduction -/

def left (s : ArmState) : Limbs :=
  ⟨w32 16 s, w32 15 s, w32 9 s, w32 10 s, w32 11 s, w32 12 s, w32 13 s, w32 14 s⟩

def writeRow (a : BitVec 64) (z : Limbs × BitVec 64) (m : Memory) : Memory :=
  let x := z.1
  Memory.write_bytes 4 (a + 32#64) (setWidth 32 z.2) (Memory.write_bytes 8 (a + 24#64) (x.h ++ x.g)
    (Memory.write_bytes 8 (a + 16#64) (x.f ++ x.e)
      (Memory.write_bytes 8 (a + 8#64) (x.d ++ x.c) (Memory.write_bytes 8 a (x.b ++ x.a) m))))

def scratch : List StateField := [.GPR 19, .GPR 20, .GPR 21, .GPR 22, .GPR 31] ++ volatile

structure Code where
  pg : Program
  entry : BitVec 64
  loop : BitVec 64
  branch : BitVec 64
  tail : BitVec 64
  src : BitVec 5
  out : BitVec 5

def mul : Code := ⟨text_program, entry_r4s_fe_multiply, 0x11c1c, 0x11c90, 0x11c94, 1, 2⟩
def sqr : Code := ⟨text_program, entry_r4s_fe_square, 0x11f24, 0x11f98, 0x11f9c, 0, 1⟩

def addr (s : ArmState) := r (.GPR 17) s + r (.GPR 8) s

def Body (c : Code) (s sf : ArmState) : Prop :=
  r .PC sf = c.branch ∧ r .ERR sf = .None ∧ sf.program = s.program ∧
  r (.GPR 31) sf = r (.GPR 31) s ∧ r (.GPR c.out) sf = r (.GPR c.out) s ∧
  r (.GPR c.src) sf = r (.GPR c.src) s ∧ r (.GPR 17) sf = r (.GPR 17) s ∧
  left sf = left s ∧ r (.GPR 8) sf = r (.GPR 8) s + 4#64 ∧
  r (.FLAG .Z) sf = (AddWithCarry (r (.GPR 8) s + 4#64) 0xffffffffffffffdf#64 1#1).snd.z ∧
  (∀ f, f ∉ scratch → r f sf = r f s) ∧
  sf.mem = writeRow (addr s) (mac (load (addr s) s.mem) (left s)
    (Memory.read_bytes 4 (r (.GPR c.src) s + r (.GPR 8) s) s.mem)) s.mem

def BodyProof (c : Code) : Prop :=
  ∀ s0 sf, Entry c.pg c.loop s0 → mem_legal' (addr s0) 36 → sf = run 29 s0 → Body c s0 sf

set_option maxHeartbeats 1500000 in
theorem bodies : BodyProof mul ∧ BodyProof sqr := by
  constructor <;> intro s0 sf hp ha h_run
  all_goals
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
    simp only [mul, sqr, Body, left, w32, addr, read_pc, read_err, BitVec.ofNat_eq_ofNat]
      at h_s0_pc h_s0_program h_s0_err ha ⊢
    sym_n 29
    simp only [memory_rules] at *
    refine ⟨by sym_regs [scratch, volatile], ?_⟩
    set_option backward.isDefEq.respectTransparency false in
    mem_simp [writeRow, mac, addRow, load, ldp_lo ha, ldp_lo_a ha, ldp_hi ha, ldp_hi_a ha, arm_shift,
      BitVec.reduceAdd, BitVec.append_zero_width, high_word]
    rfl

def frameBase (s : ArmState) := stack s 96

def initial (e : ArmState) : Memory :=
  let a := frameBase e
  let m := Memory.write_bytes 16 (a + 64#64) (r (.GPR 21) e ++ r (.GPR 22) e) e.mem
  let m := Memory.write_bytes 16 (a + 80#64) (r (.GPR 19) e ++ r (.GPR 20) e) m
  Memory.write_bytes 16 a 0#128 (Memory.write_bytes 16 (a + 16#64) 0#128
    (Memory.write_bytes 16 (a + 32#64) 0#128 (Memory.write_bytes 16 (a + 48#64) 0#128 m)))

def Prologue (c : Code) : Prop :=
  ∀ s0 sf, WritePre c.pg c.entry c.out 96 s0 → sf = run 13 s0 →
    r .PC sf = c.loop ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    r (.GPR 31) sf = frameBase s0 ∧ r (.GPR c.out) sf = r (.GPR c.out) s0 ∧
    r (.GPR c.src) sf = r (.GPR c.src) s0 ∧ r (.GPR 17) sf = frameBase s0 ∧
    r (.GPR 8) sf = 0#64 ∧ left sf = load (r (.GPR 0) s0) s0.mem ∧
    (∀ f, f ∉ scratch → r f sf = r f s0) ∧ sf.mem = initial s0

set_option maxHeartbeats 1500000 in
theorem prologues : Prologue mul ∧ Prologue sqr := by
  constructor <;> intro s0 sf hp h_run
  all_goals
    obtain ⟨⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩, hx, _⟩ := hp
    simp only [mul, sqr, frameBase, stack, left, w32, read_pc, read_err, entry_r4s_fe_multiply,
      entry_r4s_fe_square, BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_program h_s0_err hx ⊢
    sym_n 13
    case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned _ (by decide)
    simp only [memory_rules] at *
    mem_simp [load, rdn_wr_sep hx, rdn_wr_sep_a hx, ldp_lo hx.ha, ldp_hi hx.ha,
      ldp_lo_a hx.ha, ldp_hi_a hx.ha, BitVec.reduceAdd, true_and]
    exact ⟨by sym_regs [scratch, volatile], rfl⟩

private theorem zero_read {a : BitVec 64} (ha : mem_legal' a 16) (m : Memory)
    (i : BitVec 64) (hi : i.toNat + 4 ≤ 16) :
    Memory.read_bytes 4 (a + i) (Memory.write_bytes 16 a 0#128 m) = 0#32 := by
  have h : mem_subset' (a + i) 4 a 16 := mem_subset'.of_omega (by have := ha.omega_def; bv_omega)
  rw [Memory.read_bytes_write_bytes_eq_of_mem_subset' h]
  simp [BitVec.extractLsBytes]

theorem zero_load {p : BitVec 64} {n : Nat} (hp : mem_legal' p n) (hn : 32 ≤ n := by decide)
    (m : Memory) :
    load p (Memory.write_bytes 16 p 0#128 (Memory.write_bytes 16 (p + 16#64) 0#128 m)) = zero := by
  have h32 : mem_legal' p 32 := mem_legal'.of_omega (by have := hp.omega_def; omega)
  have h0 : mem_legal' p 16 := by mem_omega
  have h1 : mem_legal' (p + 16#64) 16 := by mem_omega
  have hz {a : BitVec 64} (ha : mem_legal' a 16) (mem : Memory) :
      Memory.read_bytes 4 a (Memory.write_bytes 16 a 0#128 mem) = 0#32 := by
    simpa only [BitVec.add_zero] using zero_read ha mem 0#64 (by decide)
  mem_simp [load, zero, rdn_wr_disj_b h32, hz h0, zero_read h0, hz h1]
  rw [show 20#64 = 16#64 + 4#64 by decide, show 24#64 = 16#64 + 8#64 by decide,
    show 28#64 = 16#64 + 12#64 by decide, ← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc,
    zero_read h1 _ _ (by decide), zero_read h1 _ _ (by decide), zero_read h1 _ _ (by decide)]
  rfl

private theorem initial_zero (e : ArmState) (h : mem_legal' (frameBase e) 96) :
    load (frameBase e) (initial e) = zero :=
  zero_load h (by decide) _

theorem row_read {a : BitVec 64} (ha : mem_legal' a 36) (z : Limbs × BitVec 64) (m : Memory) :
    Memory.read_bytes 4 a (writeRow a z m) = z.1.a ∧ load (a + 4#64) (writeRow a z m) = shift z := by
  mem_simp [writeRow, load, shift, BitVec.add_assoc, BitVec.reduceAdd,
    rdn_wr_disj ha, rdn_wr_disj_a ha, rd4_wr8_lo ha, rd4_wr8_hi ha, rd4_wr8_lo_a ha,
    rd4_wr8_hi_a ha, read_bytes_write_bytes_self, true_and]

theorem row_frame {a p : BitVec 64} {n : Nat} (hd : mem_separate' p n a 36)
    (z : Limbs × BitVec 64) (m : Memory) :
    Memory.read_bytes n p (writeRow a z m) = Memory.read_bytes n p m := by
  mem_simp [writeRow, rdn_wr_sep_a hd, rdn_wr_sep_ab hd, Nat.le_refl]

def Saved (e : ArmState) (m : Memory) : Prop :=
  Memory.read_bytes 16 (frameBase e + 64#64) m = r (.GPR 21) e ++ r (.GPR 22) e ∧
  Memory.read_bytes 16 (frameBase e + 80#64) m = r (.GPR 19) e ++ r (.GPR 20) e

def Outside (e : ArmState) (m : Memory) : Prop :=
  ∀ n a, mem_separate' a n (frameBase e) 96 → Memory.read_bytes n a m = Memory.read_bytes n a e.mem

private theorem initial_frame (e : ArmState) (h : mem_legal' (frameBase e) 96) :
    Saved e (initial e) ∧ Outside e (initial e) :=
  ⟨by mem_simp [Saved, initial, rdn_wr_disj h, rdn_wr_disj_b h, read_bytes_write_bytes_self, true_and],
   fun _ _ hd => by mem_simp [initial, rdn_wr_sep_a hd, rdn_wr_sep_ab hd, Nat.le_refl]⟩

private def off (i : Nat) := BitVec.ofNat 64 (4 * i)
private theorem off_next (i : Nat) : off i + 4#64 = off (i + 1) := by rw [off, off, Nat.mul_succ, BitVec.ofNat_add]
private theorem off_nat {i : Nat} (hi : i ≤ 8) : (off i).toNat = 4 * i := Nat.mod_eq_of_lt (by omega)

def Branch (c : Code) : Prop :=
  ∀ s : ArmState, s.program = c.pg → r .PC s = c.branch → r .ERR s = .None →
    run 1 s = if decide (r (.FLAG .Z) s = 1#1) = false then w .PC c.loop s else w .PC c.tail s

theorem branches : Branch mul ∧ Branch sqr :=
  ⟨fun _ hp hc he => text_program.stepi_eq_0x11c90 hp hc he,
   fun _ hp hc he => text_program.stepi_eq_0x11f98 hp hc he⟩

structure Kernel (c : Code) : Prop where
  start : Prologue c
  body : BodyProof c
  branch : Branch c

structure Frame (c : Code) (e s : ArmState) : Prop where
  prog : s.program = c.pg
  err : r .ERR s = .None
  sp : r (.GPR 31) s = frameBase e
  out : r (.GPR c.out) s = r (.GPR c.out) e
  regs : ∀ f, f ∉ scratch → r f s = r f e
  saved : Saved e s.mem
  outside : Outside e s.mem

private structure Loop (c : Code) (e s : ArmState) (i : Nat) (x y : Limbs) : Prop
    extends Frame c e s where
  pc : r .PC s = if i < 8 then c.loop else c.tail
  src : r (.GPR c.src) s = r (.GPR c.src) e
  base : r (.GPR 17) s = frameBase e
  index : r (.GPR 8) s = off i
  lhs : left s = x
  window : load (frameBase e + off i) s.mem = wideRow x y i
  prefixWords : ∀ j < i, Memory.read_bytes 4 (frameBase e + off j) s.mem = wideDigit x y j

variable {c : Code} {e s : ArmState}

private theorem Frame.align (hp : WritePre c.pg c.entry c.out 96 e) (h : Frame c e s) : CheckSPAlignment s := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq]
  rw [show r (.GPR 31#5) s = frameBase e from h.sp]
  exact sp_aligned_sub hp.sp_aligned 96#64 (by decide)

private theorem start_loop (k : Kernel c) (hp : WritePre c.pg c.entry c.out 96 e) (y : Limbs) :
    Loop c e (run 13 e) 0 (load (r (.GPR 0) e) e.mem) y := by
  obtain ⟨pc, err, pg, sp, out, src, base, idx, lhs, regs, hm⟩ := k.start e _ hp rfl
  obtain ⟨hs, hf⟩ := initial_frame e hp.x.hb
  refine ⟨⟨pg.trans hp.program, err, sp, out, regs, hm.symm ▸ hs, hm.symm ▸ hf⟩, pc, src, base, idx, lhs, ?_, by simp⟩
  rw [hm, show off 0 = 0#64 by rfl, BitVec.add_zero, initial_zero e hp.x.hb]
  rfl

private theorem limbAt_load (a : BitVec 64) (m : Memory) {i : Nat} (hi : i < 8) :
    Memory.read_bytes 4 (a + off i) m = limbAt (load a m) i := by
  match i with
  | 0 => rw [show off 0 = 0#64 by rfl, BitVec.add_zero]; rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

private theorem loop_step (k : Kernel c) (hp : WritePre c.pg c.entry c.out 96 e)
    (hy : mem_separate' (r (.GPR c.src) e) 32 (frameBase e) 96)
    {i : Nat} (hi : i < 8) {x : Limbs} (l : Loop c e s i x (load (r (.GPR c.src) e) e.mem)) :
    Loop c e (run 30 s) (i + 1) x (load (r (.GPR c.src) e) e.mem) := by
  let y := load (r (.GPR c.src) e) e.mem
  let z := mac (wideRow x y i) x (limbAt y i)
  have hf : mem_legal' (frameBase e) 96 := hp.x.hb
  have hn := off_nat (Nat.le_of_lt hi)
  have ha : mem_legal' (frameBase e + off i) 36 :=
    mem_legal'.of_omega (by have := hf.omega_def; bv_omega)
  have he : Entry c.pg c.loop s := ⟨l.pc.trans (ite_eq_left hi), l.prog, l.toFrame.align hp, l.err⟩
  have had : addr s = frameBase e + off i := by rw [addr, l.base, l.index]
  have hb := k.body s _ he (had.symm ▸ ha) rfl
  rw [show 30 = 29 + 1 by rfl, run_plus]
  generalize run 29 s = t at hb ⊢
  obtain ⟨pc, err, pg, sp, out, src, base, lhs, idx, flag, regs, hm⟩ := hb
  rw [l.index, off_next, off, cmp_z _ 32 _ (by decide) (by omega)] at flag
  rw [k.branch _ (pg.trans l.prog) pc err]
  have hpc : (if decide (r (.FLAG .Z) t = 1#1) = false then w .PC c.loop t else w .PC c.tail t) =
      w .PC (if i + 1 < 8 then c.loop else c.tail) t := by
    by_cases hi' : i + 1 < 8
    · simp [flag, hi', show 4 * (i + 1) ≠ 32 by omega]
    · simp [flag, hi', show 4 * (i + 1) = 32 by omega]
  rw [hpc]
  have hy' : mem_separate' (r (.GPR c.src) e + off i) 4 (frameBase e) 96 :=
    mem_separate'.of_omega (by have := hy.omega_def; bv_omega)
  rw [had, l.window, l.lhs, l.src, l.index, l.outside _ _ hy', limbAt_load _ _ hi] at hm
  have mem : (w .PC (if i + 1 < 8 then c.loop else c.tail) t).mem = writeRow (frameBase e + off i) z s.mem := by
    simpa only [memory_rules] using hm
  have slot_sep (o : BitVec 64) (len : Nat) (h1 : o.toNat + len ≤ 96)
      (h2 : o.toNat + len ≤ 4 * i ∨ 4 * i + 36 ≤ o.toNat) (h3 : 0 < len := by omega) :
      mem_separate' (frameBase e + o) len (frameBase e + off i) 36 :=
    mem_separate'.of_omega (by have := hf.omega_def; bv_omega)
  refine ⟨⟨by rw [w_program, pg, l.prog], by rw [r_of_w_different (by decide), err],
    by rw [r_of_w_different (by decide), sp, l.sp], by rw [r_of_w_different (by simp), out, l.out],
    fun f h => by rw [r_of_w_different (by rintro rfl; exact h (by decide)), regs f h, l.regs f h],
    ?_, ?_⟩, r_of_w_same, by rw [r_of_w_different (by simp), src, l.src],
    by rw [r_of_w_different (by decide), base, l.base],
    by rw [r_of_w_different (by decide), idx, l.index, off_next],
    by rw [← l.lhs, ← lhs]; simp only [left, w32, state_simp_rules, minimal_theory],
    by rw [mem, ← off_next, ← BitVec.add_assoc]; exact (row_read ha z _).2, ?_⟩
  · rw [Saved, mem, row_frame (slot_sep 64#64 16 (by decide) (by bv_omega)),
      row_frame (slot_sep 80#64 16 (by decide) (by bv_omega))]
    exact l.saved
  · intro n a hs
    have hs' : mem_separate' a n (frameBase e + off i) 36 :=
      mem_separate'.of_omega (by have := hs.omega_def; bv_omega)
    rw [mem, row_frame hs', l.outside _ _ hs]
  · intro j hj
    rw [mem]
    by_cases heq : j = i
    · subst j
      exact (row_read ha z _).1
    · have hj' := off_nat (show j ≤ 8 by omega)
      rw [row_frame (slot_sep (off j) 4 (by omega) (by omega)), l.prefixWords _ (by omega)]

private theorem product (k : Kernel c) (hp : WritePre c.pg c.entry c.out 96 e)
    (hy : mem_separate' (r (.GPR c.src) e) 32 (frameBase e) 96) :
    let s := run 253 e
    Frame c e s ∧ r .PC s = c.tail ∧
      (load (frameBase e) s.mem, load (frameBase e + 32#64) s.mem) =
        wide (load (r (.GPR 0) e) e.mem) (load (r (.GPR c.src) e) e.mem) := by
  have h8 := run_loop (steps := 30) (count := 8)
    (fun s i => Loop c e s i (load (r (.GPR 0) e) e.mem) (load (r (.GPR c.src) e) e.mem))
    (start_loop k hp _) (fun hi h => loop_step k hp hy hi h) 8 (by decide)
  dsimp only
  rw [show 253 = 13 + 30 * 8 by rfl, run_plus]
  refine ⟨h8.toFrame, h8.pc, Prod.ext ?_ h8.window⟩
  have hdig (i : Nat) (hi : i < 8) := h8.prefixWords i hi
  have ha := hdig 0 (by decide)
  rw [show off 0 = 0#64 by rfl, BitVec.add_zero] at ha
  simp only [wide, load, Limbs.mk.injEq]
  exact ⟨ha, hdig 1 (by decide), hdig 2 (by decide), hdig 3 (by decide),
    hdig 4 (by decide), hdig 5 (by decide), hdig 6 (by decide), hdig 7 (by decide)⟩

private theorem high_ext (v : BitVec 64) : setWidth 64 (setWidth 32 (v >>> 32)) = v >>> 32 := by
  have := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_setWidth, toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem high_addr (a i : BitVec 64) : a + 32#64 + i = a + (32#64 + i) := BitVec.add_assoc _ _ _
private theorem mul_const (x : BitVec 64) : 977#64 * x = x * 977#64 := BitVec.mul_comm _ _
private theorem mul_first (x y : BitVec 64) : x * 977#64 + y = y + x * 977#64 := BitVec.add_comm _ _

private theorem shift_plus (z : Limbs × BitVec 64) (y : Limbs) :
    plus (shift z) y =
      let a := setWidth 64 y.a + setWidth 64 z.1.b
      let b := setWidth 64 z.1.c + (a >>> 32) + setWidth 64 y.b
      let c := setWidth 64 z.1.d + (b >>> 32) + setWidth 64 y.c
      let d := setWidth 64 z.1.e + (c >>> 32) + setWidth 64 y.d
      let e := setWidth 64 z.1.f + (d >>> 32) + setWidth 64 y.e
      let f := setWidth 64 z.1.g + (e >>> 32) + setWidth 64 y.f
      let g := setWidth 64 z.1.h + (f >>> 32) + setWidth 64 y.g
      let h := (g >>> 32) + setWidth 64 (setWidth 32 z.2) + setWidth 64 y.h
      (⟨setWidth 32 a, setWidth 32 b, setWidth 32 c, setWidth 32 d,
        setWidth 32 e, setWidth 32 f, setWidth 32 g, setWidth 32 h⟩, h >>> 32) := by
  simp only [plus, addRow, BitVec.reduceSetWidth, BitVec.one_mul, shift]
  rw [BitVec.add_comm (setWidth 64 z.1.b), BitVec.add_comm (setWidth 64 (setWidth 32 z.2))]

private theorem reduce_top (c x : Limbs) (top : BitVec 64) :
    reduce c x top = select (top ||| (plus x c).2) x (plus x c).1 := by rw [reduce, BitVec.or_comm]

def Tail (c : Code) : Prop :=
  ∀ s0 sf, Entry c.pg c.tail s0 → mem_separate' (r (.GPR 31) s0) 96 (r (.GPR c.out) s0) 32 →
    sf = run 151 s0 →
    let a := r (.GPR 31) s0; let p := r (.GPR c.out) s0
    r .ERR sf = .None ∧ r .PC sf = r (.GPR 30) s0 ∧ sf.program = s0.program ∧
    r (.GPR 31) sf = a + 96#64 ∧
    r (.GPR 22) sf = extractLsb' 0 64 (Memory.read_bytes 16 (a + 64#64) s0.mem) ∧
    r (.GPR 21) sf = extractLsb' 64 64 (Memory.read_bytes 16 (a + 64#64) s0.mem) ∧
    r (.GPR 20) sf = extractLsb' 0 64 (Memory.read_bytes 16 (a + 80#64) s0.mem) ∧
    r (.GPR 19) sf = extractLsb' 64 64 (Memory.read_bytes 16 (a + 80#64) s0.mem) ∧
    (∀ f, f ∉ scratch → r f sf = r f s0) ∧
    (∀ n b, mem_separate' b n p 32 → Memory.read_bytes n b sf.mem = Memory.read_bytes n b s0.mem) ∧
    load p sf.mem = finish (load a s0.mem) (load (a + 32#64) s0.mem)

set_option maxHeartbeats 3000000 in
theorem tails : Tail mul ∧ Tail sqr := by
  constructor <;> intro s0 sf hp ho h_run
  all_goals
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
    simp only [mul, sqr, read_pc, read_err, BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_program h_s0_err ho ⊢
    sym_n 151
    case h_s150_sp_aligned => exact sp_aligned_add h_s149_sp_aligned _ (by decide)
    simp only [memory_rules] at *
    mem_simp [rdn_wr_sep ho, rdn_wr_sep_b ho, true_and]
    refine ⟨by sym_regs [scratch, volatile],
      fun n b hd => by mem_simp [rdn_wr_sep_a hd, rdn_wr_sep_ab hd, Nat.le_refl], ?_⟩
    mem_simp [load_stores ho.hb, ldp_lo ho.ha, ldp_hi ho.ha, ldp_lo_a ho.ha, ldp_hi_a ho.ha,
      BitVec.reduceAdd, BitVec.not_not, high_word, lsr32]
    simp only [finish, fold, shift_plus, reduce_top]
    set_option backward.isDefEq.respectTransparency false in
    simp (config := {maxSteps := 1000000}) only [arm_shift, low_rotate, high_ext,
      high_addr, BitVec.reduceAdd, BitVec.append_zero_width, high_or, swap_mask,
      carry_first, load, mac, splitTop, lastRow, join_parts, select, blend, plus, addRow, BitVec.one_mul, CP,
      BitVec.add_zero, BitVec.mul_zero, BitVec.reduceSetWidth, BitVec.ofNat_eq_ofNat]
    simp only [mul_const, mul_first]; rfl

/-! ## Function contracts -/

theorem kernel_result (k : Kernel c) (t : Tail c) (hp : WritePre c.pg c.entry c.out 96 e)
    (hy : mem_separate' (r (.GPR c.src) e) 32 (frameBase e) 96) (hrun : s = run 404 e) :
    let z := wide (load (r (.GPR 0) e) e.mem) (load (r (.GPR c.src) e) e.mem)
    Stores e s c.out 96 (finish z.1 z.2) := by
  obtain ⟨hf, pc, hz⟩ := product k hp hy
  rw [show 404 = 253 + 151 by rfl, run_plus] at hrun; generalize run 253 e = m at hf pc hz hrun
  obtain ⟨err, ret, pg, sp, h22, h21, h20, h19, regs, mem, hl⟩ :=
    t m s ⟨pc, hf.prog, hf.align hp, hf.err⟩ (by rw [hf.sp, hf.out]; exact hp.dest) hrun
  obtain ⟨ha, hb⟩ := hf.saved
  rw [hf.sp, ha, extractLsb'_append_lo64] at h22; rw [hf.sp, ha, extractLsb'_append_hi64] at h21
  rw [hf.sp, hb, extractLsb'_append_lo64] at h20; rw [hf.sp, hb, extractLsb'_append_hi64] at h19
  rw [hf.sp, frameBase, stack, show BitVec.ofNat 64 96 = 96#64 by rfl, BitVec.sub_add_cancel] at sp
  rw [hf.out, hf.sp] at hl; rw [hf.out] at mem
  have saved (f : StateField) (h : f ∉ scratch) : r f s = r f e := (regs f h).trans (hf.regs f h)
  exact stores_intro ⟨err, ret.trans (hf.regs _ (by decide)), pg.trans (hf.prog.trans hp.program.symm),
    sp, h19, h20, h21, h22, saved _ (by decide), saved _ (by decide), saved _ (by decide),
    saved _ (by decide), saved _ (by decide), saved _ (by decide), saved _ (by decide), saved _ (by decide),
    fun f h => saved f (not_mem_of_subset (by decide) h),
    fun n a hd hs => (mem n a hd).trans (hf.outside n a hs), hz ▸ hl⟩

theorem result_val (x y : Limbs) : val (finish (wide x y).1 (wide x y).2) = feMul (val x) (val y) := by
  rw [finish_val, wide_val]; rfl

theorem r4s_fe_multiply_correct (s sf : ArmState)
    (hp : WritePre text_program entry_r4s_fe_multiply 2 96 s)
    (he : Exclusive s 2 96) (hrun : sf = run 404 s) :
    WordResult s sf 2 96 (feMul (arg s 0) (arg s 1))
      (SecpJet.eval .feMultiply (SecpJet.write (arg s 0), SecpJet.write (arg s 1))) ∧
    Preserved s sf 2 := by
  have hs := kernel_result ⟨prologues.1, bodies.1, branches.1⟩ tails.1 hp (he.y rfl).2 hrun
  suffices h : WordResult s sf 2 96 (feMul (arg s 0) (arg s 1))
      (SecpJet.eval .feMultiply (SecpJet.write (arg s 0), SecpJet.write (arg s 1))) from ⟨h, h.preserved hp he⟩
  exact word_result hs (result_val _ _) (by simp only [SecpJet.eval, read_arg])

theorem r4s_fe_square_correct (s sf : ArmState)
    (hp : WritePre text_program entry_r4s_fe_square 1 96 s)
    (he : Exclusive s 1 96) (hrun : sf = run 404 s) :
    WordResult s sf 1 96 (feSqr (arg s 0))
      (SecpJet.eval .feSquare (SecpJet.write (arg s 0))) ∧ Preserved s sf 1 := by
  have hs := kernel_result ⟨prologues.2, bodies.2, branches.2⟩ tails.2 hp hp.x hrun
  suffices h : WordResult s sf 1 96 (feSqr (arg s 0))
      (SecpJet.eval .feSquare (SecpJet.write (arg s 0))) from ⟨h, h.preserved hp he⟩
  exact word_result hs (result_val _ _) (by simp only [SecpJet.eval, read_arg])

theorem r4s_fe_multiply_pre_satisfiable (x y : Limbs) (base : Memory := rodataMem) :
    ∃ s, WritePre text_program entry_r4s_fe_multiply 2 96 s ∧ Exclusive s 2 96 ∧
      load (r (.GPR 0) s) s.mem = x ∧ load (r (.GPR 1) s) s.mem = y ∧
      read_mem_bytes text_size text_base s = Memory.read_bytes text_size text_base base ∧
      read_mem_bytes rodata_size rodata_base s = Memory.read_bytes rodata_size rodata_base base := by
  obtain ⟨s, _, _, h⟩ := exclusive_pre_satisfiable _ _ 96 (by decide) base x y; exact ⟨s, h⟩

theorem r4s_fe_square_pre_satisfiable (x : Limbs) (base : Memory := rodataMem) :
    ∃ s, WritePre text_program entry_r4s_fe_square 1 96 s ∧ Exclusive s 1 96 ∧
      load (r (.GPR 0) s) s.mem = x ∧
      read_mem_bytes text_size text_base s = Memory.read_bytes text_size text_base base ∧
      read_mem_bytes rodata_size rodata_base s = Memory.read_bytes rodata_size rodata_base base := by
  obtain ⟨s, hp, he, _, _, hx, _, hi⟩ := exclusive_pre_satisfiable _ _ 96 (by decide) base x x
  exact ⟨s, hp, he, hx, hi⟩

end SimplicityBin.Secp256k1Mul
