import SimplicityBin.Secp256k1Mul

/-! # The three multiply-accumulate loops in scalar multiplication

The product runs eight rows. Each of the two folds runs five, reading the
low five limbs of 2^256 - n. All three advance a nine-word window by one
word on each iteration. The low word leaves the window permanently. -/

namespace SimplicityBin.Secp256k1ScalarMul

open BitVec Simplicity SimplicityBin.Program.Sha256 SimplicityBin.Secp256k1Arith
open SimplicityBin.SHA256
open SimplicityBin.Secp256k1Mul (mac writeRow scratch)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev A := BitVec 64
abbrev g (i : BitVec 5) (s : ArmState) := r (.GPR i) s

def digits : Nat → A → Memory → Nat
  | 0, _, _ => 0
  | n+1, p, m => (Memory.read_bytes 4 p m).toNat + 2^32 * digits n (p + 4#64) m

theorem digits_eight (p : A) (m : Memory) : digits 8 p m = val (load p m) := by
  simp only [digits, val, load, BitVec.add_assoc, BitVec.reduceAdd]; omega

theorem digits_split (n : Nat) (p : A) (m : Memory) :
    digits (n + 8) p m = val (load p m) + 2^256 * digits n (p + 32#64) m := by
  simp only [digits, val, load, BitVec.add_assoc, BitVec.reduceAdd]; omega

def Unchanged (p : A) (n : Nat) (s t : ArmState) :=
  ∀ k a, mem_separate' a k p n → Memory.read_bytes k a t.mem = Memory.read_bytes k a s.mem

def Stable (s t : ArmState) :=
  g 31 t = g 31 s ∧ g 8 t = g 8 s ∧ ∀ f, f ∉ scratch → r f t = r f s

structure Pass where
  start : A
  branch : A
  stop : A
  count : Nat
  cmp : A
  base : BitVec 5
  src : BitVec 5
  idx : BitVec 5
  left : ArmState → Limbs

def product : Pass :=
  ⟨0x12a34, 0x12aa8, 0x12aac, 8, 0xffffffffffffffdf, 0, 1, 9, fun s =>
    ⟨w32 17 s, w32 16 s, w32 10 s, w32 11 s, w32 12 s, w32 13 s, w32 14 s, w32 15 s⟩⟩

def foldPass (pc branch stop : A) : Pass :=
  ⟨pc, branch, stop, 5, 0xffffffffffffffeb, 2, 9, 10, fun s =>
    ⟨w32 11 s, w32 12 s, w32 13 s, w32 14 s, w32 16 s, w32 17 s, w32 0 s, w32 1 s⟩⟩

def first := foldPass 0x12afc 0x12b70 0x12b74
def second := foldPass 0x12bbc 0x12c30 0x12c34

def dest (c : Pass) (s : ArmState) := g c.base s + g c.idx s
def source (c : Pass) (s : ArmState) := g c.src s + g c.idx s

-- In the fold loops x15 caches the top word of the next window.
def Cached (c : Pass) (p : A) (s : ArmState) :=
  c.idx = 10#5 → g 15 s = setWidth 64 (load p s.mem).h

def Body (c : Pass) : Prop :=
  ∀ s0 sf, Entry text_program c.start s0 → mem_legal' (dest c s0) 36 → Cached c (dest c s0) s0 → sf = run 29 s0 →
    r .PC sf = c.branch ∧ r .ERR sf = .None ∧ sf.program = s0.program ∧
    g 31 sf = g 31 s0 ∧ g 8 sf = g 8 s0 ∧ g c.base sf = g c.base s0 ∧
    g c.src sf = g c.src s0 ∧ c.left sf = c.left s0 ∧ g c.idx sf = g c.idx s0 + 4#64 ∧
    r (.FLAG .Z) sf = (AddWithCarry (g c.idx s0 + 4#64) c.cmp 1#1).snd.z ∧
    (∀ f, f ∉ scratch → r f sf = r f s0) ∧
    (c.idx = 10#5 → g 15 sf = (mac (load (dest c s0) s0.mem) (c.left s0)
      (Memory.read_bytes 4 (source c s0) s0.mem)).2) ∧
    sf.mem = writeRow (dest c s0) (mac (load (dest c s0) s0.mem) (c.left s0)
      (Memory.read_bytes 4 (source c s0) s0.mem)) s0.mem

set_option maxHeartbeats 2200000 in
private theorem bodies : Body product ∧ Body first ∧ Body second := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro s0 sf hp ha hc h_run
    obtain ⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩ := hp
    simp (config := {decide := true}) only [Cached, true_implies, false_implies, product, first, second, foldPass, dest, source, g, w32, read_pc, read_err,
      BitVec.ofNat_eq_ofNat] at h_s0_pc h_s0_err ha hc ⊢
    sym_n 29 at s0
    simp only [memory_rules] at *
    refine ⟨by sym_regs [scratch, volatile], ?_⟩
    first | (simp only [load] at hc; rw [hc]) | skip
    set_option backward.isDefEq.respectTransparency false in
    mem_simp [writeRow, mac, addRow, load, ldp_lo ha, ldp_lo_a ha, ldp_hi ha, ldp_hi_a ha,
      arm_shift, BitVec.reduceAdd, BitVec.append_zero_width, high_word, lsr32, true_and]
    first | rfl | exact ⟨rfl, rfl⟩

structure Kernel (c : Pass) : Prop where
  body : Body c
  limit : c.cmp.toNat + 4 * c.count + 1 = 2^64
  branch : ∀ s : ArmState, s.program = text_program → r .PC s = c.branch → r .ERR s = .None →
    run 1 s = if decide (r (.FLAG .Z) s = 1#1) = false then w .PC c.start s else w .PC c.stop s
  pc : ∀ pc s, c.left (w .PC pc s) = c.left s

theorem kernels : Kernel product ∧ Kernel first ∧ Kernel second := by
  refine ⟨⟨bodies.1, by decide, fun _ hp hc he => text_program.stepi_eq_0x12aa8 hp hc he, ?_⟩,
    ⟨bodies.2.1, by decide, fun _ hp hc he => text_program.stepi_eq_0x12b70 hp hc he, ?_⟩,
    ⟨bodies.2.2, by decide, fun _ hp hc he => text_program.stepi_eq_0x12c30 hp hc he, ?_⟩⟩
  all_goals intros; simp only [product, first, second, foldPass, w32, state_simp_rules, minimal_theory]

private theorem row (s x : Limbs) (d : BitVec 32) :
    (mac s x d).1.a.toNat + 2^32 * val (Secp256k1Mul.shift (mac s x d)) = val s + d.toNat * val x := by
  obtain ⟨ht, hv⟩ := addRow_val s x d; unfold mac; rw [← hv]
  simp only [Secp256k1Mul.shift, val, toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ht d.isLt)]; omega

private theorem row_read {a : A} (ha : mem_legal' a 36) (z : Limbs × A) (m : Memory) :
    Memory.read_bytes 4 a (writeRow a z m) = z.1.a ∧ load (a + 4#64) (writeRow a z m) = Secp256k1Mul.shift z := by
  mem_simp [writeRow, load, Secp256k1Mul.shift, BitVec.add_assoc, BitVec.reduceAdd,
    rdn_wr_disj ha, rdn_wr_disj_a ha, rd4_wr8_lo ha, rd4_wr8_hi ha, rd4_wr8_lo_a ha,
    rd4_wr8_hi_a ha, read_bytes_write_bytes_self, true_and]

theorem digits_frame {p q : A} {s t : ArmState} {k n : Nat}
    (h : Unchanged p k s t) (hs : mem_separate' q (4*n) p k) : digits n q t.mem = digits n q s.mem := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have := hs.omega_def
    rw [digits, digits, h 4 q (by apply mem_separate'.of_omega; omega)]
    by_cases hn : n = 0
    · subst n; rfl
    rw [ih (by apply mem_separate'.of_omega; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]

variable {c : Pass} {p q : A} {s t : ArmState} {n : Nat}

structure Ready (c : Pass) (n : Nat) (p q : A) (s : ArmState) : Prop where
  entry : Entry text_program (if n = 0 then c.stop else c.start) s
  index : g c.idx s = BitVec.ofNat 64 (4 * (c.count - n))
  dst : dest c s = p
  src : source c s = q
  cache : Cached c p s

private theorem step (k : Kernel c) (hn : n + 1 ≤ c.count) (h : Ready c (n+1) p q s)
    (ha : mem_legal' p 36) (hr : t = run 30 s) :
    Ready c n (p + 4#64) (q + 4#64) t ∧ Stable s t ∧
    c.left t = c.left s ∧ g c.src t = g c.src s ∧ Unchanged p 36 s t ∧
    (Memory.read_bytes 4 p t.mem).toNat + 2^32 * val (load (p + 4#64) t.mem) =
      val (load p s.mem) + (Memory.read_bytes 4 q s.mem).toNat * val (c.left s) := by
  have he : Entry text_program c.start s := h.entry
  have hb := k.body s (run 29 s) he (h.dst.symm ▸ ha) (h.dst.symm ▸ h.cache) rfl
  rw [show 30 = 29 + 1 by rfl, run_plus] at hr
  generalize run 29 s = u at hb hr
  obtain ⟨pc, err, pg, sp, out, base, src, lhs, idx, flag, regs, cache, hm⟩ := hb
  have next : g c.idx s + 4#64 = BitVec.ofNat 64 (4 * (c.count - n)) := by
    rw [h.index, show c.count - n = c.count - (n + 1) + 1 by omega, Nat.mul_succ, BitVec.ofNat_add]
  rw [next, cmp_z _ _ _ k.limit (by omega)] at flag
  rw [k.branch _ (pg.trans he.program) pc err, flag] at hr
  have ht : t = w .PC (if n = 0 then c.stop else c.start) u := by
    by_cases hz : n = 0
    · simpa [hz] using hr
    · simpa [hz, show 4 * (c.count - n) ≠ 4 * c.count by omega] using hr
  have hs : g 31 t = g 31 s := by rw [ht, g, r_of_w_different (by decide)]; exact sp
  have mem : t.mem = u.mem := by rw [ht]; simp only [memory_rules]
  rw [h.dst, h.src] at cache hm
  refine ⟨⟨⟨by rw [ht, read_pc, r_of_w_same], by rw [ht, w_program, pg, he.program],
    sp_aligned_of_sp hs he.sp_aligned, by rw [ht, read_err, r_of_w_different (by decide), err]⟩,
    by rw [ht, g, r_of_w_different (by simp)]; exact idx.trans next,
    by rw [ht, dest, ← h.dst, dest]; simp only [g, state_simp_rules, minimal_theory, base, idx, BitVec.add_assoc],
    by rw [ht, source, ← h.src, source]; simp only [g, state_simp_rules, minimal_theory, src, idx, BitVec.add_assoc], ?_⟩,
    ⟨hs, by rw [ht, g, r_of_w_different (by decide)]; exact out,
      fun f hf => by rw [ht, r_of_w_different (by rintro rfl; exact hf (by decide)), regs f hf]⟩,
    by rw [ht, k.pc, lhs], by rw [ht, g, r_of_w_different (by simp)]; exact src, ?_, ?_⟩
  · intro hidx
    have heq : g 15 t = g 15 u := by rw [ht, g, r_of_w_different (by decide)]
    rw [heq, cache hidx, mem, hm, (row_read ha _ _).2]
    simp only [Secp256k1Mul.shift]
    have bound (a b : Limbs) (d : BitVec 32) : (mac a b d).2 = setWidth 64 (setWidth 32 (mac a b d).2) := by
      have := (addRow_val a b d).1; have := d.isLt
      apply BitVec.eq_of_toNat_eq; simp only [mac, toNat_setWidth]; omega
    exact bound _ _ _
  · intro l a hd; rw [mem, hm]; mem_simp [writeRow, rdn_wr_sep_a hd, rdn_wr_sep_ab hd, Nat.le_refl]
  · rw [mem, hm, (row_read ha _ _).1, (row_read ha _ _).2, row]

/-- The remaining rows add the unread multiplier times the loop invariant
multiplicand to the current eight-word window. -/
theorem rows (k : Kernel c) (hn : n ≤ c.count) (h : Ready c n p q s)
    (hs : mem_separate' q (4*n) p (32 + 4*n)) (hr : t = run (30*n) s) :
    Entry text_program c.stop t ∧ Stable s t ∧ g c.src t = g c.src s ∧
    Unchanged p (32 + 4*n) s t ∧
    digits (n + 8) p t.mem = val (load p s.mem) + digits n q s.mem * val (c.left s) := by
  induction n generalizing s p q with
  | zero =>
    replace hr : t = s := hr
    subst t
    exact ⟨h.entry, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl, fun _ _ _ => rfl, by rw [show 0 + 8 = 8 by rfl, digits_eight, digits, Nat.zero_mul, Nat.add_zero]⟩
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, run_plus] at hr
    have hl := hs.omega_def
    have ht := step k hn h (by apply mem_legal'.of_omega; omega) (t := run 30 s) rfl
    generalize run 30 s = u at ht hr
    obtain ⟨hu, su, left, src, fu, val_u⟩ := ht
    have sep : mem_separate' (q + 4#64) (4*n) (p + 4#64) (32 + 4*n) := by
      apply mem_separate'.of_omega; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨he, st, rt, ft, val_t⟩ := ih (by omega) hu sep hr
    refine ⟨he, ⟨st.1.trans su.1, st.2.1.trans su.2.1, fun f hf => (st.2.2 f hf).trans (su.2.2 f hf)⟩,
      rt.trans src, fun l a hd => ?_, ?_⟩
    · have := hd.omega_def
      exact (ft l a (by apply mem_separate'.of_omega; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans
        (fu l a (by apply mem_separate'.of_omega; omega))
    · have hd : mem_separate' p 4 (p + 4#64) (32 + 4*n) := by
        apply mem_separate'.of_omega; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have same := digits_frame (n := n+1) (q := q) fu (by apply mem_separate'.of_omega; omega)
      rw [digits, digits] at same
      rw [fu 4 q (by apply mem_separate'.of_omega; omega)] at same
      rw [show n+1+8 = n+8+1 by omega, digits, ft _ _ hd, val_t, left, digits,
        Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have heq : digits n (q + 4#64) u.mem = digits n (q + 4#64) s.mem := by omega
      rw [heq]; omega

end SimplicityBin.Secp256k1ScalarMul
