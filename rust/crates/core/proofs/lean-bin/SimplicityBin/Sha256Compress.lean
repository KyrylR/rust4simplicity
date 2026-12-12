import SimplicityBin.Sha256CompressLemmas
import SimplicityBin.Sha256Prims

/-! # `r4s_sha256_compress`

`r4s_sha256_compress(state: &mut [u32; 8], block: &[u8; 64])` (115 linked instructions,
3586 executed) runs prologue (14), loop 1 (16 × 13), middle (16), loop 2 (64 × 52),
and epilogue (20). Each segment is symbolically simulated once; loops are closed by
induction and bridged to `Spec`'s `SHA256.compress` via `compress_eq_ringLoop`. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-! ## Specification-side views of memory -/

def be32_at (a : BitVec 64) (s : ArmState) : BitVec 32 :=
  read_mem_bytes 1 a s ++ read_mem_bytes 1 (a + 1#64) s ++ read_mem_bytes 1 (a + 2#64) s ++
    read_mem_bytes 1 (a + 3#64) s

def block_at (a : BitVec 64) (s : ArmState) : List (BitVec 32) :=
  List.ofFn fun j : Fin 16 => be32_at (a + BitVec.ofNat 64 (4 * j.val)) s

def le_bytes (H : Hash256) : BitVec 256 :=
  H.w7 ++ H.w6 ++ H.w5 ++ H.w4 ++ H.w3 ++ H.w2 ++ H.w1 ++ H.w0

structure CompressPre (s : ArmState) : Prop extends Entry text_program entry_r4s_sha256_compress s where
  rodata_loaded : RodataLoaded s
  separate : Memory.Region.pairwiseSeparate
    [(r (.GPR 0) s, 32), (r (.GPR 1) s, 64), (r (.GPR 31) s - 160#64, 160),
     (text_base, text_size), (rodata_base, rodata_size)]

def hash_at (a : BitVec 64) (s : ArmState) : Hash256 :=
  ⟨be32_at a s, be32_at (a + 4#64) s, be32_at (a + 8#64) s, be32_at (a + 12#64) s,
   be32_at (a + 16#64) s, be32_at (a + 20#64) s, be32_at (a + 24#64) s, be32_at (a + 28#64) s⟩

theorem hash_at_congr {s' s : ArmState} {A : BitVec 64}
    (h : ∀ k < 32, read_mem_bytes 1 (A + BitVec.ofNat 64 k) s' =
      read_mem_bytes 1 (A + BitVec.ofNat 64 k) s) : hash_at A s' = hash_at A s := by
  have h0 := h 0 (by decide); simp only [BitVec.add_zero] at h0
  simp only [hash_at, be32_at, BitVec.add_assoc, BitVec.reduceAdd, h0]; simp (disch := decide) only [h]

def blockWords (L R : Hash256) : List (BitVec 32) :=
  [L.w0, L.w1, L.w2, L.w3, L.w4, L.w5, L.w6, L.w7, R.w0, R.w1, R.w2, R.w3, R.w4, R.w5, R.w6, R.w7]

theorem compress2x32_eq (iv L R : Hash256) :
    SHA256.compress2x32 iv L R = SHA256.compress iv (blockWords L R) := rfl

abbrev hash_clobbers : List StateField :=
  [.GPR 0#5, .GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 8#5,
   .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .GPR 14#5, .GPR 15#5, .GPR 16#5,
   .GPR 17#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

theorem rodata_k (s : ArmState) (h : RodataLoaded s) (t : Nat) (ht : t < 64) :
    read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 (4 * t)) s = SHA256.k t :=
  (rodata_word_at s h (4 * t) (by simp only [rodata_size]; omega)).trans (rodata_words ⟨t, ht⟩)

/-! ## The stack frame -/

abbrev compress_clobbers : List StateField :=
  [.GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 8#5, .GPR 9#5,
   .GPR 10#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .GPR 14#5, .GPR 15#5, .GPR 16#5, .GPR 17#5,
   .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

abbrev callee_saved : List StateField :=
  [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 24#5, .GPR 25#5, .GPR 26#5,
   .GPR 27#5, .GPR 28#5, .GPR 29#5, .GPR 30#5, .GPR 31#5]

abbrev frame (e : ArmState) : BitVec 64 := r (.GPR 31#5) e - 160#64

structure Frame (e s : ArmState) : Prop where
  program : s.program = text_program
  err : r .ERR s = .None
  sp_aligned : CheckSPAlignment s
  sp : r (.GPR 31#5) s = frame e
  regs : ∀ f, f ∉ compress_clobbers ++ callee_saved → r f s = r f e
  saved : read_mem_bytes 16 (frame e + 64#64) s = r (.GPR 30#5) e ++ r (.GPR 29#5) e ∧
    read_mem_bytes 16 (frame e + 80#64) s = r (.GPR 27#5) e ++ r (.GPR 28#5) e ∧
    read_mem_bytes 16 (frame e + 96#64) s = r (.GPR 25#5) e ++ r (.GPR 26#5) e ∧
    read_mem_bytes 16 (frame e + 112#64) s = r (.GPR 23#5) e ++ r (.GPR 24#5) e ∧
    read_mem_bytes 16 (frame e + 128#64) s = r (.GPR 21#5) e ++ r (.GPR 22#5) e ∧
    read_mem_bytes 16 (frame e + 144#64) s = r (.GPR 19#5) e ++ r (.GPR 20#5) e
  mem : ∀ n addr, mem_separate' addr n (frame e) 160 →
    read_mem_bytes n addr s = read_mem_bytes n addr e

private theorem Frame.of_store {e s s' : ArmState} (h : Frame e s) (hF : mem_legal' (frame e) 160)
    (hprog : s'.program = text_program) (herr : r .ERR s' = .None)
    (halign : CheckSPAlignment s') (hsp : r (.GPR 31#5) s' = r (.GPR 31#5) s)
    (hregs : ∀ f, f ∉ compress_clobbers ++ callee_saved → r f s' = r f s)
    (j : Nat) (hj : j < 16) (v : BitVec 32)
    (hmem : s'.mem = Memory.write_bytes 4 (frame e + BitVec.ofNat 64 (4 * j)) v s.mem) :
    Frame e s' := by
  obtain ⟨-, -, -, hsp0, hregs0, hsaved, hmem0⟩ := h
  refine ⟨hprog, herr, halign, hsp.trans hsp0, fun f hf => (hregs f hf).trans (hregs0 f hf),
    ?_, fun n addr hsep => ?_⟩
  · simp only [memory_rules, hmem] at hsaved ⊢
    simp (disch := decide) only [ring_slot_saved s.mem _ hF j hj v]; exact hsaved
  · have h0 := hmem0 n addr hsep; simp only [memory_rules, hmem] at h0 ⊢
    rw [ring_slot_outside s.mem _ j hj v n addr hsep]; exact h0

private theorem Frame.of_regs {e s s' : ArmState} (h : Frame e s)
    (hprog : s'.program = text_program) (herr : r .ERR s' = .None)
    (halign : CheckSPAlignment s') (hsp : r (.GPR 31#5) s' = r (.GPR 31#5) s)
    (hregs : ∀ f, f ∉ compress_clobbers ++ callee_saved → r f s' = r f s)
    (hmem : s'.mem = s.mem) : Frame e s' := by
  obtain ⟨-, -, -, hsp0, hregs0, hsaved, hmem0⟩ := h
  refine ⟨hprog, herr, halign, hsp.trans hsp0, fun f hf => (hregs f hf).trans (hregs0 f hf),
    by simpa only [memory_rules, hmem] using hsaved,
    fun n addr hsep => by simpa only [memory_rules, hmem] using hmem0 n addr hsep⟩

private theorem Frame.w_pc {e s : ArmState} (h : Frame e s) (v : BitVec 64) : Frame e (w .PC v s) := by
  refine h.of_regs (by rw [w_program]; exact h.program) (by rw [r_of_w_different (by decide)]; exact h.err)
    (by rw [CheckSPAlignment_w_different_eq (by decide)]; exact h.sp_aligned)
    (by rw [r_of_w_different (by decide)]) (fun f hf => ?_) (by simp [state_simp_rules])
  rw [r_of_w_different]; rintro rfl; exact hf (by decide)

/-! ## Prologue and Loop 1 -/

private structure Loop1At (e s : ArmState) (i : Nat) : Prop where
  fr : Frame e s
  pc : r .PC s = if i < 16 then 0x10068#64 else 0x1009c#64
  x1 : r (.GPR 1#5) s = r (.GPR 1#5) e
  x8 : r (.GPR 8#5) s = BitVec.ofNat 64 i
  x9 : r (.GPR 9#5) s = r (.GPR 1#5) e + BitVec.ofNat 64 (4 * i) + 3#64
  x10 : r (.GPR 10#5) s = frame e
  ring : ∀ j < i, read_mem_bytes 4 (frame e + BitVec.ofNat 64 (4 * j)) s =
    be32_at (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * j)) e

set_option maxHeartbeats 0 in
private theorem prologue (s0 sf : ArmState) (h : CompressPre s0) (h_run : sf = run 14 s0) :
    Loop1At s0 sf 0 := by
  have hF : mem_legal' (frame s0) 160 := (h.separate.get 0 2).hb
  suffices h' : sf.program = text_program ∧ r .ERR sf = .None ∧ CheckSPAlignment sf ∧
      r (.GPR 31#5) sf = frame s0 ∧
      (∀ f, f ∉ compress_clobbers ++ callee_saved → r f sf = r f s0) ∧
      r .PC sf = 0x10068#64 ∧ r (.GPR 1#5) sf = r (.GPR 1#5) s0 ∧ r (.GPR 8#5) sf = 0#64 ∧
      r (.GPR 9#5) sf = r (.GPR 1#5) s0 + 3#64 ∧ r (.GPR 10#5) sf = frame s0 ∧
      sf.mem = prologue_mem s0.mem (frame s0)
        (r (.GPR 30#5) s0 ++ r (.GPR 29#5) s0) (r (.GPR 27#5) s0 ++ r (.GPR 28#5) s0)
        (r (.GPR 25#5) s0 ++ r (.GPR 26#5) s0) (r (.GPR 23#5) s0 ++ r (.GPR 24#5) s0)
        (r (.GPR 21#5) s0 ++ r (.GPR 22#5) s0) (r (.GPR 19#5) s0 ++ r (.GPR 20#5) s0) by
    obtain ⟨hprog, herr, hal, hsp, hregs, hpc, hx1, hx8, hx9, hx10, hmem⟩ := h'
    exact ⟨⟨hprog, herr, hal, hsp, hregs,
      by simp only [memory_rules, hmem]; exact prologue_saved _ _ hF ..,
      fun n a hs => by simp only [memory_rules, hmem]; exact prologue_outside _ _ _ _ _ _ _ _ n a hs⟩,
      hpc, hx1, hx8, by simpa using hx9, hx10, fun j hj => by omega⟩
  obtain ⟨⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩, -, -⟩ := h
  simp only [state_simp_rules, entry_r4s_sha256_compress] at h_s0_pc h_s0_err
  sym_n 14
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 160#64 (by decide)
  simp only [memory_rules] at *
  sym_regs [compress_clobbers, callee_saved]

local macro "lsl2_at " x:term " at " h:ident : tactic =>
  `(tactic| rw (config := { transparency := .default }) [lsl2_eq $x] at $h:ident)

private abbrev loop1_clobbers : List StateField :=
  [.GPR 8#5, .GPR 9#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

set_option maxHeartbeats 0 in
private theorem loop1_body (s0 sf : ArmState) (i : Nat) (A F : BitVec 64) (hi : i < 16)
    (h_s0_pc : r .PC s0 = 0x10068#64) (h_s0_program : s0.program = text_program)
    (h_s0_err : r .ERR s0 = .None) (h_s0_sp_aligned : CheckSPAlignment s0)
    (hx8 : r (.GPR 8#5) s0 = BitVec.ofNat 64 i) (hx9 : r (.GPR 9#5) s0 = A + 3#64)
    (hx10 : r (.GPR 10#5) s0 = F) (h_run : sf = run 12 s0) :
    r .PC sf = 0x10098#64 ∧ r .ERR sf = .None ∧ sf.program = text_program ∧ CheckSPAlignment sf ∧
    r (.GPR 8#5) sf = BitVec.ofNat 64 (i + 1) ∧ r (.GPR 9#5) sf = A + 3#64 + 4#64 ∧
    r (.FLAG .Z) sf = (if i + 1 = 16 then 1#1 else 0#1) ∧
    sf.mem = Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * i)) (be32_at A s0) s0.mem ∧
    (∀ f, f ∉ loop1_clobbers → r f sf = r f s0) := by
  sym_n 12
  simp only [memory_rules] at *
  refine ⟨ofNat_succ i, ?z, ?mem, ?regs⟩
  case regs => sym_regs [loop1_clobbers]
  case z =>
    rw [ofNat_succ, cmp_z (i + 1) 16 0xffffffffffffffef#64 (by decide) (by omega)]
    simp only [show (i + 1 = 16) ↔ (i = 15) by omega]
  case mem =>
    sym_aggregate
    congr 1
    · rw (config := { transparency := .default }) [lsl2_eq]; rw [ofNat_lsl2]
    · simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, rev_gather, be32_at,
        memory_rules]

private theorem loop1_branch (s : ArmState) (hprog : s.program = text_program)
    (hpc : r .PC s = 0x10098#64) (herr : r .ERR s = .None) (c : Nat) (hc : c ≤ 16)
    (hz : r (.FLAG .Z) s = if c = 16 then 1#1 else 0#1) :
    run 1 s = w .PC (if c < 16 then 0x10068#64 else 0x1009c#64) s := by
  show stepi s = _; rw [text_program.stepi_eq_0x10098 hprog hpc herr]
  by_cases h16 : c = 16
  · subst h16; simp [hz]
  · simp [hz, h16, show c < 16 by omega]

private theorem Frame.be32 {e s : ArmState} (h : Frame e s)
    (hblk : mem_separate' (r (.GPR 1#5) e) 64 (frame e) 160) (i : Nat) (hi : i < 16) :
    be32_at (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * i)) s =
      be32_at (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * i)) e := by
  unfold be32_at
  rw [h.mem 1 _ (block_byte_sep0 hblk i hi), h.mem 1 _ (block_byte_sep hblk i 1 hi (by decide)),
    h.mem 1 _ (block_byte_sep hblk i 2 hi (by decide)),
    h.mem 1 _ (block_byte_sep hblk i 3 hi (by decide))]

private theorem loop1_iter {e s : ArmState} (he : CompressPre e) {i : Nat} (hi : i < 16)
    (h : Loop1At e s i) : Loop1At e (run 13 s) (i + 1) := by
  obtain ⟨hfr, hpc, hx1, hx8, hx9, hx10, hring⟩ := h
  simp only [hi, ↓reduceIte] at hpc
  obtain ⟨bpc, berr, bprog, bspa, bx8, bx9, bz, bmem, bregs⟩ :=
    loop1_body s (run 12 s) i (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * i)) (frame e) hi
      hpc hfr.program hfr.err hfr.sp_aligned hx8 hx9 hx10 rfl
  rw [show 13 = 12 + 1 from rfl, run_plus, loop1_branch _ bprog bpc berr (i + 1) (by omega) bz]
  generalize run 12 s = s' at bprog berr bspa bx8 bx9 bmem bregs ⊢
  have hF : mem_legal' (frame e) 160 := (he.separate.get 0 2).hb
  have hfr' := Frame.of_store hfr hF bprog berr bspa (bregs _ (by decide))
    (fun f hf => bregs f (not_mem_of_subset (by decide) hf)) i hi _ bmem
  refine ⟨hfr'.w_pc _, by rw [r_of_w_same], by rw [r_of_w_different (by decide), bregs _ (by decide), hx1],
    by rw [r_of_w_different (by decide)]; exact bx8,
    by rw [r_of_w_different (by decide), bx9, x9_step],
    by rw [r_of_w_different (by decide), bregs _ (by decide), hx10], fun j hj => ?_⟩
  rw [read_mem_bytes_of_w]; simp only [memory_rules, bmem] at hring ⊢
  by_cases hji : j = i
  · subst hji; rw [ring_slot_same, hfr.be32 (he.separate.get 1 2) j hi]
  · rw [ring_slot_other _ _ hF j i (by omega) hi hji]; exact hring j (by omega)

private theorem run_loop {s : ArmState} {steps count : Nat} (inv : ArmState → Nat → Prop)
    (start : inv s 0) (next : ∀ {i t}, i < count → inv t i → inv (run steps t) (i+1)) :
    ∀ i ≤ count, inv (run (steps * i) s) i
  | 0, _ => start
  | i + 1, hi => by rw [Nat.mul_succ, run_plus]; exact next hi (run_loop inv start next i (by omega))

/-! ## Middle and Loop 2 -/

private def HRegs (s : ArmState) (H : Hash256) : Prop :=
  w32 10#5 s = H.w0 ∧ w32 11#5 s = H.w1 ∧ w32 9#5 s = H.w2 ∧ w32 8#5 s = H.w3 ∧
  w32 15#5 s = H.w4 ∧ w32 14#5 s = H.w5 ∧ w32 13#5 s = H.w6 ∧ w32 12#5 s = H.w7

private def SRegs (s : ArmState) (S : Hash256) : Prop :=
  w32 19#5 s = S.w0 ∧ w32 5#5 s = S.w1 ∧ w32 4#5 s = S.w2 ∧ w32 6#5 s = S.w3 ∧
  w32 22#5 s = S.w4 ∧ w32 2#5 s = S.w5 ∧ w32 17#5 s = S.w6 ∧ w32 21#5 s = S.w7

private abbrev middle_clobbers : List StateField :=
  [.GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 8#5, .GPR 9#5,
   .GPR 10#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .GPR 14#5, .GPR 15#5, .GPR 17#5, .GPR 19#5,
   .GPR 21#5, .GPR 22#5, .PC]

set_option maxHeartbeats 0 in
private theorem middle_body (s0 sf : ArmState) (X0 : BitVec 64) (hX0 : mem_legal' X0 32)
    (h_s0_pc : r .PC s0 = 0x1009c#64) (h_s0_program : s0.program = text_program)
    (h_s0_err : r .ERR s0 = .None) (h_s0_sp_aligned : CheckSPAlignment s0)
    (hx0 : r (.GPR 0#5) s0 = X0) (h_run : sf = run 16 s0) :
    r .PC sf = 0x100dc#64 ∧ r .ERR sf = .None ∧ sf.program = text_program ∧ CheckSPAlignment sf ∧
    r (.GPR 1#5) sf = rodata_base ∧ r (.GPR 3#5) sf = r (.GPR 31#5) s0 ∧ r (.GPR 7#5) sf = 0#64 ∧
    HRegs sf (state_at X0 s0) ∧ SRegs sf (state_at X0 s0) ∧ sf.mem = s0.mem ∧
    (∀ f, f ∉ middle_clobbers → r f sf = r f s0) := by
  simp only [HRegs, SRegs, state_at, w32, rodata_base]
  sym_n 16
  simp only [memory_rules] at *
  try (sym_regs [middle_clobbers])
  all_goals mem_simp [ldp_lo hX0, ldp_lo_a hX0, ldp_hi hX0, ldp_hi_a hX0,
    BitVec.add_assoc, BitVec.reduceAdd, _root_.and_self]

private structure Loop2At (e s : ArmState) (t : Nat) (S : Hash256) (R : Nat → BitVec 32) : Prop where
  fr : Frame e s
  pc : r .PC s = if t < 64 then 0x100dc#64 else 0x101ac#64
  x1 : r (.GPR 1#5) s = rodata_base
  x3 : r (.GPR 3#5) s = frame e
  x7 : r (.GPR 7#5) s = BitVec.ofNat 64 t
  h0 : HRegs s (state_at (r (.GPR 0#5) e) e)
  st : SRegs s S
  h16 : 0 < t → w32 16#5 s = S.w7
  ring : ∀ j < 16, read_mem_bytes 4 (frame e + BitVec.ofNat 64 (4 * j)) s = R j

private theorem Frame.state_at {e s : ArmState} (h : Frame e s) {a : BitVec 64}
    (hsep : mem_separate' a 32 (frame e) 160) : state_at a s = state_at a e := by
  simp only [SimplicityBin.SHA256.state_at, Hash256.mk.injEq]
  exact ⟨h.mem 4 _ (word_sep0 hsep), h.mem 4 _ (word_sep hsep 4#64 (by decide)),
    h.mem 4 _ (word_sep hsep 8#64 (by decide)), h.mem 4 _ (word_sep hsep 12#64 (by decide)),
    h.mem 4 _ (word_sep hsep 16#64 (by decide)), h.mem 4 _ (word_sep hsep 20#64 (by decide)),
    h.mem 4 _ (word_sep hsep 24#64 (by decide)), h.mem 4 _ (word_sep hsep 28#64 (by decide))⟩

private def ring0 (e : ArmState) (j : Nat) : BitVec 32 :=
  be32_at (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * j)) e

private theorem middle {e s : ArmState} (he : CompressPre e) (h : Loop1At e s 16) :
    Loop2At e (run 16 s) 0 (state_at (r (.GPR 0#5) e) e) (ring0 e) := by
  obtain ⟨hfr, hpc, -, -, -, -, hring⟩ := h
  obtain ⟨bpc, berr, bprog, bspa, bx1, bx3, bx7, bh0, bst, bmem, bregs⟩ :=
    middle_body s (run 16 s) (r (.GPR 0#5) e) (he.separate.get 0 2).ha hpc hfr.program hfr.err
      hfr.sp_aligned (hfr.regs _ (by decide)) rfl
  have hst := hfr.state_at (he.separate.get 0 2)
  refine ⟨Frame.of_regs hfr bprog berr bspa (bregs _ (by decide))
    (fun f hf => bregs f (not_mem_of_subset (by decide) hf)) bmem, bpc, bx1,
    bx3.trans hfr.sp, bx7, hst ▸ bh0, hst ▸ bst, fun h => absurd h (by decide), fun j hj => ?_⟩
  simp only [memory_rules, bmem] at hring ⊢; exact hring j hj

private theorem w32_w_pc (i : BitVec 5) (v : BitVec 64) (s : ArmState) : w32 i (w .PC v s) = w32 i s := by
  simp only [w32]; rw [r_of_w_different (fun h => StateField.noConfusion h)]

private abbrev loop2_clobbers : List StateField :=
  [.GPR 2#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 16#5, .GPR 17#5, .GPR 19#5,
   .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 24#5, .GPR 25#5, .GPR 26#5, .GPR 27#5,
   .GPR 28#5, .GPR 29#5, .GPR 30#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

set_option maxHeartbeats 0 in
private theorem loop2_body (s0 sf : ArmState) (t : Nat) (F : BitVec 64) (S : Hash256)
    (R : Nat → BitVec 32) (ht : t < 64)
    (h_s0_pc : r .PC s0 = 0x100dc#64) (h_s0_program : s0.program = text_program)
    (h_s0_err : r .ERR s0 = .None) (h_s0_sp_aligned : CheckSPAlignment s0)
    (hx7 : r (.GPR 7#5) s0 = BitVec.ofNat 64 t) (hx1 : r (.GPR 1#5) s0 = rodata_base)
    (hx3 : r (.GPR 3#5) s0 = F)
    (hK : read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 (4 * t)) s0 = SHA256.k t)
    (hR : ∀ j < 16, read_mem_bytes 4 (F + BitVec.ofNat 64 (4 * j)) s0 = R j)
    (hS : SRegs s0 S) (h_run : sf = run 51 s0) :
    r .PC sf = 0x101a8#64 ∧ r .ERR sf = .None ∧ sf.program = text_program ∧ CheckSPAlignment sf ∧
    r (.GPR 7#5) sf = BitVec.ofNat 64 (t + 1) ∧
    r (.FLAG .Z) sf = (if t + 1 = 64 then 1#1 else 0#1) ∧
    SRegs sf (SHA256.round S (SHA256.k t) (R (t % 16))) ∧
    w32 16#5 sf = (SHA256.round S (SHA256.k t) (R (t % 16))).w7 ∧
    sf.mem = Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * (t % 16))) (ringNext t R) s0.mem ∧
    (∀ f, f ∉ loop2_clobbers → r f sf = r f s0) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := S
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hS
  simp only [w32] at ha hb hc hd he hf hg hh
  let memEq (s : ArmState) (m : Memory) : Prop := s.mem = m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ memEq sf _ ∧ _
  sym_n 51
  lsl2_at (r (.GPR 7#5) s5) at h_s6_x22
  lsl2_at (r (.GPR 20#5) s8) at h_s9_x26
  lsl2_at (r (.GPR 23#5) s14) at h_s15_x23
  lsl2_at (r (.GPR 6#5) s19) at h_s20_x29
  lsl2_at (r (.GPR 24#5) s32) at h_s33_x21
  lsl2_at (r (.GPR 20#5) s49) at h_s50_memory_effects
  simp only [SRegs, w32, memEq, memory_rules] at *
  have hms : s5.mem = s0.mem ∧ s8.mem = s0.mem ∧ s14.mem = s0.mem ∧ s19.mem = s0.mem ∧
      s32.mem = s0.mem ∧ s49.mem = s0.mem ∧ s51.mem = s50.mem := by grind
  obtain ⟨hm5, hm8, hm14, hm19, hm32, hm49, hm51⟩ := hms
  have hR' : ∀ j, Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * (j % 16))) s0.mem = R (j % 16) :=
    fun j => hR _ (Nat.mod_lt _ (by decide))
  refine ⟨ofNat_succ t, ?z, ?st, ?h16, ?mem, ?regs⟩
  case regs => sym_regs [loop2_clobbers]
  case z =>
    rw [ofNat_succ, cmp_z (t + 1) 64 0xffffffffffffffbf#64 (by decide) (by omega)]
    simp only [show (t + 1 = 64) ↔ (t = 63) by omega]
  case h16 => sym_aggregate; exact hg
  case mem =>
    rw [hm51, h_s50_memory_effects, hm49]
    sym_aggregate
    simp only [hm8, hm14, hm19, hm32, idx_t t ht, idx_succ t ht, idx_add32 t 14 ht (by decide),
      idx_add32 t 9 ht (by decide), hR', ssig0_32, ssig1_32, ringNext]
    congr 1; ac_rfl
  case st =>
    sym_aggregate
    simp only [hm5, hm8, idx_t t ht, ofNat_lsl2, hK, hR', ha, hb, hc, hd, he, hf, hg, hh,
      maj32, bsig0_32, bsig1_32, ch_orr, SHA256.round]
    refine ⟨?_, trivial, trivial, trivial, ?_, trivial, trivial, trivial⟩ <;> ac_rfl

private theorem loop2_branch (s : ArmState) (hprog : s.program = text_program)
    (hpc : r .PC s = 0x101a8#64) (herr : r .ERR s = .None) (c : Nat) (hc : c ≤ 64)
    (hz : r (.FLAG .Z) s = if c = 64 then 1#1 else 0#1) :
    run 1 s = w .PC (if c < 64 then 0x100dc#64 else 0x101ac#64) s := by
  show stepi s = _; rw [text_program.stepi_eq_0x101a8 hprog hpc herr]
  by_cases h64 : c = 64
  · subst h64; simp [hz]
  · simp [hz, h64, show c < 64 by omega]

private theorem loop2_iter {e s : ArmState} (he : CompressPre e) {t : Nat} (ht : t < 64) {S : Hash256}
    {R : Nat → BitVec 32} (h : Loop2At e s t S R) :
    Loop2At e (run 52 s) (t + 1) (SHA256.round S (SHA256.k t) (R (t % 16))) (ringUpd t R) := by
  obtain ⟨hfr, hpc, hx1, hx3, hx7, hh0, hst, -, hring⟩ := h
  simp only [ht, ↓reduceIte] at hpc
  have hK : read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 (4 * t)) s = SHA256.k t := by
    have hrf : mem_separate' rodata_base rodata_size (frame e) 160 := he.separate.get 4 2
    rw [hfr.mem 4 _ (rodata_word_sep hrf (by decide) t ht)]
    exact rodata_k e he.rodata_loaded t ht
  obtain ⟨bpc, berr, bprog, bspa, bx7, bz, bst, bh16, bmem, bregs⟩ :=
    loop2_body s (run 51 s) t (frame e) S R ht hpc hfr.program hfr.err hfr.sp_aligned
      hx7 hx1 hx3 hK hring hst rfl
  rw [show 52 = 51 + 1 from rfl, run_plus, loop2_branch _ bprog bpc berr (t + 1) (by omega) bz]
  generalize run 51 s = s' at bprog berr bspa bx7 bst bh16 bmem bregs ⊢
  have hF : mem_legal' (frame e) 160 := (he.separate.get 0 2).hb
  have hfr' := Frame.of_store hfr hF bprog berr bspa (bregs _ (by decide))
    (fun f hf => bregs f (not_mem_of_subset (by decide) hf)) (t % 16) (Nat.mod_lt _ (by decide)) _ bmem
  refine ⟨hfr'.w_pc _, by rw [r_of_w_same], by rw [r_of_w_different (by decide), bregs _ (by decide), hx1],
    by rw [r_of_w_different (by decide), bregs _ (by decide), hx3],
    by rw [r_of_w_different (by decide)]; exact bx7, ?_, by simpa only [SRegs, w32_w_pc] using bst,
    fun _ => (w32_w_pc _ _ _).trans bh16, fun j hj => ?_⟩
  · simp only [HRegs, w32_w_pc, w32] at hh0 ⊢
    simp (disch := decide) only [bregs]; exact hh0
  · rw [read_mem_bytes_of_w]; simp only [memory_rules, bmem] at hring ⊢
    rw [ring_store _ _ hF t _ R hring j hj]; rfl

private theorem rounds {e s : ArmState} (he : CompressPre e) {H : Hash256} {R : Nat → BitVec 32}
    (h : Loop2At e s 0 H R) :
    Loop2At e (run (52 * 64) s) 64 (ringLoop 64 H R).1 (ringLoop 64 H R).2 :=
  run_loop (steps := 52) (count := 64)
    (fun t i => Loop2At e t i (ringLoop i H R).1 (ringLoop i H R).2)
    h (fun ht h => loop2_iter he ht h) 64 (by decide)

/-! ## Epilogue and full call -/

private abbrev epi_clobbers : List StateField :=
  [.GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5,
   .GPR 23#5, .GPR 24#5, .GPR 25#5, .GPR 26#5, .GPR 27#5, .GPR 28#5, .GPR 29#5, .GPR 30#5,
   .GPR 31#5, .PC]

private abbrev epi_mem (m : Memory) (X0 : BitVec 64) (H S : Hash256) : Memory :=
  Memory.write_bytes 8 (X0 + 24#64) ((S.w7 + H.w7) ++ (S.w6 + H.w6)) <|
  Memory.write_bytes 8 X0 ((S.w1 + H.w1) ++ (S.w0 + H.w0)) <|
  Memory.write_bytes 8 (X0 + 16#64) ((S.w5 + H.w5) ++ (S.w4 + H.w4)) <|
  Memory.write_bytes 8 (X0 + 8#64) ((S.w3 + H.w3) ++ (S.w2 + H.w2)) m

set_option maxHeartbeats 0 in
private theorem epilogue_body (e s0 sf : ArmState) (X0 : BitVec 64) (H S : Hash256)
    (hsep : mem_separate' X0 32 (frame e) 160)
    (h_s0_pc : r .PC s0 = 0x101ac#64) (h_s0_program : s0.program = text_program)
    (h_s0_err : r .ERR s0 = .None) (h_s0_sp_aligned : CheckSPAlignment s0)
    (hx0 : r (.GPR 0#5) s0 = X0) (hsp : r (.GPR 31#5) s0 = frame e)
    (hH : HRegs s0 H) (hS : SRegs s0 S) (h16 : w32 16#5 s0 = S.w7)
    (hsaved : read_mem_bytes 16 (frame e + 64#64) s0 = r (.GPR 30#5) e ++ r (.GPR 29#5) e ∧
      read_mem_bytes 16 (frame e + 80#64) s0 = r (.GPR 27#5) e ++ r (.GPR 28#5) e ∧
      read_mem_bytes 16 (frame e + 96#64) s0 = r (.GPR 25#5) e ++ r (.GPR 26#5) e ∧
      read_mem_bytes 16 (frame e + 112#64) s0 = r (.GPR 23#5) e ++ r (.GPR 24#5) e ∧
      read_mem_bytes 16 (frame e + 128#64) s0 = r (.GPR 21#5) e ++ r (.GPR 22#5) e ∧
      read_mem_bytes 16 (frame e + 144#64) s0 = r (.GPR 19#5) e ++ r (.GPR 20#5) e)
    (h_run : sf = run 20 s0) :
    r .ERR sf = .None ∧ sf.program = text_program ∧ r .PC sf = r (.GPR 30#5) e ∧
    r (.GPR 19#5) sf = r (.GPR 19#5) e ∧ r (.GPR 20#5) sf = r (.GPR 20#5) e ∧
    r (.GPR 21#5) sf = r (.GPR 21#5) e ∧ r (.GPR 22#5) sf = r (.GPR 22#5) e ∧
    r (.GPR 23#5) sf = r (.GPR 23#5) e ∧ r (.GPR 24#5) sf = r (.GPR 24#5) e ∧
    r (.GPR 25#5) sf = r (.GPR 25#5) e ∧ r (.GPR 26#5) sf = r (.GPR 26#5) e ∧
    r (.GPR 27#5) sf = r (.GPR 27#5) e ∧ r (.GPR 28#5) sf = r (.GPR 28#5) e ∧
    r (.GPR 29#5) sf = r (.GPR 29#5) e ∧ r (.GPR 30#5) sf = r (.GPR 30#5) e ∧
    r (.GPR 31#5) sf = r (.GPR 31#5) e ∧ sf.mem = epi_mem s0.mem X0 H S ∧
    (∀ f, f ∉ epi_clobbers → r f sf = r f s0) := by
  obtain ⟨h64, h80, h96, h112, h128, h144⟩ := hsaved
  obtain ⟨hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7⟩ := hH
  obtain ⟨ha, hb, hc, hd, he, hf, hg, -⟩ := hS
  simp only [w32] at hH0 hH1 hH2 hH3 hH4 hH5 hH6 hH7 ha hb hc hd he hf hg h16
  simp only [memory_rules] at h64 h80 h96 h112 h128 h144
  have hsep' := hsep.symm
  sym_n 20
  case h_s19_sp_aligned => exact sp_aligned_add h_s18_sp_aligned 160#64 (by decide)
  simp only [memory_rules] at *
  sym_regs [epi_clobbers]
  mem_simp [rdn_wr_sep hsep', rdn_wr_sep_b hsep', h64, h80, h96, h112, h128, h144,
    extractLsb'_append_hi64, extractLsb'_append_lo64, epi_mem, hH0, hH1, hH2, hH3, hH4, hH5, hH6,
    hH7, ha, hb, hc, hd, he, hf, hg, h16, _root_.and_self]

set_option maxHeartbeats 0 in
private theorem compress_full (s0 sf : ArmState) (h_pre : CompressPre s0)
    (h_run : sf = run 3586 s0) :
    sf.program = text_program ∧ read_err sf = .None ∧
    state_at (r (.GPR 0) s0) sf =
      SHA256.compress (state_at (r (.GPR 0) s0) s0) (block_at (r (.GPR 1) s0) s0) ∧
    read_mem_bytes 32 (r (.GPR 0) s0) sf =
      le_bytes (SHA256.compress (state_at (r (.GPR 0) s0) s0) (block_at (r (.GPR 1) s0) s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    (∀ f, f ∉ compress_clobbers → r f sf = r f s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 0) s0, 32), (r (.GPR 31) s0 - 160#64, 160)] (sf, s0) := by
  have hsplit : run 3586 s0 = run 20 (run (52 * 64) (run 16 (run (13 * 16) (run 14 s0)))) := by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus]
  rw [hsplit] at h_run; subst h_run
  have loaded := run_loop (steps := 13) (count := 16) (Loop1At s0)
    (prologue s0 _ h_pre rfl) (fun hi h => loop1_iter h_pre hi h) 16 (by decide)
  have h4 := rounds h_pre (middle h_pre loaded)
  generalize run (52 * 64) (run 16 (run (13 * 16) (run 14 s0))) = s at h4 ⊢
  obtain ⟨hfr, hpc, -, -, -, hh0, hst, h16, -⟩ := h4
  obtain ⟨herr, hprog, hpc', h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hsp,
      hmem, hregs⟩ :=
    epilogue_body s0 s (run 20 s) (r (.GPR 0#5) s0) _ _ (h_pre.separate.get 0 2) hpc
      hfr.program hfr.err hfr.sp_aligned (hfr.regs _ (by decide)) hfr.sp hh0 hst (h16 (by decide))
      hfr.saved rfl
  generalize run 20 s = sf at herr hprog hpc' h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 hsp hmem hregs ⊢
  have hst_legal : mem_legal' (r (.GPR 0#5) s0) 32 := (h_pre.separate.get 0 2).ha
  have hout : state_at (r (.GPR 0#5) s0) sf =
      SHA256.compress (state_at (r (.GPR 0#5) s0) s0) (block_at (r (.GPR 1#5) s0) s0) := by
    rw [show block_at (r (.GPR 1#5) s0) s0 = ringWindow 0 (ring0 s0) from rfl, compress_eq_ringLoop]
    generalize state_at (r (.GPR 0#5) s0) s0 = H at hmem ⊢
    generalize (ringLoop 64 H (ring0 s0)).1 = S at hmem ⊢
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := stp4_readback' s.mem (r (.GPR 0#5) s0)
      hst_legal (S.w0 + H.w0) (S.w1 + H.w1) (S.w2 + H.w2) (S.w3 + H.w3) (S.w4 + H.w4)
      (S.w5 + H.w5) (S.w6 + H.w6) (S.w7 + H.w7)
    simp only [SimplicityBin.SHA256.state_at, memory_rules, hmem, epi_mem, r0, r1, r2, r3, r4, r5,
      r6, r7, SHA256.addState]
    simp only [BitVec.add_comm]
  refine ⟨hprog, herr, hout, ?_, hpc', fun f hf => ?_, fun n addr hsep => ?_⟩
  · simp only [BitVec.ofNat_eq_ofNat]
    rw [← hout]; simp only [memory_rules, le_bytes, SimplicityBin.SHA256.state_at]
    exact read_bytes_32 sf.mem _ hst_legal
  · by_cases hcs : f ∈ callee_saved
    · simp only [callee_saved, List.mem_cons, List.not_mem_nil, or_false] at hcs
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
    · have hf' : f ∉ compress_clobbers ++ callee_saved := fun h => (List.mem_append.1 h).elim hf hcs
      rw [hregs f (not_mem_of_subset (by decide) hf'), hfr.regs f hf']
  · have h0 := hfr.mem n addr (hsep.get 0 2)
    have hs0 : mem_separate' addr n (r (.GPR 0#5) s0) 32 := hsep.get 0 1
    simp only [memory_rules, hmem, epi_mem] at h0 ⊢
    rw [stp4_frame' s.mem _ n addr hs0]; exact h0

theorem compress_machine_code_correct (s0 sf : ArmState) (h_pre : CompressPre s0)
    (h_run : sf = run 3586 s0) :
    read_err sf = .None ∧
    state_at (r (.GPR 0) s0) sf =
      SHA256.compress (state_at (r (.GPR 0) s0) s0) (block_at (r (.GPR 1) s0) s0) ∧
    read_mem_bytes 32 (r (.GPR 0) s0) sf =
      le_bytes (SHA256.compress (state_at (r (.GPR 0) s0) s0) (block_at (r (.GPR 1) s0) s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    (∀ f, f ∉ compress_clobbers → r f sf = r f s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 0) s0, 32), (r (.GPR 31) s0 - 160#64, 160)] (sf, s0) :=
  (compress_full s0 sf h_pre h_run).2

theorem compress_program_preserved (s0 : ArmState) (h_pre : CompressPre s0) :
    (run 3586 s0).program = text_program :=
  (compress_full s0 _ h_pre rfl).1

/-! ## Non-vacuity -/

def hashWord (H : Hash256) : Nat → BitVec 32
  | 0 => H.w0 | 1 => H.w1 | 2 => H.w2 | 3 => H.w3 | 4 => H.w4 | 5 => H.w5 | 6 => H.w6 | _ => H.w7

private def witnessMem (H : Hash256) (block : Fin 64 → BitVec 8) : Memory := fun a =>
  if (a - 0x30000#64).toNat < 32 then
    extractLsb' (8 * ((a - 0x30000#64).toNat % 4)) 8 (hashWord H ((a - 0x30000#64).toNat / 4))
  else if h : (a - 0x40000#64).toNat < 64 then block ⟨_, h⟩
  else rodataMem a

theorem compress_pre_satisfiable (H : Hash256) (block : Fin 64 → BitVec 8) : ∃ s0,
    CompressPre s0 ∧
    r (.GPR 0) s0 = 0x30000#64 ∧ r (.GPR 1) s0 = 0x40000#64 ∧
    r (.GPR 31) s0 = 0x50000#64 ∧ r (.GPR 30) s0 = 0x100000#64 ∧
    state_at (r (.GPR 0) s0) s0 = H ∧
    ∀ j : Fin 64, read_mem_bytes 1 (r (.GPR 1) s0 + BitVec.ofNat 64 j) s0 = block j := by
  obtain ⟨s0, he, x0, x1, -, -, -, sp, x30, hmem⟩ :=
    args5_witness text_program entry_r4s_sha256_compress 0x30000#64 0x40000#64 0#64 0#64 0#64
      0x50000#64 (by decide) (witnessMem H block)
  refine ⟨s0, ⟨he, ?rodata, ?sep⟩, x0, x1, sp, x30, ?state, ?block⟩
  case rodata =>
    refine rodataLoaded_of_mem fun i hi => ?_
    rw [hmem, Memory.read_bytes_one_eq, Memory.read_bytes_one_eq]
    show witnessMem H block (rodata_base + BitVec.ofNat 64 i) = rodataMem (rodata_base + BitVec.ofNat 64 i)
    simp only [rodata_size] at hi
    have h0 : ¬ (rodata_base + BitVec.ofNat 64 i - 0x30000#64).toNat < 32 := by simp only [rodata_base]; bv_omega
    have h1 : ¬ (rodata_base + BitVec.ofNat 64 i - 0x40000#64).toNat < 64 := by simp only [rodata_base]; bv_omega
    simp only [witnessMem, h0, h1, ↓reduceIte, ↓reduceDIte]
  case sep =>
    simp only [x0, x1, sp, Memory.Region.pairwiseSeparate]
    simp [Memory.Region.separate, mem_separate'.iff_omega, text_base, text_size, rodata_base, rodata_size]
  case block =>
    intro j; rw [x1, hmem, Memory.read_bytes_one_eq]
    show witnessMem H block (0x40000#64 + BitVec.ofNat 64 j) = _
    have hj := j.isLt
    have h0 : ¬ (0x40000#64 + BitVec.ofNat 64 j - 0x30000#64).toNat < 32 := by bv_omega
    have h1 : (0x40000#64 + BitVec.ofNat 64 j - 0x40000#64).toNat = j.val := by bv_omega
    simp only [witnessMem, h0, show (0x40000#64 + BitVec.ofNat 64 j - 0x40000#64).toNat < 64 by omega,
      ↓reduceIte, ↓reduceDIte]
    exact congrArg block (Fin.ext h1)
  case state =>
    simp only [x0, state_at, hmem, read_bytes_4, Memory.read, read_store, witnessMem,
      BitVec.reduceAdd, BitVec.reduceSub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, hashWord, Hash256.wordToBytes_roundtrip]

def hashesMem (le0 : Bool) (hs : Nat → Hash256) : Memory := fun a =>
  if (a - 0x30000#64).toNat < 160 then
    extractLsb' (8 * (if le0 && (a - 0x30000#64).toNat < 32 then (a - 0x30000#64).toNat % 4
      else 3 - (a - 0x30000#64).toNat % 4)) 8
      (hashWord (hs ((a - 0x30000#64).toNat / 32)) ((a - 0x30000#64).toNat % 32 / 4))
  else rodataMem a

theorem hashesMem_spec {s : ArmState} {le0 : Bool} {hs : Nat → Hash256}
    (hmem : ∀ n a, read_mem_bytes n a s = Memory.read_bytes n a (hashesMem le0 hs)) :
    RodataLoaded s ∧
    (le0 = false → hash_at 0x30000#64 s = hs 0) ∧ (le0 = true → state_at 0x30000#64 s = hs 0) ∧
    hash_at 0x30020#64 s = hs 1 ∧ hash_at 0x30040#64 s = hs 2 ∧
    hash_at 0x30060#64 s = hs 3 ∧ hash_at 0x30080#64 s = hs 4 := by
  refine ⟨?rodata, ?h0, ?s0, ?h1, ?h2, ?h3, ?h4⟩
  case rodata =>
    refine rodataLoaded_of_mem fun i hi => ?_
    rw [hmem, Memory.read_bytes_one_eq, Memory.read_bytes_one_eq]
    show hashesMem le0 hs (rodata_base + BitVec.ofNat 64 i) = rodataMem (rodata_base + BitVec.ofNat 64 i)
    simp only [rodata_size] at hi
    have h0 : ¬ (rodata_base + BitVec.ofNat 64 i - 0x30000#64).toNat < 160 := by simp only [rodata_base]; bv_omega
    simp only [hashesMem, h0, ↓reduceIte]
  all_goals try (intro hle; subst hle)
  all_goals
    simp only [hash_at, be32_at, state_at, hmem, read_bytes_4, Memory.read_bytes_one_eq,
      Memory.read, read_store, hashesMem, BitVec.reduceAdd, BitVec.reduceSub,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
      Nat.reduceLT, Nat.reduceSub, Bool.and_false, Bool.and_true,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hashWord,
      Hash256.wordToBytes_roundtrip]
  all_goals rfl

theorem hashes_witness (entry : BitVec 64) (le0 : Bool) (hs : Nat → Hash256) : ∃ s0 : ArmState,
    Entry text_program entry s0 ∧ RodataLoaded s0 ∧
    r (.GPR 0) s0 = 0x30000#64 ∧ r (.GPR 1) s0 = 0x30020#64 ∧ r (.GPR 2) s0 = 0x30040#64 ∧
    r (.GPR 3) s0 = 0x30060#64 ∧ r (.GPR 4) s0 = 0x30080#64 ∧ r (.GPR 5) s0 = 0x300a0#64 ∧
    r (.GPR 31) s0 = 0x50000#64 ∧ r (.GPR 30) s0 = 0x100000#64 ∧
    (le0 = false → hash_at 0x30000#64 s0 = hs 0) ∧ (le0 = true → state_at 0x30000#64 s0 = hs 0) ∧
    hash_at 0x30020#64 s0 = hs 1 ∧ hash_at 0x30040#64 s0 = hs 2 ∧
    hash_at 0x30060#64 s0 = hs 3 ∧ hash_at 0x30080#64 s0 = hs 4 := by
  obtain ⟨s0, he, h0, h1, h2, h3, h4, h5, hsp, h30, hmem⟩ :=
    args6_witness text_program entry 0x30000#64 0x30020#64 0x30040#64 0x30060#64 0x30080#64
      0x300a0#64 0x50000#64 (by decide) (hashesMem le0 hs)
  obtain ⟨hrod, hspec⟩ := hashesMem_spec hmem
  exact ⟨s0, he, hrod, h0, h1, h2, h3, h4, h5, hsp, h30, hspec⟩

end SimplicityBin.SHA256
