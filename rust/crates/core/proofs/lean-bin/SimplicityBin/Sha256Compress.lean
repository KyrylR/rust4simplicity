import Arm.Memory.SeparateAutomation
import SimplicityBin.Sha256CompressLemmas

/-! # `r4s_sha256_compress`

`r4s_sha256_compress(state: &mut [u32; 8], block: &[u8; 64])` forwards to
`simplicity_core::sha256::compress_into`, which `rustc` inlined into 115 linked
instructions at `0x10030` (3586 executed). They are, in order:

| segment  | address   | steps      | effect                                               |
|----------|-----------|------------|------------------------------------------------------|
| prologue | `0x10030` | 14         | `sp -= 160`, save `x19`–`x30`, zero the ring          |
| loop 1   | `0x10068` | 16 × 13    | `w[i] = u32::from_be_bytes(block[4i..4i+4])`         |
| middle   | `0x1009c` | 16         | load `*state`, point `x1` at `K` in `.rodata`         |
| loop 2   | `0x100dc` | 64 × 52    | one FIPS 180-4 round and one schedule word per pass  |
| epilogue | `0x101ac` | 20         | `*state += a..h`, restore `x19`–`x30`, `sp`, `ret`    |

The schedule lives in a 16-word ring `w` on the stack (`[sp, sp + 64)` after the
prologue). Each segment is symbolically simulated once; the loops are closed by
induction over the invariants `Loop1At` and `Loop2At`, and `Sha256Ring` turns the
64 ring rounds into `Spec`'s `SHA256.compress`. -/

namespace SimplicityBin.SHA256

open BitVec Simplicity SimplicityBin.Program.Sha256

/-! ## Specification-side views of memory -/

/-- `u32::from_be_bytes` of the four bytes at `a`. -/
def be32_at (a : BitVec 64) (s : ArmState) : BitVec 32 :=
  read_mem_bytes 1 a s ++ read_mem_bytes 1 (a + 1#64) s ++ read_mem_bytes 1 (a + 2#64) s ++
    read_mem_bytes 1 (a + 3#64) s

/-- The 64-byte block at `a` as the sixteen big-endian words `Spec`'s `compress` takes. -/
def block_at (a : BitVec 64) (s : ArmState) : List (BitVec 32) :=
  List.ofFn fun j : Fin 16 => be32_at (a + BitVec.ofNat 64 (4 * j.val)) s

/-- `[u32; 8]` as `rustc` stores it (little-endian words, `w0` lowest), as the 32 bytes
`read_mem_bytes 32` returns. -/
def le_bytes (H : Hash256) : BitVec 256 :=
  H.w7 ++ H.w6 ++ H.w5 ++ H.w4 ++ H.w3 ++ H.w2 ++ H.w1 ++ H.w0

/-- The `rodata_size` bytes of `.rodata` that `just bin-extract` copied from the linked ELF
are loaded at `rodata_base`. -/
def RodataLoaded (s : ArmState) : Prop :=
  ∀ i < rodata_size, read_mem_bytes 1 (rodata_base + BitVec.ofNat 64 i) s = rodata.getD i 0#8

/-- Entry to `r4s_sha256_compress`: the program and `.rodata` are loaded, and the 32-byte
`*state` at `x0`, the 64-byte `*block` at `x1`, the 160-byte stack frame below `sp`,
`.text = [text_base, text_base + text_size)` and
`.rodata = [rodata_base, rodata_base + rodata_size)` (the extracted layout) are pairwise
disjoint (none wraps around the address space). -/
structure CompressPre (s : ArmState) : Prop extends Entry text_program entry_r4s_sha256_compress s where
  rodata_loaded : RodataLoaded s
  separate : Memory.Region.pairwiseSeparate
    [(r (.GPR 0) s, 32), (r (.GPR 1) s, 64), (r (.GPR 31) s - 160#64, 160),
     (text_base, text_size), (rodata_base, rodata_size)]

theorem rodata_k (s : ArmState) (h : RodataLoaded s) (t : Nat) (ht : t < 64) :
    read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 (4 * t)) s = SHA256.k t := by
  have hb : ∀ c < 4, Memory.read (rodata_base + BitVec.ofNat 64 (4 * t + c)) s.mem =
      rodata.getD (4 * t + c) 0#8 := by
    intro c hc
    have := h (4 * t + c) (by simp only [rodata_size]; omega)
    simpa only [memory_rules] using this
  simp only [memory_rules]
  rw [read_bytes_4]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hb 3 (by omega), hb 2 (by omega), hb 1 (by omega),
    show 4 * t = 4 * t + 0 from rfl, hb 0 (by omega)]
  exact rodata_words ⟨t, ht⟩

/-! ## The stack frame -/

/-- Registers that `r4s_sha256_compress` returns with changed values (caller-saved). -/
abbrev compress_clobbers : List StateField :=
  [.GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 8#5, .GPR 9#5,
   .GPR 10#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .GPR 14#5, .GPR 15#5, .GPR 16#5, .GPR 17#5,
   .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

/-- Callee-saved registers and `sp`: changed inside, restored by the epilogue. -/
abbrev callee_saved : List StateField :=
  [.GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 24#5, .GPR 25#5, .GPR 26#5,
   .GPR 27#5, .GPR 28#5, .GPR 29#5, .GPR 30#5, .GPR 31#5]

/-- Base of the 160-byte frame below the entry `sp`. -/
abbrev frame (e : ArmState) : BitVec 64 := r (.GPR 31#5) e - 160#64

/-- What holds of every state `s` between the prologue and the epilogue of the call that
started in `e`: the frame is allocated, `x19`–`x30` are saved at `frame + 64`, and no
memory outside the frame has changed. -/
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

/-- `Frame` survives a stretch of code that keeps `sp`, changes only registers the call may
change, and stores at most one `u32` into ring slot `j`. -/
theorem Frame.of_store {e s s' : ArmState} (h : Frame e s) (hF : mem_legal' (frame e) 160)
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
    rw [ring_slot_saved s.mem _ hF j hj v 64#64 (by decide) (by decide),
      ring_slot_saved s.mem _ hF j hj v 80#64 (by decide) (by decide),
      ring_slot_saved s.mem _ hF j hj v 96#64 (by decide) (by decide),
      ring_slot_saved s.mem _ hF j hj v 112#64 (by decide) (by decide),
      ring_slot_saved s.mem _ hF j hj v 128#64 (by decide) (by decide),
      ring_slot_saved s.mem _ hF j hj v 144#64 (by decide) (by decide)]
    exact hsaved
  · have h0 := hmem0 n addr hsep
    simp only [memory_rules, hmem] at h0 ⊢
    rw [ring_slot_outside s.mem _ j hj v n addr hsep]
    exact h0

/-- `Frame` survives a stretch of code that keeps `sp` and memory and changes only registers
the call may change. -/
theorem Frame.of_regs {e s s' : ArmState} (h : Frame e s)
    (hprog : s'.program = text_program) (herr : r .ERR s' = .None)
    (halign : CheckSPAlignment s') (hsp : r (.GPR 31#5) s' = r (.GPR 31#5) s)
    (hregs : ∀ f, f ∉ compress_clobbers ++ callee_saved → r f s' = r f s)
    (hmem : s'.mem = s.mem) : Frame e s' := by
  obtain ⟨-, -, -, hsp0, hregs0, hsaved, hmem0⟩ := h
  refine ⟨hprog, herr, halign, hsp.trans hsp0, fun f hf => (hregs f hf).trans (hregs0 f hf),
    ?_, fun n addr hsep => ?_⟩
  · simpa only [memory_rules, hmem] using hsaved
  · have h0 := hmem0 n addr hsep
    simpa only [memory_rules, hmem] using h0

/-- `Frame` survives a branch. -/
theorem Frame.w_pc {e s : ArmState} (h : Frame e s) (v : BitVec 64) : Frame e (w .PC v s) := by
  obtain ⟨hprog, herr, halign, hsp, hregs, hsaved, hmem⟩ := h
  refine ⟨by rw [w_program, hprog], by rw [r_of_w_different (by decide), herr],
    by rw [CheckSPAlignment_w_different_eq (by decide)]; exact halign,
    by rw [r_of_w_different (by decide), hsp], fun f hf => ?_,
    by simpa only [read_mem_bytes_of_w] using hsaved,
    fun n addr hsep => by rw [read_mem_bytes_of_w]; exact hmem n addr hsep⟩
  rw [r_of_w_different, hregs f hf]
  rintro rfl
  exact hf (by decide)

/-! ## Prologue -/

/-- Loop 1 is about to run pass `i` (or has finished, `i = 16`): `w[0..i)` hold the first
`i` big-endian words of the block. -/
structure Loop1At (e s : ArmState) (i : Nat) : Prop where
  fr : Frame e s
  pc : r .PC s = if i < 16 then 0x10068#64 else 0x1009c#64
  x1 : r (.GPR 1#5) s = r (.GPR 1#5) e
  x8 : r (.GPR 8#5) s = BitVec.ofNat 64 i
  x9 : r (.GPR 9#5) s = r (.GPR 1#5) e + BitVec.ofNat 64 (4 * i) + 3#64
  x10 : r (.GPR 10#5) s = frame e
  ring : ∀ j < i, read_mem_bytes 4 (frame e + BitVec.ofNat 64 (4 * j)) s =
    be32_at (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * j)) e

set_option maxHeartbeats 0 in
theorem prologue (s0 sf : ArmState) (h : CompressPre s0) (h_run : sf = run 14 s0) :
    Loop1At s0 sf 0 := by
  obtain ⟨⟨h_s0_pc, h_s0_program, h_s0_sp_aligned, h_s0_err⟩, -, h_sep⟩ := h
  have hF : mem_legal' (frame s0) 160 := (h_sep.get 0 2).hb
  simp only [state_simp_rules, entry_r4s_sha256_compress] at h_s0_pc h_s0_err
  sym_n 14
  case h_s1_sp_aligned => exact sp_aligned_sub h_s0_sp_aligned 160#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9
    h_step_10 h_step_11 h_step_12 h_step_13 h_step_14
  simp only [memory_rules] at *
  refine ⟨⟨?program, ?err, ?align, ?sp, ?regs, ?saved, ?mem⟩, ?pc, ?x1, ?x8, ?x9, ?x10, ?ring⟩
  case program => exact h_s14_program
  case align => exact h_s14_sp_aligned
  case regs =>
    simp only [compress_clobbers, callee_saved, List.cons_append, List.nil_append,
      List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil, not_false_eq_true,
      true_implies] at *
    sym_aggregate
  case ring => intro j hj; omega
  case saved =>
    simp only [memory_rules, h_s14_memory_effects, h_s13_memory_effects, h_s12_memory_effects,
      h_s11_memory_effects, h_s10_memory_effects, h_s9_memory_effects, h_s8_memory_effects,
      h_s7_memory_effects, h_s6_memory_effects, h_s5_memory_effects, h_s4_memory_effects,
      h_s3_memory_effects, h_s2_memory_effects, h_s1_memory_effects]
    sym_aggregate
    exact prologue_saved s0.mem (frame s0) hF _ _ _ _ _ _
  case mem =>
    intro n addr hsep
    simp only [memory_rules, h_s14_memory_effects, h_s13_memory_effects, h_s12_memory_effects,
      h_s11_memory_effects, h_s10_memory_effects, h_s9_memory_effects, h_s8_memory_effects,
      h_s7_memory_effects, h_s6_memory_effects, h_s5_memory_effects, h_s4_memory_effects,
      h_s3_memory_effects, h_s2_memory_effects, h_s1_memory_effects]
    sym_aggregate
    exact prologue_outside s0.mem (frame s0) _ _ _ _ _ _ n addr hsep
  all_goals sym_aggregate

/-! ## Loop 1: load the block into the ring -/

/-- Rewrite the `lsl #2` index of a register-offset load/store (`(x:62) ++ 0b00`). -/
macro "lsl2_at " x:term " at " h:ident : tactic =>
  `(tactic| rw (config := { transparency := .default }) [lsl2_eq $x] at $h:ident)

abbrev loop1_clobbers : List StateField :=
  [.GPR 8#5, .GPR 9#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V,
   .PC]

/-- After the 12 straight-line instructions of a loop-1 pass, before its `b.ne`. -/
structure Loop1Step (s0 sf : ArmState) (i : Nat) (A F : BitVec 64) : Prop where
  pc : r .PC sf = 0x10098#64
  err : r .ERR sf = .None
  program : sf.program = text_program
  sp_aligned : CheckSPAlignment sf
  x8 : r (.GPR 8#5) sf = BitVec.ofNat 64 (i + 1)
  x9 : r (.GPR 9#5) sf = A + 3#64 + 4#64
  z : r (.FLAG .Z) sf = if i + 1 = 16 then 1#1 else 0#1
  mem : sf.mem = Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * i)) (be32_at A s0) s0.mem
  regs : ∀ f, f ∉ loop1_clobbers → r f sf = r f s0

set_option maxHeartbeats 0 in
theorem loop1_body (s0 sf : ArmState) (i : Nat) (A F : BitVec 64) (hi : i < 16)
    (h_s0_pc : r .PC s0 = 0x10068#64) (h_s0_program : s0.program = text_program)
    (h_s0_err : r .ERR s0 = .None) (h_s0_sp_aligned : CheckSPAlignment s0)
    (hx8 : r (.GPR 8#5) s0 = BitVec.ofNat 64 i) (hx9 : r (.GPR 9#5) s0 = A + 3#64)
    (hx10 : r (.GPR 10#5) s0 = F) (h_run : sf = run 12 s0) :
    Loop1Step s0 sf i A F := by
  sym_n 12
  lsl2_at (r (.GPR 8#5) s9) at h_s10_memory_effects
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9
    h_step_10 h_step_11 h_step_12
  simp only [memory_rules] at *
  constructor
  case regs =>
    simp only [loop1_clobbers, List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate
  all_goals try simp only [h_s12_memory_effects, h_s11_memory_effects, h_s10_memory_effects,
    h_s9_memory_effects, h_s8_memory_effects, h_s7_memory_effects, h_s6_memory_effects,
    h_s5_memory_effects, h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects,
    h_s1_memory_effects]
  all_goals sym_aggregate
  all_goals try simp only [h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects,
    h_s1_memory_effects]
  case x8 => exact ofNat_succ i
  case z =>
    rw [ofNat_succ, cmp_z (i + 1) 16 0xffffffffffffffef#64 (by decide) (by omega)]
    split <;> split <;> first | rfl | (exfalso; omega)
  case mem =>
    simp only [ofNat_lsl2, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, rev_gather,
      be32_at, memory_rules]

/-- The `b.ne` closing a loop-1 pass. -/
theorem loop1_branch (s : ArmState) (hprog : s.program = text_program)
    (hpc : r .PC s = 0x10098#64) (herr : r .ERR s = .None) (c : Nat) (hc : c ≤ 16)
    (hz : r (.FLAG .Z) s = if c = 16 then 1#1 else 0#1) :
    run 1 s = w .PC (if c < 16 then 0x10068#64 else 0x1009c#64) s := by
  show stepi s = _
  rw [text_program.stepi_eq_0x10098 hprog hpc herr]
  by_cases h16 : c = 16
  · subst h16; simp [hz]
  · simp [hz, h16, show c < 16 by omega]

/-- The block is outside the frame, so the frame's stores leave it alone. -/
theorem Frame.be32 {e s : ArmState} (h : Frame e s)
    (hblk : mem_separate' (r (.GPR 1#5) e) 64 (frame e) 160) (i : Nat) (hi : i < 16) :
    be32_at (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * i)) s =
      be32_at (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * i)) e := by
  unfold be32_at
  rw [h.mem 1 _ (block_byte_sep0 hblk i hi), h.mem 1 _ (block_byte_sep hblk i 1 hi (by decide)),
    h.mem 1 _ (block_byte_sep hblk i 2 hi (by decide)),
    h.mem 1 _ (block_byte_sep hblk i 3 hi (by decide))]

theorem CompressPre.frame_legal {e : ArmState} (he : CompressPre e) :
    mem_legal' (frame e) 160 := (he.separate.get 0 2).hb

theorem CompressPre.block_frame {e : ArmState} (he : CompressPre e) :
    mem_separate' (r (.GPR 1#5) e) 64 (frame e) 160 := he.separate.get 1 2

theorem loop1_iter {e s : ArmState} (he : CompressPre e) {i : Nat} (hi : i < 16)
    (h : Loop1At e s i) : Loop1At e (run 13 s) (i + 1) := by
  obtain ⟨hfr, hpc, hx1, hx8, hx9, hx10, hring⟩ := h
  simp only [hi, ↓reduceIte] at hpc
  have hb := loop1_body s (run 12 s) i (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * i)) (frame e) hi
    hpc hfr.program hfr.err hfr.sp_aligned hx8 hx9 hx10 rfl
  rw [show 13 = 12 + 1 from rfl, run_plus,
    loop1_branch _ hb.program hb.pc hb.err (i + 1) (by omega) hb.z]
  generalize run 12 s = s' at hb ⊢
  have hfr' : Frame e s' := Frame.of_store hfr he.frame_legal hb.program hb.err hb.sp_aligned
    (hb.regs _ (by decide)) (fun f hf => hb.regs f (not_mem_of_subset (by decide) hf)) i hi _
    hb.mem
  refine ⟨hfr'.w_pc _, by rw [r_of_w_same], ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [r_of_w_different (by decide), hb.regs _ (by decide), hx1]
  · rw [r_of_w_different (by decide)]; exact hb.x8
  · rw [r_of_w_different (by decide), hb.x9, x9_step]
  · rw [r_of_w_different (by decide), hb.regs _ (by decide), hx10]
  · rw [read_mem_bytes_of_w]
    simp only [memory_rules, hb.mem] at hring ⊢
    by_cases hji : j = i
    · subst hji
      rw [ring_slot_same _ _ he.frame_legal j hi, hfr.be32 he.block_frame j hi]
    · rw [ring_slot_other _ _ he.frame_legal j i (by omega) hi hji]
      exact hring j (by omega)

theorem loop1_all {e s : ArmState} (he : CompressPre e) (h : Loop1At e s 0) :
    ∀ n ≤ 16, Loop1At e (run (13 * n) s) n
  | 0, _ => h
  | n + 1, hn => by
    rw [show 13 * (n + 1) = 13 * n + 13 by omega, run_plus]
    exact loop1_iter he (by omega) (loop1_all he h n (by omega))

/-! ## Middle: load `*state`, point `x1` at `K` -/

/-- `*state` as the `ldp`s left it in `w10, w11, w9, w8, w15, w14, w13, w12`. -/
def HRegs (s : ArmState) (H : Hash256) : Prop :=
  w32 10#5 s = H.w0 ∧ w32 11#5 s = H.w1 ∧ w32 9#5 s = H.w2 ∧ w32 8#5 s = H.w3 ∧
    w32 15#5 s = H.w4 ∧ w32 14#5 s = H.w5 ∧ w32 13#5 s = H.w6 ∧ w32 12#5 s = H.w7

/-- The working variables `a..h` in `w19, w5, w4, w6, w22, w2, w17, w21`. -/
def SRegs (s : ArmState) (S : Hash256) : Prop :=
  w32 19#5 s = S.w0 ∧ w32 5#5 s = S.w1 ∧ w32 4#5 s = S.w2 ∧ w32 6#5 s = S.w3 ∧
    w32 22#5 s = S.w4 ∧ w32 2#5 s = S.w5 ∧ w32 17#5 s = S.w6 ∧ w32 21#5 s = S.w7

abbrev middle_clobbers : List StateField :=
  [.GPR 1#5, .GPR 2#5, .GPR 3#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 8#5, .GPR 9#5,
   .GPR 10#5, .GPR 11#5, .GPR 12#5, .GPR 13#5, .GPR 14#5, .GPR 15#5, .GPR 17#5, .GPR 19#5,
   .GPR 21#5, .GPR 22#5, .PC]

/-- After the 16 instructions between the loops. -/
structure MiddleStep (s0 sf : ArmState) (X0 : BitVec 64) : Prop where
  pc : r .PC sf = 0x100dc#64
  err : r .ERR sf = .None
  program : sf.program = text_program
  sp_aligned : CheckSPAlignment sf
  x1 : r (.GPR 1#5) sf = 131072#64
  x3 : r (.GPR 3#5) sf = r (.GPR 31#5) s0
  x7 : r (.GPR 7#5) sf = 0#64
  h0 : HRegs sf (state_at X0 s0)
  st : SRegs sf (state_at X0 s0)
  mem : sf.mem = s0.mem
  regs : ∀ f, f ∉ middle_clobbers → r f sf = r f s0

set_option maxHeartbeats 0 in
theorem middle_body (s0 sf : ArmState) (X0 : BitVec 64) (hX0 : mem_legal' X0 32)
    (h_s0_pc : r .PC s0 = 0x1009c#64) (h_s0_program : s0.program = text_program)
    (h_s0_err : r .ERR s0 = .None) (h_s0_sp_aligned : CheckSPAlignment s0)
    (hx0 : r (.GPR 0#5) s0 = X0) (h_run : sf = run 16 s0) : MiddleStep s0 sf X0 := by
  obtain ⟨l0, l8, l16, l24⟩ := legal_quarters hX0
  sym_n 16
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9
    h_step_10 h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16
  simp only [memory_rules] at *
  constructor
  case regs =>
    simp only [middle_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  all_goals try simp only [HRegs, SRegs, state_at, w32, memory_rules]
  all_goals try simp only [h_s16_memory_effects, h_s15_memory_effects, h_s14_memory_effects,
    h_s13_memory_effects, h_s12_memory_effects, h_s11_memory_effects, h_s10_memory_effects,
    h_s9_memory_effects, h_s8_memory_effects, h_s7_memory_effects, h_s6_memory_effects,
    h_s5_memory_effects, h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects,
    h_s1_memory_effects]
  all_goals sym_aggregate
  all_goals simp only [read8_lo _ _ l0, read8_hi _ _ l0, read8_lo _ _ l8, read8_hi _ _ l8,
    read8_lo _ _ l16, read8_hi _ _ l16, read8_lo _ _ l24, read8_hi _ _ l24, BitVec.add_assoc, BitVec.reduceAdd, _root_.and_self, h_s3_memory_effects,
    h_s2_memory_effects, h_s1_memory_effects]

/-- Loop 2 is about to run round `t` (or has finished, `t = 64`) with working variables `S`
and ring `R`; `*state` is still in `w8`–`w15`. -/
structure Loop2At (e s : ArmState) (t : Nat) (S : Hash256) (R : Nat → BitVec 32) : Prop where
  fr : Frame e s
  pc : r .PC s = if t < 64 then 0x100dc#64 else 0x101ac#64
  x1 : r (.GPR 1#5) s = rodata_base
  x3 : r (.GPR 3#5) s = frame e
  x7 : r (.GPR 7#5) s = BitVec.ofNat 64 t
  h0 : HRegs s (state_at (r (.GPR 0#5) e) e)
  st : SRegs s S
  h16 : 0 < t → w32 16#5 s = S.w7
  ring : ∀ j < 16, read_mem_bytes 4 (frame e + BitVec.ofNat 64 (4 * j)) s = R j

theorem CompressPre.state_frame {e : ArmState} (he : CompressPre e) :
    mem_separate' (r (.GPR 0#5) e) 32 (frame e) 160 := he.separate.get 0 2

theorem CompressPre.state_legal {e : ArmState} (he : CompressPre e) :
    mem_legal' (r (.GPR 0#5) e) 32 := (he.separate.get 0 2).ha

theorem CompressPre.rodata_frame {e : ArmState} (he : CompressPre e) :
    mem_separate' rodata_base rodata_size (frame e) 160 := he.separate.get 4 2

/-- `*state` is outside the frame. -/
theorem Frame.state_at {e s : ArmState} (h : Frame e s) {a : BitVec 64}
    (hsep : mem_separate' a 32 (frame e) 160) : state_at a s = state_at a e := by
  simp only [SimplicityBin.SHA256.state_at, Hash256.mk.injEq]
  exact ⟨h.mem 4 _ (word_sep0 hsep), h.mem 4 _ (word_sep hsep 4#64 (by decide)),
    h.mem 4 _ (word_sep hsep 8#64 (by decide)), h.mem 4 _ (word_sep hsep 12#64 (by decide)),
    h.mem 4 _ (word_sep hsep 16#64 (by decide)), h.mem 4 _ (word_sep hsep 20#64 (by decide)),
    h.mem 4 _ (word_sep hsep 24#64 (by decide)), h.mem 4 _ (word_sep hsep 28#64 (by decide))⟩

/-- The initial ring: the sixteen big-endian words of the block. -/
def ring0 (e : ArmState) (j : Nat) : BitVec 32 :=
  be32_at (r (.GPR 1#5) e + BitVec.ofNat 64 (4 * j)) e

theorem middle {e s : ArmState} (he : CompressPre e) (h : Loop1At e s 16) :
    Loop2At e (run 16 s) 0 (state_at (r (.GPR 0#5) e) e) (ring0 e) := by
  obtain ⟨hfr, hpc, -, -, -, -, hring⟩ := h
  have hb := middle_body s (run 16 s) (r (.GPR 0#5) e) he.state_legal hpc hfr.program hfr.err
    hfr.sp_aligned (hfr.regs _ (by decide)) rfl
  generalize run 16 s = s' at hb ⊢
  have hst := hfr.state_at he.state_frame
  refine ⟨Frame.of_regs hfr hb.program hb.err hb.sp_aligned (hb.regs _ (by decide))
    (fun f hf => hb.regs f (not_mem_of_subset (by decide) hf)) hb.mem, by rw [hb.pc]; rfl,
    by rw [hb.x1]; rfl, by rw [hb.x3, hfr.sp], hb.x7, hst ▸ hb.h0, hst ▸ hb.st,
    fun h => absurd h (by decide), fun j hj => ?_⟩
  simp only [memory_rules, hb.mem] at hring ⊢
  exact hring j hj

theorem w32_w_pc (i : BitVec 5) (v : BitVec 64) (s : ArmState) : w32 i (w .PC v s) = w32 i s := by
  simp only [w32]
  rw [r_of_w_different (fun h => StateField.noConfusion h)]

theorem HRegs.w_pc {s : ArmState} {H : Hash256} (h : HRegs s H) (v : BitVec 64) :
    HRegs (w .PC v s) H := by
  simpa only [HRegs, w32_w_pc] using h

theorem SRegs.w_pc {s : ArmState} {S : Hash256} (h : SRegs s S) (v : BitVec 64) :
    SRegs (w .PC v s) S := by
  simpa only [SRegs, w32_w_pc] using h

/-! ## Loop 2: 64 rounds over the ring -/

abbrev loop2_clobbers : List StateField :=
  [.GPR 2#5, .GPR 4#5, .GPR 5#5, .GPR 6#5, .GPR 7#5, .GPR 16#5, .GPR 17#5, .GPR 19#5,
   .GPR 20#5, .GPR 21#5, .GPR 22#5, .GPR 23#5, .GPR 24#5, .GPR 25#5, .GPR 26#5, .GPR 27#5,
   .GPR 28#5, .GPR 29#5, .GPR 30#5, .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC]

/-- After the 51 straight-line instructions of round `t`, before its `b.ne`. -/
structure Loop2Step (s0 sf : ArmState) (t : Nat) (F : BitVec 64) (S : Hash256)
    (R : Nat → BitVec 32) : Prop where
  pc : r .PC sf = 0x101a8#64
  err : r .ERR sf = .None
  program : sf.program = text_program
  sp_aligned : CheckSPAlignment sf
  x7 : r (.GPR 7#5) sf = BitVec.ofNat 64 (t + 1)
  z : r (.FLAG .Z) sf = if t + 1 = 64 then 1#1 else 0#1
  st : SRegs sf (SHA256.round S (SHA256.k t) (R (t % 16)))
  h16 : w32 16#5 sf = (SHA256.round S (SHA256.k t) (R (t % 16))).w7
  mem : sf.mem = Memory.write_bytes 4 (F + BitVec.ofNat 64 (4 * (t % 16))) (ringNext t R) s0.mem
  regs : ∀ f, f ∉ loop2_clobbers → r f sf = r f s0

set_option maxHeartbeats 0 in
theorem loop2_body (s0 sf : ArmState) (t : Nat) (F : BitVec 64) (S : Hash256)
    (R : Nat → BitVec 32) (ht : t < 64)
    (h_s0_pc : r .PC s0 = 0x100dc#64) (h_s0_program : s0.program = text_program)
    (h_s0_err : r .ERR s0 = .None) (h_s0_sp_aligned : CheckSPAlignment s0)
    (hx7 : r (.GPR 7#5) s0 = BitVec.ofNat 64 t) (hx1 : r (.GPR 1#5) s0 = rodata_base)
    (hx3 : r (.GPR 3#5) s0 = F)
    (hK : read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 (4 * t)) s0 = SHA256.k t)
    (hR : ∀ j < 16, read_mem_bytes 4 (F + BitVec.ofNat 64 (4 * j)) s0 = R j)
    (hS : SRegs s0 S) (h_run : sf = run 51 s0) :
    Loop2Step s0 sf t F S R := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := S
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hS
  simp only [w32] at ha hb hc hd he hf hg hh
  sym_n 51
  lsl2_at (r (.GPR 7#5) s5) at h_s6_x22
  lsl2_at (r (.GPR 20#5) s8) at h_s9_x26
  lsl2_at (r (.GPR 23#5) s14) at h_s15_x23
  lsl2_at (r (.GPR 6#5) s19) at h_s20_x29
  lsl2_at (r (.GPR 24#5) s32) at h_s33_x21
  lsl2_at (r (.GPR 20#5) s49) at h_s50_memory_effects
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9
    h_step_10 h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17
    h_step_18 h_step_19 h_step_20 h_step_21 h_step_22 h_step_23 h_step_24 h_step_25
    h_step_26 h_step_27 h_step_28 h_step_29 h_step_30 h_step_31 h_step_32 h_step_33
    h_step_34 h_step_35 h_step_36 h_step_37 h_step_38 h_step_39 h_step_40 h_step_41
    h_step_42 h_step_43 h_step_44 h_step_45 h_step_46 h_step_47 h_step_48 h_step_49
    h_step_50 h_step_51
  simp only [memory_rules] at *
  have hR' : ∀ j, Memory.read_bytes 4 (F + BitVec.ofNat 64 (4 * (j % 16))) s0.mem = R (j % 16) :=
    fun j => hR _ (Nat.mod_lt _ (by decide))
  constructor
  case regs =>
    simp only [loop2_clobbers, List.mem_cons, _root_.not_or, and_imp,
      List.not_mem_nil, not_false_eq_true, true_implies] at *
    sym_aggregate
  all_goals try simp only [SRegs, w32]
  all_goals try simp only [h_s51_memory_effects, h_s50_memory_effects, h_s49_memory_effects,
    h_s48_memory_effects, h_s47_memory_effects, h_s46_memory_effects, h_s45_memory_effects,
    h_s44_memory_effects, h_s43_memory_effects, h_s42_memory_effects, h_s41_memory_effects,
    h_s40_memory_effects, h_s39_memory_effects, h_s38_memory_effects, h_s37_memory_effects,
    h_s36_memory_effects, h_s35_memory_effects, h_s34_memory_effects, h_s33_memory_effects,
    h_s32_memory_effects, h_s31_memory_effects, h_s30_memory_effects, h_s29_memory_effects,
    h_s28_memory_effects, h_s27_memory_effects, h_s26_memory_effects, h_s25_memory_effects,
    h_s24_memory_effects, h_s23_memory_effects, h_s22_memory_effects, h_s21_memory_effects,
    h_s20_memory_effects, h_s19_memory_effects, h_s18_memory_effects, h_s17_memory_effects,
    h_s16_memory_effects, h_s15_memory_effects, h_s14_memory_effects, h_s13_memory_effects,
    h_s12_memory_effects, h_s11_memory_effects, h_s10_memory_effects, h_s9_memory_effects,
    h_s8_memory_effects, h_s7_memory_effects, h_s6_memory_effects, h_s5_memory_effects,
    h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects, h_s1_memory_effects]
  all_goals sym_aggregate
  all_goals try simp only [h_s32_memory_effects, h_s31_memory_effects, h_s30_memory_effects,
    h_s29_memory_effects, h_s28_memory_effects, h_s27_memory_effects, h_s26_memory_effects,
    h_s25_memory_effects, h_s24_memory_effects, h_s23_memory_effects, h_s22_memory_effects,
    h_s21_memory_effects, h_s20_memory_effects, h_s19_memory_effects, h_s18_memory_effects,
    h_s17_memory_effects, h_s16_memory_effects, h_s15_memory_effects, h_s14_memory_effects,
    h_s13_memory_effects, h_s12_memory_effects, h_s11_memory_effects, h_s10_memory_effects,
    h_s9_memory_effects, h_s8_memory_effects, h_s7_memory_effects, h_s6_memory_effects,
    h_s5_memory_effects, h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects,
    h_s1_memory_effects]
  case x7 => exact ofNat_succ t
  case z =>
    rw [ofNat_succ, cmp_z (t + 1) 64 0xffffffffffffffbf#64 (by decide) (by omega)]
    split <;> split <;> first | rfl | (exfalso; omega)
  all_goals simp only [idx_t t ht, idx_succ t ht, idx_add32 t 14 ht (by decide),
    idx_add32 t 9 ht (by decide), ofNat_lsl2, hK, hR', ha, hb, hc, hd, he, hf, hg, hh,
    maj32, bsig0_32, bsig1_32, ch_orr, ssig0_32, ssig1_32, SHA256.round, ringNext]
  case mem => congr 1; ac_rfl
  all_goals refine ⟨?_, trivial, trivial, trivial, ?_, trivial, trivial, trivial⟩ <;> ac_rfl

/-- The `b.ne` closing round `t`. -/
theorem loop2_branch (s : ArmState) (hprog : s.program = text_program)
    (hpc : r .PC s = 0x101a8#64) (herr : r .ERR s = .None) (c : Nat) (hc : c ≤ 64)
    (hz : r (.FLAG .Z) s = if c = 64 then 1#1 else 0#1) :
    run 1 s = w .PC (if c < 64 then 0x100dc#64 else 0x101ac#64) s := by
  show stepi s = _
  rw [text_program.stepi_eq_0x101a8 hprog hpc herr]
  by_cases h64 : c = 64
  · subst h64; simp [hz]
  · simp [hz, h64, show c < 64 by omega]

theorem HRegs.of_regs {s s' : ArmState} {H : Hash256} (h : HRegs s H) {L : List StateField}
    (hr : ∀ f, f ∉ L → r f s' = r f s)
    (hL : ∀ x ∈ [StateField.GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 12#5, .GPR 13#5,
      .GPR 14#5, .GPR 15#5], x ∉ L := by decide) : HRegs s' H := by
  simp only [HRegs, w32] at h ⊢
  rw [hr _ (hL (.GPR 8#5) (by decide)), hr _ (hL (.GPR 9#5) (by decide)),
    hr _ (hL (.GPR 10#5) (by decide)),
    hr _ (hL (.GPR 11#5) (by decide)), hr _ (hL (.GPR 12#5) (by decide)),
    hr _ (hL (.GPR 13#5) (by decide)), hr _ (hL (.GPR 14#5) (by decide)),
    hr _ (hL (.GPR 15#5) (by decide))]
  exact h

theorem loop2_iter {e s : ArmState} (he : CompressPre e) {t : Nat} (ht : t < 64) {S : Hash256}
    {R : Nat → BitVec 32} (h : Loop2At e s t S R) :
    Loop2At e (run 52 s) (t + 1) (SHA256.round S (SHA256.k t) (R (t % 16))) (ringUpd t R) := by
  obtain ⟨hfr, hpc, hx1, hx3, hx7, hh0, hst, -, hring⟩ := h
  simp only [ht, ↓reduceIte] at hpc
  have hK : read_mem_bytes 4 (rodata_base + BitVec.ofNat 64 (4 * t)) s = SHA256.k t := by
    rw [hfr.mem 4 _ (rodata_word_sep he.rodata_frame (by decide) t ht)]
    exact rodata_k e he.rodata_loaded t ht
  have hb := loop2_body s (run 51 s) t (frame e) S R ht hpc hfr.program hfr.err hfr.sp_aligned
    hx7 hx1 hx3 hK hring hst rfl
  rw [show 52 = 51 + 1 from rfl, run_plus,
    loop2_branch _ hb.program hb.pc hb.err (t + 1) (by omega) hb.z]
  generalize run 51 s = s' at hb ⊢
  have hfr' : Frame e s' := Frame.of_store hfr he.frame_legal hb.program hb.err hb.sp_aligned
    (hb.regs _ (by decide)) (fun f hf => hb.regs f (not_mem_of_subset (by decide) hf)) (t % 16)
    (Nat.mod_lt _ (by decide)) _ hb.mem
  refine ⟨hfr'.w_pc _, by rw [r_of_w_same], ?_, ?_, ?_, (hh0.of_regs hb.regs).w_pc _,
    hb.st.w_pc _, fun _ => (w32_w_pc _ _ _).trans hb.h16, fun j hj => ?_⟩
  · rw [r_of_w_different (by decide), hb.regs _ (by decide), hx1]
  · rw [r_of_w_different (by decide), hb.regs _ (by decide), hx3]
  · rw [r_of_w_different (by decide)]; exact hb.x7
  · rw [read_mem_bytes_of_w]
    simp only [memory_rules, hb.mem] at hring ⊢
    rw [ring_store _ _ he.frame_legal t _ R hring j hj]
    rfl

theorem loop2_all {e s : ArmState} (he : CompressPre e) {H : Hash256} {R : Nat → BitVec 32}
    (h : Loop2At e s 0 H R) :
    ∀ n ≤ 64, Loop2At e (run (52 * n) s) n (ringLoop n H R).1 (ringLoop n H R).2
  | 0, _ => h
  | n + 1, hn => by
    rw [show 52 * (n + 1) = 52 * n + 52 by omega, run_plus]
    exact loop2_iter he (by omega) (loop2_all he h n (by omega))

/-! ## Epilogue -/

abbrev epi_clobbers : List StateField :=
  [.GPR 8#5, .GPR 9#5, .GPR 10#5, .GPR 11#5, .GPR 19#5, .GPR 20#5, .GPR 21#5, .GPR 22#5,
   .GPR 23#5, .GPR 24#5, .GPR 25#5, .GPR 26#5, .GPR 27#5, .GPR 28#5, .GPR 29#5, .GPR 30#5,
   .GPR 31#5, .PC]

/-- The four `stp`s of `*state += a..h`, in program order (`+8`, `+16`, `+0`, `+24`). -/
abbrev epi_mem (m : Memory) (X0 : BitVec 64) (H S : Hash256) : Memory :=
  Memory.write_bytes 8 (X0 + 24#64) ((S.w7 + H.w7) ++ (S.w6 + H.w6)) <|
  Memory.write_bytes 8 X0 ((S.w1 + H.w1) ++ (S.w0 + H.w0)) <|
  Memory.write_bytes 8 (X0 + 16#64) ((S.w5 + H.w5) ++ (S.w4 + H.w4)) <|
  Memory.write_bytes 8 (X0 + 8#64) ((S.w3 + H.w3) ++ (S.w2 + H.w2)) m

/-- After the epilogue's 20 instructions, `ret` included. -/
structure EpiStep (e s0 sf : ArmState) (X0 : BitVec 64) (H S : Hash256) : Prop where
  err : r .ERR sf = .None
  program : sf.program = text_program
  pc : r .PC sf = r (.GPR 30#5) e
  x19 : r (.GPR 19#5) sf = r (.GPR 19#5) e
  x20 : r (.GPR 20#5) sf = r (.GPR 20#5) e
  x21 : r (.GPR 21#5) sf = r (.GPR 21#5) e
  x22 : r (.GPR 22#5) sf = r (.GPR 22#5) e
  x23 : r (.GPR 23#5) sf = r (.GPR 23#5) e
  x24 : r (.GPR 24#5) sf = r (.GPR 24#5) e
  x25 : r (.GPR 25#5) sf = r (.GPR 25#5) e
  x26 : r (.GPR 26#5) sf = r (.GPR 26#5) e
  x27 : r (.GPR 27#5) sf = r (.GPR 27#5) e
  x28 : r (.GPR 28#5) sf = r (.GPR 28#5) e
  x29 : r (.GPR 29#5) sf = r (.GPR 29#5) e
  x30 : r (.GPR 30#5) sf = r (.GPR 30#5) e
  sp : r (.GPR 31#5) sf = r (.GPR 31#5) e
  mem : sf.mem = epi_mem s0.mem X0 H S
  regs : ∀ f, f ∉ epi_clobbers → r f sf = r f s0

set_option maxHeartbeats 0 in
theorem epilogue_body (e s0 sf : ArmState) (X0 : BitVec 64) (H S : Hash256)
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
    (h_run : sf = run 20 s0) : EpiStep e s0 sf X0 H S := by
  obtain ⟨h64, h80, h96, h112, h128, h144⟩ := hsaved
  obtain ⟨a, b, c, d, e', f, g, h⟩ := S
  obtain ⟨H0, H1, H2, H3, H4, H5, H6, H7⟩ := H
  obtain ⟨hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7⟩ := hH
  obtain ⟨ha, hb, hc, hd, he, hf, hg, -⟩ := hS
  simp only [w32] at hH0 hH1 hH2 hH3 hH4 hH5 hH6 hH7 ha hb hc hd he hf hg h16
  have q144 := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 144#64 8#64 (by decide) (by decide) (by decide))
  have q128 := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 128#64 8#64 (by decide) (by decide) (by decide))
  have q112a := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 112#64 8#64 (by decide) (by decide) (by decide))
  have q112b := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 112#64 16#64 (by decide) (by decide) (by decide))
  have q96a := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 96#64 8#64 (by decide) (by decide) (by decide))
  have q96b := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 96#64 16#64 (by decide) (by decide) (by decide))
  have q80a := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 80#64 8#64 (by decide) (by decide) (by decide))
  have q80b := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 80#64 16#64 (by decide) (by decide) (by decide))
  have q64a := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 64#64 8#64 (by decide) (by decide) (by decide))
  have q64b := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep hsep 64#64 16#64 (by decide) (by decide) (by decide))
  have q64c := fun m => Memory.read_bytes_write_bytes_eq_read_bytes_of_mem_separate' (mem := m)
    (saved_sep0 hsep 64#64 (by decide) (by decide))
  simp only [memory_rules] at h64 h80 h96 h112 h128 h144
  sym_n 20
  case h_s19_sp_aligned => exact sp_aligned_add h_s18_sp_aligned 160#64 (by decide)
  clear h_step_1 h_step_2 h_step_3 h_step_4 h_step_5 h_step_6 h_step_7 h_step_8 h_step_9
    h_step_10 h_step_11 h_step_12 h_step_13 h_step_14 h_step_15 h_step_16 h_step_17
    h_step_18 h_step_19 h_step_20
  simp only [memory_rules] at *
  constructor
  case regs =>
    simp only [epi_clobbers, List.mem_cons, _root_.not_or, and_imp, List.not_mem_nil,
      not_false_eq_true, true_implies] at *
    sym_aggregate
  all_goals try simp only [h_s20_memory_effects, h_s19_memory_effects, h_s18_memory_effects,
    h_s17_memory_effects, h_s16_memory_effects, h_s15_memory_effects, h_s14_memory_effects,
    h_s13_memory_effects, h_s12_memory_effects, h_s11_memory_effects, h_s10_memory_effects,
    h_s9_memory_effects, h_s8_memory_effects, h_s7_memory_effects, h_s6_memory_effects,
    h_s5_memory_effects, h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects,
    h_s1_memory_effects]
  all_goals sym_aggregate
  all_goals try simp only [h_s16_memory_effects, h_s15_memory_effects, h_s14_memory_effects,
    h_s13_memory_effects, h_s12_memory_effects, h_s11_memory_effects, h_s10_memory_effects,
    h_s9_memory_effects, h_s8_memory_effects, h_s7_memory_effects, h_s6_memory_effects,
    h_s5_memory_effects, h_s4_memory_effects, h_s3_memory_effects, h_s2_memory_effects,
    h_s1_memory_effects]
  all_goals sym_aggregate
  all_goals simp only [extractLsb'_append_hi64, extractLsb'_append_lo64, epi_mem, hH0, hH1, hH2,
    hH3, hH4, hH5, hH6, hH7, ha, hb, hc, hd, he, hf, hg, h16]

/-! ## The whole call -/

theorem block_at_eq_ringWindow (e : ArmState) :
    block_at (r (.GPR 1#5) e) e = ringWindow 0 (ring0 e) := by
  rfl

theorem read32_le_bytes (s : ArmState) (a : BitVec 64) (h : mem_legal' a 32) :
    read_mem_bytes 32 a s = le_bytes (state_at a s) := by
  simp only [memory_rules, le_bytes, SimplicityBin.SHA256.state_at]
  exact read_bytes_32 s.mem a h

/-- **`r4s_sha256_compress` computes `Spec`'s SHA-256 compression function.** From any
state satisfying `CompressPre` (program and `.rodata` loaded, `*state`, `*block`, the
stack frame, `.text` and `.rodata` pairwise disjoint), the 3586 instructions of the call
end at the return address with `*state` (little-endian `[u32; 8]` at `x0`) replaced by
`compress(*state, *block)`, where `*block` is read as sixteen big-endian words. Only
caller-saved registers, `[x0, x0 + 32)` and the 160-byte frame below `sp` change. -/
theorem compress_machine_code_correct (s0 sf : ArmState) (h_pre : CompressPre s0)
    (h_run : sf = run 3586 s0) :
    read_err sf = .None ∧
    state_at (r (.GPR 0) s0) sf =
      SHA256.compress (state_at (r (.GPR 0) s0) s0) (block_at (r (.GPR 1) s0) s0) ∧
    read_mem_bytes 32 (r (.GPR 0) s0) sf =
      le_bytes (SHA256.compress (state_at (r (.GPR 0) s0) s0) (block_at (r (.GPR 1) s0) s0)) ∧
    read_pc sf = r (.GPR 30) s0 ∧
    REGS_UNCHANGED_EXCEPT [.GPR 1, .GPR 2, .GPR 3, .GPR 4, .GPR 5, .GPR 6, .GPR 7, .GPR 8,
      .GPR 9, .GPR 10, .GPR 11, .GPR 12, .GPR 13, .GPR 14, .GPR 15, .GPR 16, .GPR 17,
      .FLAG .N, .FLAG .Z, .FLAG .C, .FLAG .V, .PC] (sf, s0) ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 0) s0, 32), (r (.GPR 31) s0 - 160#64, 160)] (sf, s0) := by
  have hsplit : run 3586 s0 = run 20 (run (52 * 64) (run 16 (run (13 * 16) (run 14 s0)))) := by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus]
  rw [hsplit] at h_run
  subst h_run
  have h4 := loop2_all h_pre (middle h_pre (loop1_all h_pre (prologue s0 _ h_pre rfl) 16
    (by decide))) 64 (by decide)
  generalize run (52 * 64) (run 16 (run (13 * 16) (run 14 s0))) = s at h4 ⊢
  obtain ⟨hfr, hpc, -, -, -, hh0, hst, h16, -⟩ := h4
  have hb := epilogue_body s0 s (run 20 s) (r (.GPR 0#5) s0) _ _ h_pre.state_frame hpc
    hfr.program hfr.err hfr.sp_aligned (hfr.regs _ (by decide)) hfr.sp hh0 hst (h16 (by decide))
    hfr.saved rfl
  generalize run 20 s = sf at hb ⊢
  have hcomp : SHA256.compress (state_at (r (.GPR 0#5) s0) s0) (block_at (r (.GPR 1#5) s0) s0) =
      SHA256.addState (state_at (r (.GPR 0#5) s0) s0)
        (ringLoop 64 (state_at (r (.GPR 0#5) s0) s0) (ring0 s0)).1 := by
    rw [block_at_eq_ringWindow, compress_eq_ringLoop]
  have hout : state_at (r (.GPR 0#5) s0) sf =
      SHA256.compress (state_at (r (.GPR 0#5) s0) s0) (block_at (r (.GPR 1#5) s0) s0) := by
    rw [hcomp]
    generalize state_at (r (.GPR 0#5) s0) s0 = H at hb ⊢
    generalize (ringLoop 64 H (ring0 s0)).1 = S at hb ⊢
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := stp4_readback' s.mem (r (.GPR 0#5) s0)
      h_pre.state_legal (S.w0 + H.w0) (S.w1 + H.w1) (S.w2 + H.w2) (S.w3 + H.w3) (S.w4 + H.w4)
      (S.w5 + H.w5) (S.w6 + H.w6) (S.w7 + H.w7)
    simp only [SimplicityBin.SHA256.state_at, memory_rules, hb.mem, epi_mem, r0, r1, r2, r3, r4,
      r5, r6, r7]
    simp only [SHA256.addState, BitVec.add_comm S.w0, BitVec.add_comm S.w1,
      BitVec.add_comm S.w2, BitVec.add_comm S.w3, BitVec.add_comm S.w4, BitVec.add_comm S.w5,
      BitVec.add_comm S.w6, BitVec.add_comm S.w7]
  refine ⟨hb.err, hout, ?_, hb.pc, fun f hf => ?_, fun n addr hsep => ?_⟩
  · exact (read32_le_bytes _ _ h_pre.state_legal).trans (congrArg le_bytes hout)
  · by_cases hcs : f ∈ callee_saved
    · simp only [callee_saved, List.mem_cons, List.not_mem_nil, or_false] at hcs
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hb.x19
      · exact hb.x20
      · exact hb.x21
      · exact hb.x22
      · exact hb.x23
      · exact hb.x24
      · exact hb.x25
      · exact hb.x26
      · exact hb.x27
      · exact hb.x28
      · exact hb.x29
      · exact hb.x30
      · exact hb.sp
    · have hf' : f ∉ compress_clobbers ++ callee_saved :=
        fun h => (List.mem_append.1 h).elim hf hcs
      rw [hb.regs f (not_mem_of_subset (by decide) hf'), hfr.regs f hf']
  · have hs1 : mem_separate' addr n (r (.GPR 0#5) s0) 32 := hsep.get 0 1
    have hs2 : mem_separate' addr n (frame s0) 160 := hsep.get 0 2
    have h0 := hfr.mem n addr hs2
    simp only [memory_rules, hb.mem, epi_mem] at h0 ⊢
    rw [stp4_frame' s.mem _ n addr hs1]
    exact h0

/-- The 3586 instructions keep the program: what a caller needs, beyond
`compress_machine_code_correct`, to keep executing its own code after the `bl`. -/
theorem compress_program_preserved (s0 : ArmState) (h_pre : CompressPre s0) :
    (run 3586 s0).program = text_program := by
  have hsplit : run 3586 s0 = run 20 (run (52 * 64) (run 16 (run (13 * 16) (run 14 s0)))) := by
    rw [← run_plus, ← run_plus, ← run_plus, ← run_plus]
  rw [hsplit]
  have h4 := loop2_all h_pre (middle h_pre (loop1_all h_pre (prologue s0 _ h_pre rfl) 16
    (by decide))) 64 (by decide)
  generalize run (52 * 64) (run 16 (run (13 * 16) (run 14 s0))) = s at h4 ⊢
  obtain ⟨hfr, hpc, -, -, -, hh0, hst, h16, -⟩ := h4
  exact (epilogue_body s0 s (run 20 s) (r (.GPR 0#5) s0) _ _ h_pre.state_frame hpc
    hfr.program hfr.err hfr.sp_aligned (hfr.regs _ (by decide)) hfr.sp hh0 hst (h16 (by decide))
    hfr.saved rfl).program

/-! ## Non-vacuity -/

/-- Memory holding the extracted `.rodata` at `rodata_base` and zeros elsewhere. -/
def rodataMem : Memory := fun a =>
  if (a - rodata_base).toNat < rodata_size then rodata.getD (a - rodata_base).toNat 0#8 else 0#8

/-- Word `k` of `H` (`H.w0`, …, `H.w7`). -/
def hashWord (H : Hash256) : Nat → BitVec 32
  | 0 => H.w0 | 1 => H.w1 | 2 => H.w2 | 3 => H.w3 | 4 => H.w4 | 5 => H.w5 | 6 => H.w6 | _ => H.w7

/-- `rodataMem` with the `[u32; 8]` `H` (little-endian words) at `0x30000` and the 64 bytes
`block` at `0x40000`. -/
def witnessMem (H : Hash256) (block : Fin 64 → BitVec 8) : Memory := fun a =>
  if (a - 0x30000#64).toNat < 32 then
    extractLsb' (8 * ((a - 0x30000#64).toNat % 4)) 8 (hashWord H ((a - 0x30000#64).toNat / 4))
  else if h : (a - 0x40000#64).toNat < 64 then block ⟨_, h⟩
  else rodataMem a

/-- The registers of the witness: `x0 = 0x30000`, `x1 = 0x40000`, `sp = 0x50000`,
`x30 = 0x100000`, `pc` at `r4s_sha256_compress`. -/
def witnessRegs : ArmState :=
  w (.GPR 30) 0x100000#64 <| w (.GPR 31) 0x50000#64 <| w (.GPR 1) 0x40000#64 <|
    w (.GPR 0) 0x30000#64 <| entryState text_program entry_r4s_sha256_compress

/-- `CompressPre` holds for every input: for any `*state = H` and any 64-byte `*block`, here
at `state = 0x30000` and `block = 0x40000`, with `sp = 0x50000` (frame `[0x4ff60, 0x50000)`),
return address `x30 = 0x100000` and `.rodata` loaded. -/
theorem compress_pre_satisfiable (H : Hash256) (block : Fin 64 → BitVec 8) : ∃ s0,
    CompressPre s0 ∧
    r (.GPR 0) s0 = 0x30000#64 ∧ r (.GPR 1) s0 = 0x40000#64 ∧
    r (.GPR 31) s0 = 0x50000#64 ∧ r (.GPR 30) s0 = 0x100000#64 ∧
    state_at (r (.GPR 0) s0) s0 = H ∧
    ∀ j : Fin 64, read_mem_bytes 1 (r (.GPR 1) s0 + BitVec.ofNat 64 j) s0 = block j := by
  obtain ⟨s0, hs0⟩ : ∃ s : ArmState, s = { witnessRegs with mem := witnessMem H block } :=
    ⟨_, rfl⟩
  have hr : ∀ f, r f s0 = r f witnessRegs := by
    intro f; subst hs0; cases f <;> with_unfolding_all rfl
  have hmem : ∀ n a, read_mem_bytes n a s0 = Memory.read_bytes n a (witnessMem H block) := by
    intro n a
    subst hs0
    simp only [memory_rules]
  have x0 : r (.GPR 0) s0 = 0x30000#64 := (hr _).trans (by with_unfolding_all decide)
  have x1 : r (.GPR 1) s0 = 0x40000#64 := (hr _).trans (by with_unfolding_all decide)
  have sp : r (.GPR 31) s0 = 0x50000#64 := (hr _).trans (by with_unfolding_all decide)
  have x30 : r (.GPR 30) s0 = 0x100000#64 := (hr _).trans (by with_unfolding_all decide)
  refine ⟨s0, ⟨⟨?pc, ?program, ?sp, ?err⟩, ?rodata, ?sep⟩, x0, x1, sp, x30, ?state, ?block⟩
  case pc => exact (hr .PC).trans (by with_unfolding_all decide)
  case program => subst hs0; simp [witnessRegs, entryState, state_simp_rules, set_program]
  case sp =>
    have sp' : r (.GPR 31#5) s0 = 0x50000#64 := sp
    simp only [CheckSPAlignment, Aligned, read_gpr, sp']
    decide
  case err => exact (hr .ERR).trans (by with_unfolding_all decide)
  case rodata =>
    intro i hi
    simp only [rodata_size] at hi
    rw [hmem, Memory.read_bytes_one_eq]
    show witnessMem H block (rodata_base + BitVec.ofNat 64 i) = _
    have h0 : ¬ (rodata_base + BitVec.ofNat 64 i - 0x30000#64).toNat < 32 := by
      simp only [rodata_base]; bv_omega
    have h1 : ¬ (rodata_base + BitVec.ofNat 64 i - 0x40000#64).toNat < 64 := by
      simp only [rodata_base]; bv_omega
    have h2 : rodata_base + BitVec.ofNat 64 i - rodata_base = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have h3 : (BitVec.ofNat 64 i).toNat = i := by
      simp only [BitVec.toNat_ofNat]
      omega
    simp only [witnessMem, rodataMem, h0, h1, h2, h3, rodata_size, hi, ↓reduceIte, ↓reduceDIte]
  case sep =>
    simp only [x0, x1, sp, Memory.Region.pairwiseSeparate]
    simp [Memory.Region.separate, mem_separate'.iff_omega, text_base, text_size, rodata_base,
      rodata_size]
  case block =>
    intro j
    rw [x1, hmem, Memory.read_bytes_one_eq]
    show witnessMem H block (0x40000#64 + BitVec.ofNat 64 j) = _
    have h0 : ¬ (0x40000#64 + BitVec.ofNat 64 j - 0x30000#64).toNat < 32 := by
      have := j.isLt; bv_omega
    have h1 : (0x40000#64 + BitVec.ofNat 64 j - 0x40000#64).toNat = j.val := by
      have := j.isLt; bv_omega
    have h2 : (0x40000#64 + BitVec.ofNat 64 j - 0x40000#64).toNat < 64 := by
      rw [h1]; exact j.isLt
    simp only [witnessMem, h0, h2, ↓reduceIte, ↓reduceDIte]
    exact congrArg block (Fin.ext h1)
  case state =>
    simp only [x0, state_at, hmem, read_bytes_4, Memory.read, read_store, witnessMem,
      BitVec.reduceAdd, BitVec.reduceSub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, hashWord,
      Hash256.wordToBytes_roundtrip]

end SimplicityBin.SHA256

