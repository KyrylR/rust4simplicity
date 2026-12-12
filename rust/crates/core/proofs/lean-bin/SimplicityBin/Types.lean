import SimplicityBin.Sha256CompressLemmas
import SimplicityBin.ByteMem
import SimplicityBin.Abi
import SimplicityCore.Spec.Ty

/-! # The type-arena exports of `bin-abi`

`r4s_ty_bit_width`, `r4s_ty_pad_left` and `r4s_ty_pad_right` run
`simplicity_core::types::{ty_bit_width, ty_pad_left, ty_pad_right}` on `tys[..tys_len]` of
16-byte `TyEntry { tag, left, right, bit_width }`. Every ok and error path is stepped directly
with the generated `stepi_eq_0x…` theorems and has a `_pre_satisfiable` witness. -/

namespace SimplicityBin.Types

open BitVec Simplicity SimplicityBin.Program.Sha256

attribute [-state_simp_rules] read_mem_bytes_of_write_mem_bytes_same
  Memory.read_bytes_write_bytes_same
attribute [-memory_rules] read_mem_bytes_of_write_mem_bytes_same
attribute [local state_simp_rules] read_mem_bytes_write_mem_bytes_self

/-! ## Flags of `cmp` and `subs` -/

theorem awc64_c (x z : BitVec 64) :
    (AddWithCarry x z 1#1).snd.c = if 2 ^ 64 ≤ x.toNat + z.toNat + 1 then 1#1 else 0#1 := awc_c x z 1#1

theorem awc64_z (x z : BitVec 64) :
    (AddWithCarry x z 1#1).snd.z = if (x.toNat + z.toNat + 1) % 2 ^ 64 = 0 then 1#1 else 0#1 := awc_z x z 1#1

theorem awc32_c (x z : BitVec 32) :
    (AddWithCarry x z 1#1).snd.c = if 2 ^ 32 ≤ x.toNat + z.toNat + 1 then 1#1 else 0#1 := awc_c x z 1#1

theorem awc32_z (x z : BitVec 32) :
    (AddWithCarry x z 1#1).snd.z = if (x.toNat + z.toNat + 1) % 2 ^ 32 = 0 then 1#1 else 0#1 := awc_z x z 1#1

theorem cmp_hi (x y : BitVec 64) :
    ((AddWithCarry x (~~~y) 1#1).snd.c = 1#1 ∧ (AddWithCarry x (~~~y) 1#1).snd.z = 0#1) ↔
      y.toNat < x.toNat := by
  have hx := x.isLt; have hy := y.isLt
  rw [awc64_c, awc64_z, BitVec.toNat_not]; simp only [Nat.reducePow] at hx hy ⊢
  constructor
  · rintro ⟨hc, hz⟩
    split at hc <;> split at hz <;> first | omega | exact absurd hc (by decide) | exact absurd hz (by decide)
  · intro h; refine ⟨?_, ?_⟩ <;> split <;> first | rfl | omega

theorem cmp_imm_hi (v z : BitVec 32) (c : Nat) (hz : z.toNat + c + 1 = 2 ^ 32) :
    ((AddWithCarry v z 1#1).snd.c = 1#1 ∧ (AddWithCarry v z 1#1).snd.z = 0#1) ↔ c < v.toNat := by
  have hv := v.isLt
  rw [awc32_c, awc32_z]; simp only [Nat.reducePow] at hv hz ⊢
  constructor
  · rintro ⟨hc, hz'⟩
    split at hc <;> split at hz' <;> first | omega | exact absurd hc (by decide) | exact absurd hz' (by decide)
  · intro h; refine ⟨?_, ?_⟩ <;> split <;> first | rfl | omega

theorem cmp_imm_eq (v z : BitVec 32) (c : Nat) (hz : z.toNat + c + 1 = 2 ^ 32) :
    (AddWithCarry v z 1#1).snd.z = 1#1 ↔ v.toNat = c := by
  have hv := v.isLt
  rw [awc32_z]; simp only [Nat.reducePow] at hv hz ⊢
  constructor
  · intro h; split at h <;> first | omega | exact absurd h (by decide)
  · intro h; split <;> first | rfl | omega

theorem subs_c (a b : BitVec 32) : (AddWithCarry a (~~~b) 1#1).snd.c = 1#1 ↔ b.toNat ≤ a.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [awc32_c, BitVec.toNat_not]; simp only [Nat.reducePow] at ha hb ⊢
  constructor
  · intro h; split at h <;> first | omega | exact absurd h (by decide)
  · intro h; split <;> first | rfl | omega

/-! ## Moves, shifts and the packed `Result` -/

theorem sw32_sw64 (v : BitVec 32) : setWidth 32 (setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, Nat.reducePow]; omega

theorem toNat_sw64 (v : BitVec 32) : (setWidth 64 v).toNat = v.toNat := by
  have := v.isLt; simp only [BitVec.toNat_setWidth, Nat.reducePow] at this ⊢; omega

theorem sw64_lsl4 (v : BitVec 32) : setWidth 64 v <<< 4 = BitVec.ofNat 64 (16 * v.toNat) := by
  have := v.isLt; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reducePow] at this ⊢; omega

theorem mask_hi32 : (18446744069414584320#64) = allOnes 64 <<< 32 := by decide +kernel
theorem mask_all : (18446744073709551615#64) = allOnes 64 := by decide +kernel
theorem mask_lo32 : (4294967295#64) = allOnes 64 >>> 32 := by decide +kernel

private theorem ok_tag (v : BitVec 32) :
    setWidth 1 (rotateRight (setWidth 64 v) 32 &&& 18446744069414584320#64 &&&
      18446744073709551615#64) = 0#1 := by
  rw [mask_hi32, mask_all]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst this; simp

private theorem ok_val (v : BitVec 32) :
    setWidth 32 (rotateRight (rotateRight (setWidth 64 v) 32 &&& 18446744069414584320#64 &&&
      18446744073709551615#64) 32 &&& 18446744073709551615#64 &&& 4294967295#64) = v := by
  rw [mask_hi32, mask_all, mask_lo32]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_setWidth, getLsbD_and, getLsbD_rotateRight, getLsbD_shiftLeft,
    getLsbD_ushiftRight, getLsbD_allOnes]
  simp only [Nat.reduceMod, Nat.reduceSub, show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega,
    show 32 + i - 32 = i by omega, show i < 64 by omega, hi, decide_true, decide_false,
    Bool.true_and, Bool.and_true, Bool.not_false, ite_true, ite_false]

private theorem oob_code : setWidth 64 ((setWidth 32 (257#64)).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 1#64 := by decide +kernel
private theorem invalid_tag_code : setWidth 64 ((setWidth 32 (513#64)).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 2#64 := by decide +kernel
private theorem invalid_child_code : setWidth 64 ((setWidth 32 (769#64)).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 3#64 := by decide +kernel
private theorem not_sum_code : setWidth 64 ((setWidth 32 (1281#64)).rotateRight 8) &&& 4278190335#64 &&& 255#64 = 5#64 := by decide +kernel

theorem sub16 (x : BitVec 64) : x - 16#64 = x + 18446744073709551600#64 := by rw [BitVec.sub_eq_add_neg]; rfl
theorem sp_restore (x : BitVec 64) : x + 18446744073709551600#64 + 16#64 = x := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]

private theorem csel_sub (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (if decide ((BitVec.ofNat 32 y).toNat ≤ (BitVec.ofNat 32 x).toNat) = false then 0#32
      else BitVec.ofNat 32 x - BitVec.ofNat 32 y).toNat = x - y := by
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  split <;> rename_i h
  · simp only [decide_eq_false_iff_not, Nat.not_le] at h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega
  · simp only [decide_eq_false_iff_not, Decidable.not_not] at h
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; exact h)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-! ## The arena and contracts -/

def entryAddr (tys : BitVec 64) (i : Nat) : BitVec 64 := tys + BitVec.ofNat 64 (16 * i)
def tyTag (tys : BitVec 64) (i : Nat) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (entryAddr tys i) s
def tyLeft (tys : BitVec 64) (i : Nat) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (entryAddr tys i + 4#64) s
def tyRight (tys : BitVec 64) (i : Nat) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (entryAddr tys i + 8#64) s
def tyWidth (tys : BitVec 64) (i : Nat) (s : ArmState) : BitVec 32 := read_mem_bytes 4 (entryAddr tys i + 12#64) s

def TyAt (tys : BitVec 64) (len : Nat) (s : ArmState) : Nat → Ty → Prop
  | i, .unit => i < len ∧ tyTag tys i s = 0#32 ∧ tyWidth tys i s = 0#32
  | i, .sum A B => i < len ∧ tyTag tys i s = 1#32 ∧ (Ty.sum A B).bitSize < 2 ^ 32 ∧
      tyWidth tys i s = BitVec.ofNat 32 (Ty.sum A B).bitSize ∧
      TyAt tys len s (tyLeft tys i s).toNat A ∧ TyAt tys len s (tyRight tys i s).toNat B
  | i, .prod A B => i < len ∧ tyTag tys i s = 2#32 ∧ (Ty.prod A B).bitSize < 2 ^ 32 ∧
      tyWidth tys i s = BitVec.ofNat 32 (Ty.prod A B).bitSize ∧
      TyAt tys len s (tyLeft tys i s).toNat A ∧ TyAt tys len s (tyRight tys i s).toNat B

theorem TyAt.lt {tys : BitVec 64} {len : Nat} {s : ArmState} {i : Nat} : ∀ {A : Ty}, TyAt tys len s i A → i < len
  | .unit, h | .sum _ _, h | .prod _ _, h => h.1

theorem TyAt.tag_le {tys : BitVec 64} {len : Nat} {s : ArmState} {i : Nat} : ∀ {A : Ty}, TyAt tys len s i A → (tyTag tys i s).toNat ≤ 2
  | .unit, h | .sum _ _, h | .prod _ _, h => by rw [h.2.1]; decide

theorem TyAt.bitSize_lt {tys : BitVec 64} {len : Nat} {s : ArmState} {i : Nat} : ∀ {A : Ty}, TyAt tys len s i A → A.bitSize < 2 ^ 32
  | .unit, _ => by simp only [Ty.bitSize]; decide
  | .sum _ _, h | .prod _ _, h => h.2.2.1

theorem TyAt.width {tys : BitVec 64} {len : Nat} {s : ArmState} {i : Nat} : ∀ {A : Ty}, TyAt tys len s i A → tyWidth tys i s = BitVec.ofNat 32 A.bitSize
  | .unit, h => h.2.2
  | .sum _ _, h | .prod _ _, h => h.2.2.2.1

theorem field_sep {tys F : BitVec 64} {len i : Nat} (h : mem_separate' tys (16 * len) F 16)
    (hi : i < len) (c : Nat) (hc : c ≤ 12) :
    mem_separate' (tys + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 c) 4 F 16 := by sep_omega h

theorem entry_sep {tys F : BitVec 64} {len i : Nat} (h : mem_separate' tys (16 * len) F 16)
    (hi : i < len) : mem_separate' (tys + BitVec.ofNat 64 (16 * i)) 4 F 16 := by sep_omega h

structure TyPre (entry : BitVec 64) (frame : List Memory.Region) (s : ArmState) : Prop
    extends Entry text_program entry s where
  writes : Memory.Region.pairwiseSeparate ((r (.GPR 4#5) s, 4) :: frame)

structure TyPost (s0 sf : ArmState) : Prop where
  err : read_err sf = .None
  pc : read_pc sf = r (.GPR 30#5) s0
  program : sf.program = text_program
  sp_aligned : CheckSPAlignment sf
  regs : REGS_UNCHANGED_EXCEPT [.GPR 0#5, .GPR 8#5, .GPR 9#5, .FLAG .N, .FLAG .Z, .FLAG .C,
    .FLAG .V, .PC] (sf, s0)

/-! ## Step and exit macros -/

set_option hygiene false in
local macro "step_bw" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    text_program.stepi_eq_0x10a3c, text_program.stepi_eq_0x10a40, text_program.stepi_eq_0x10a44,
    text_program.stepi_eq_0x10a48, text_program.stepi_eq_0x10a4c, text_program.stepi_eq_0x10a50,
    text_program.stepi_eq_0x10a54, text_program.stepi_eq_0x10a58, text_program.stepi_eq_0x10a5c,
    text_program.stepi_eq_0x10a60, text_program.stepi_eq_0x10a64, text_program.stepi_eq_0x10a68,
    text_program.stepi_eq_0x10a6c, text_program.stepi_eq_0x10a70, text_program.stepi_eq_0x10a74,
    text_program.stepi_eq_0x10a78, text_program.stepi_eq_0x10a7c,
    state_simp_rules, cmp_hi, cmp_imm_hi _ 4294967293#32 2 (by decide), sw32_sw64, toNat_sw64,
    sw64_lsl4, decide_false, decide_true, ↓reduceIte, $ls,*] at h_run
  subst h_run))

set_option hygiene false in
local macro "step_pad_l" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    text_program.stepi_eq_0x10a80, text_program.stepi_eq_0x10a84, text_program.stepi_eq_0x10a88,
    text_program.stepi_eq_0x10a8c, text_program.stepi_eq_0x10a90, text_program.stepi_eq_0x10a94,
    text_program.stepi_eq_0x10a98, text_program.stepi_eq_0x10a9c, text_program.stepi_eq_0x10aa0,
    text_program.stepi_eq_0x10aa4, text_program.stepi_eq_0x10aa8, text_program.stepi_eq_0x10aac,
    text_program.stepi_eq_0x10ab0, text_program.stepi_eq_0x10ae8, text_program.stepi_eq_0x10aec,
    text_program.stepi_eq_0x10af0, text_program.stepi_eq_0x10af4, text_program.stepi_eq_0x10af8,
    text_program.stepi_eq_0x10afc, text_program.stepi_eq_0x10b00, text_program.stepi_eq_0x10b04,
    text_program.stepi_eq_0x10b08, text_program.stepi_eq_0x10b0c, text_program.stepi_eq_0x10b10,
    text_program.stepi_eq_0x10b14, text_program.stepi_eq_0x10b18, text_program.stepi_eq_0x10b1c,
    text_program.stepi_eq_0x10b20, text_program.stepi_eq_0x10b24, text_program.stepi_eq_0x10b28,
    text_program.stepi_eq_0x10b2c, text_program.stepi_eq_0x10b30, text_program.stepi_eq_0x10b34,
    text_program.stepi_eq_0x10b38, text_program.stepi_eq_0x10b3c, text_program.stepi_eq_0x10b40,
    text_program.stepi_eq_0x10b44, text_program.stepi_eq_0x10b48, text_program.stepi_eq_0x10b4c,
    text_program.stepi_eq_0x10b50, text_program.stepi_eq_0x10b54, text_program.stepi_eq_0x10b58,
    text_program.stepi_eq_0x10b5c, text_program.stepi_eq_0x10b60, text_program.stepi_eq_0x10b64,
    text_program.stepi_eq_0x10b68, text_program.stepi_eq_0x10b6c, text_program.stepi_eq_0x10b70,
    text_program.stepi_eq_0x10b74,
    state_simp_rules, cmp_hi, cmp_imm_hi _ 4294967293#32 2 (by decide),
    cmp_imm_eq _ 4294967294#32 1 (by decide), subs_c, sw32_sw64, toNat_sw64, sw64_lsl4,
    BitVec.not_not, ok_tag, ok_val, oob_code, invalid_tag_code, invalid_child_code, not_sum_code,
    extractLsb'_append_lo64, extractLsb'_append_hi64, CheckSPAlignment_w_different_eq,
    CheckSPAlignment_write_mem_bytes_eq, CheckSPAlignment_of_w_sp, hsp, hal,
    decide_false, decide_true, ↓reduceIte, $ls,*] at h_run
  subst h_run))

set_option hygiene false in
local macro "step_pad_r" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (config := {maxSteps := 10000000, decide := true})
    (disch := simp (config := {decide := true}) only [state_simp_rules, hprog, hpc, herr]) only
    [run_opener_general, run_opener_zero,
    text_program.stepi_eq_0x10ab4, text_program.stepi_eq_0x10ab8, text_program.stepi_eq_0x10abc,
    text_program.stepi_eq_0x10ac0, text_program.stepi_eq_0x10ac4, text_program.stepi_eq_0x10ac8,
    text_program.stepi_eq_0x10acc, text_program.stepi_eq_0x10ad0, text_program.stepi_eq_0x10ad4,
    text_program.stepi_eq_0x10ad8, text_program.stepi_eq_0x10adc, text_program.stepi_eq_0x10ae0,
    text_program.stepi_eq_0x10ae4, text_program.stepi_eq_0x10b78, text_program.stepi_eq_0x10b7c,
    text_program.stepi_eq_0x10b80, text_program.stepi_eq_0x10b84, text_program.stepi_eq_0x10b88,
    text_program.stepi_eq_0x10b8c, text_program.stepi_eq_0x10b90, text_program.stepi_eq_0x10b94,
    text_program.stepi_eq_0x10b98, text_program.stepi_eq_0x10b9c, text_program.stepi_eq_0x10ba0,
    text_program.stepi_eq_0x10ba4, text_program.stepi_eq_0x10ba8, text_program.stepi_eq_0x10bac,
    text_program.stepi_eq_0x10bb0, text_program.stepi_eq_0x10bb4, text_program.stepi_eq_0x10bb8,
    text_program.stepi_eq_0x10bbc, text_program.stepi_eq_0x10bc0, text_program.stepi_eq_0x10bc4,
    text_program.stepi_eq_0x10bc8, text_program.stepi_eq_0x10bcc, text_program.stepi_eq_0x10bd0,
    text_program.stepi_eq_0x10bd4, text_program.stepi_eq_0x10bd8, text_program.stepi_eq_0x10bdc,
    text_program.stepi_eq_0x10be0, text_program.stepi_eq_0x10be4, text_program.stepi_eq_0x10be8,
    text_program.stepi_eq_0x10bec, text_program.stepi_eq_0x10bf0, text_program.stepi_eq_0x10bf4,
    text_program.stepi_eq_0x10bf8, text_program.stepi_eq_0x10bfc, text_program.stepi_eq_0x10c00,
    text_program.stepi_eq_0x10c04,
    state_simp_rules, cmp_hi, cmp_imm_hi _ 4294967293#32 2 (by decide),
    cmp_imm_eq _ 4294967294#32 1 (by decide), subs_c, sw32_sw64, toNat_sw64, sw64_lsl4,
    BitVec.not_not, ok_tag, ok_val, oob_code, invalid_tag_code, invalid_child_code, not_sum_code,
    extractLsb'_append_lo64, extractLsb'_append_hi64, CheckSPAlignment_w_different_eq,
    CheckSPAlignment_write_mem_bytes_eq, CheckSPAlignment_of_w_sp, hsp, hal,
    decide_false, decide_true, ↓reduceIte, $ls,*] at h_run
  subst h_run))

set_option hygiene false in
local macro "ty_bw_err_exit" : tactic => `(tactic| (
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  rotate_left 4
  · close_w_regs
  rotate_left 1
  · intro n a; simp only [read_mem_bytes_of_w]
  all_goals simp (config := {decide := true}) only [state_simp_rules, hsp, herr, hprog,
    CheckSPAlignment_w_different_eq]))

set_option hygiene false in
local macro "ty_pad_regs" : tactic => `(tactic| (
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hf
  obtain ⟨h0, h8, h9, hN, hZ, hC, hV, hPC⟩ := hf
  by_cases h31 : f = .GPR 31#5
  · subst h31; simp (config := {decide := true}) only [state_simp_rules, hsp']
  by_cases h19 : f = .GPR 19#5
  · subst h19; simp (config := {decide := true}) only [state_simp_rules]
  by_cases h30 : f = .GPR 30#5
  · subst h30; simp (config := {decide := true}) only [state_simp_rules]
  simp only [state_simp_rules, ne_eq, h0, h8, h9, hN, hZ, hC, hV, hPC, h19, h30, h31,
    not_false_eq_true]))

set_option hygiene false in
local macro "ty_pad_setup" e:Lean.Parser.Tactic.simpLemma : tactic => `(tactic| (
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, hw⟩ := h_pre
  simp only [read_pc, read_err, $e] at hpc herr
  have hout : mem_separate' (r (.GPR 4#5) s0) 4 (r (.GPR 31#5) s0 - 16#64) 16 := hw.get 0 1
  rw [sub16] at hout
  have hal : Aligned (r (.GPR 31#5) s0 + 18446744073709551600#64) 4 := sp_aligned_add hsp _ (by decide)
  have hsp' : r (.GPR 31#5) s0 + 18446744073709551600#64 + 16#64 = r (.GPR 31#5) s0 := sp_restore _))

set_option hygiene false in
local macro "ty_pad_err_exit" : tactic => `(tactic| (
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  rotate_left 3
  · exact CheckSPAlignment_of_r_sp_eq (by simp (config := {decide := true}) only [state_simp_rules, hsp']) hsp
  · ty_pad_regs
  rotate_left 1
  · simp only [read_mem_bytes_of_w, rd_wr_sep hout]
  · intro n a hsep
    have h2 : mem_separate' a n (r (.GPR 31#5) s0 - 16#64) 16 := hsep.get 0 1
    rw [sub16] at h2; simp only [read_mem_bytes_of_w, rd_wr_sep h2]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr, hprog]))

set_option hygiene false in
local macro "ty_pad_ok_exit" tac:tactic : tactic => `(tactic| (
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  rotate_left 3
  · exact CheckSPAlignment_of_r_sp_eq (by simp (config := {decide := true}) only [state_simp_rules, hsp']) hsp
  · ty_pad_regs
  rotate_left 1
  · simp (config := {decide := true}) only [state_simp_rules]; $tac
  · intro n a hsep
    have h1 : mem_separate' a n (r (.GPR 4#5) s0) 4 := hsep.get 0 1
    have h2 : mem_separate' a n (r (.GPR 31#5) s0 - 16#64) 16 := hsep.get 0 2
    rw [sub16] at h2; simp only [read_mem_bytes_of_w, rd_wr_sep h1, rd_wr_sep h2]
  all_goals simp (config := {decide := true}) only [state_simp_rules, herr, hprog]))

/-! ## `r4s_ty_bit_width` -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_bit_width_ok (s0 sf : ArmState) (A : Ty) (h_pre : TyPre entry_r4s_ty_bit_width [] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_ty : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (w32 3#5 s0).toNat A)
    (h_run : sf = run 15 s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 0#64 ∧
    (read_mem_bytes 4 (r (.GPR 4#5) s0) sf).toNat = A.bitSize ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 4#5) s0, 4)] (sf, s0) := by
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, -⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_ty_bit_width] at hpc herr
  have hlt := h_ty.lt; have htag' := Nat.not_lt.mpr h_ty.tag_le
  have hwid := h_ty.width; have hbs := h_ty.bitSize_lt
  simp only [w32, tyTag, tyWidth, entryAddr] at hlt htag' hwid
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  step_bw [hlen, hlt, htag', hwid]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  rotate_left 4
  · close_w_regs
  rotate_left 1
  · simp (config := {decide := true}) only [state_simp_rules, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs]
  · intro n a hsep; have h : mem_separate' a n (r (.GPR 4#5) s0) 4 := hsep.get 0 1
    simp only [read_mem_bytes_of_w, rd_wr_sep h]
  all_goals simp (config := {decide := true}) only [state_simp_rules, hsp, herr, hprog,
    CheckSPAlignment_w_different_eq, CheckSPAlignment_write_mem_bytes_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_bit_width_oob (s0 sf : ArmState) (h_pre : TyPre entry_r4s_ty_bit_width [] s0)
    (h_oob : (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat ∨
      (r (.GPR 2#5) s0).toNat ≤ (w32 3#5 s0).toNat)
    (h_run : sf = run (if (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat then 5 else 8) s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 1#64 ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, -⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_ty_bit_width] at hpc herr
  by_cases h1 : (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat
  · simp only [h1, ite_true] at h_run; step_bw [h1]; ty_bw_err_exit
  · have h2 : ¬ (setWidth 32 (r (.GPR 3#5) s0)).toNat < (r (.GPR 2#5) s0).toNat := by
      simp only [w32] at h_oob; omega
    simp only [h1, ite_false] at h_run; step_bw [h1, h2]; ty_bw_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_bit_width_invalid_tag (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_bit_width [] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_idx : (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat)
    (h_tag : 2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat)
    (h_run : sf = run 13 s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 2#64 ∧
    ∀ n a, read_mem_bytes n a sf = read_mem_bytes n a s0 := by
  obtain ⟨⟨hpc, hprog, hsp, herr⟩, -⟩ := h_pre
  simp only [read_pc, read_err, entry_r4s_ty_bit_width] at hpc herr
  simp only [w32, tyTag, entryAddr] at h_idx h_tag
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  step_bw [hlen, h_idx, h_tag]; ty_bw_err_exit

/-! ## `r4s_ty_pad_left` and `r4s_ty_pad_right` -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_left_ok (s0 sf : ArmState) (A B : Ty)
    (h_pre : TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_arena : mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat)
      (r (.GPR 31#5) s0 - 16#64) 16)
    (h_ty : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (w32 3#5 s0).toNat (.sum A B))
    (h_run : sf = run 37 s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 0#64 ∧
    (read_mem_bytes 4 (r (.GPR 4#5) s0) sf).toNat = Ty.padL A B ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 4#5) s0, 4), (r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_left; rw [sub16] at h_arena
  obtain ⟨hlt, htag, -, -, hA, hB⟩ := h_ty
  have hlA := hA.lt; have hlB := hB.lt; have hwA := hA.width; have hwB := hB.width
  have hbA := hA.bitSize_lt; have hbB := hB.bitSize_lt
  generalize hl : tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = lv at hlA hwA
  generalize hr : tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = rv at hlB hwB
  simp only [w32, tyTag, tyLeft, tyRight, tyWidth, entryAddr] at hlt htag hl hr hwA hwB
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have sT := entry_sep h_arena hlt; have sL := field_sep h_arena hlt 4 (by decide)
  have sR := field_sep h_arena hlt 8 (by decide); have sA := field_sep h_arena hlA 12 (by decide)
  have sB := field_sep h_arena hlB 12 (by decide); have sO := hout.symm
  step_pad_l [rd_wr_sep sT, rd_wr_sep sL, rd_wr_sep sR, rd_wr_sep sA, rd_wr_sep sB, rd_wr_sep sO,
    hlen, hlt, htag, hl, hr, hlA, hlB, hwA, hwB]
  ty_pad_ok_exit (rw [csel_sub _ _ hbB hbA, Ty.padL]; omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_left_oob (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_oob : (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat ∨
      (r (.GPR 2#5) s0).toNat ≤ (w32 3#5 s0).toNat)
    (h_run : sf = run (if (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat then 13 else 16) s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 1#64 ∧
    read_mem_bytes 4 (r (.GPR 4#5) s0) sf = read_mem_bytes 4 (r (.GPR 4#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_left
  by_cases h1 : (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat
  · simp only [h1, ite_true] at h_run; step_pad_l [h1]; ty_pad_err_exit
  · have h2 : ¬ (setWidth 32 (r (.GPR 3#5) s0)).toNat < (r (.GPR 2#5) s0).toNat := by
      simp only [w32] at h_oob; omega
    simp only [h1, ite_false] at h_run; step_pad_l [h1, h2]; ty_pad_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_left_invalid_tag (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_arena : mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat)
      (r (.GPR 31#5) s0 - 16#64) 16)
    (h_idx : (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat)
    (h_tag : 2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat)
    (h_run : sf = run 21 s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 2#64 ∧
    read_mem_bytes 4 (r (.GPR 4#5) s0) sf = read_mem_bytes 4 (r (.GPR 4#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_left; rw [sub16] at h_arena
  simp only [w32, tyTag, entryAddr] at h_idx h_tag
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have sT := entry_sep h_arena h_idx
  step_pad_l [hlen, h_idx, rd_wr_sep sT, h_tag]; ty_pad_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_left_not_sum (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_arena : mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat)
      (r (.GPR 31#5) s0 - 16#64) 16)
    (h_idx : (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat)
    (h_tag : tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 0#32 ∨
      tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 2#32)
    (h_run : sf = run 23 s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 5#64 ∧
    read_mem_bytes 4 (r (.GPR 4#5) s0) sf = read_mem_bytes 4 (r (.GPR 4#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_left; rw [sub16] at h_arena
  have ht2 : ¬ 2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat := by rcases h_tag with h | h <;> rw [h] <;> decide
  have ht1 : ¬ (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = 1 := by rcases h_tag with h | h <;> rw [h] <;> decide
  simp only [w32, tyTag, entryAddr] at h_idx ht1 ht2
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have sT := entry_sep h_arena h_idx
  step_pad_l [hlen, h_idx, rd_wr_sep sT, ht1, ht2]; ty_pad_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_left_invalid_child (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_arena : mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat)
      (r (.GPR 31#5) s0 - 16#64) 16)
    (h_idx : (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat)
    (h_tag : tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 1#32)
    (h_child : (r (.GPR 2#5) s0).toNat ≤ (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∨
      (r (.GPR 2#5) s0).toNat ≤ (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat)
    (h_run : sf = run (if (r (.GPR 2#5) s0).toNat ≤
      (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat then 26 else 29) s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 3#64 ∧
    read_mem_bytes 4 (r (.GPR 4#5) s0) sf = read_mem_bytes 4 (r (.GPR 4#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_left; rw [sub16] at h_arena
  generalize hl : tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = lv at h_child h_run
  generalize hr : tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = rv at h_child
  simp only [w32, tyTag, tyLeft, tyRight, entryAddr] at h_idx h_tag hl hr
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have sT := entry_sep h_arena h_idx; have sL := field_sep h_arena h_idx 4 (by decide)
  by_cases hcl : (r (.GPR 2#5) s0).toNat ≤ lv.toNat
  · have hl' : ¬ lv.toNat < (r (.GPR 2#5) s0).toNat := by omega
    simp only [hcl, ite_true] at h_run
    step_pad_l [hlen, h_idx, rd_wr_sep sT, rd_wr_sep sL, h_tag, hl, hl']; ty_pad_err_exit
  · have hl' : lv.toNat < (r (.GPR 2#5) s0).toNat := by omega
    have hr' : ¬ rv.toNat < (r (.GPR 2#5) s0).toNat := by omega
    have sR := field_sep h_arena h_idx 8 (by decide)
    simp only [hcl, ite_false] at h_run
    step_pad_l [hlen, h_idx, rd_wr_sep sT, rd_wr_sep sL, rd_wr_sep sR, h_tag, hl, hr, hl', hr']
    ty_pad_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_right_ok (s0 sf : ArmState) (A B : Ty)
    (h_pre : TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_arena : mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat)
      (r (.GPR 31#5) s0 - 16#64) 16)
    (h_ty : TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (w32 3#5 s0).toNat (.sum A B))
    (h_run : sf = run 37 s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 0#64 ∧
    (read_mem_bytes 4 (r (.GPR 4#5) s0) sf).toNat = Ty.padR A B ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 4#5) s0, 4), (r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_right; rw [sub16] at h_arena
  obtain ⟨hlt, htag, -, -, hA, hB⟩ := h_ty
  have hlA := hA.lt; have hlB := hB.lt; have hwA := hA.width; have hwB := hB.width
  have hbA := hA.bitSize_lt; have hbB := hB.bitSize_lt
  generalize hl : tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = lv at hlA hwA
  generalize hr : tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = rv at hlB hwB
  simp only [w32, tyTag, tyLeft, tyRight, tyWidth, entryAddr] at hlt htag hl hr hwA hwB
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have sT := entry_sep h_arena hlt; have sL := field_sep h_arena hlt 4 (by decide)
  have sR := field_sep h_arena hlt 8 (by decide); have sA := field_sep h_arena hlA 12 (by decide)
  have sB := field_sep h_arena hlB 12 (by decide); have sO := hout.symm
  step_pad_r [rd_wr_sep sT, rd_wr_sep sL, rd_wr_sep sR, rd_wr_sep sA, rd_wr_sep sB, rd_wr_sep sO,
    hlen, hlt, htag, hl, hr, hlA, hlB, hwA, hwB]
  ty_pad_ok_exit (rw [csel_sub _ _ hbA hbB, Ty.padR]; omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_right_oob (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_oob : (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat ∨
      (r (.GPR 2#5) s0).toNat ≤ (w32 3#5 s0).toNat)
    (h_run : sf = run (if (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat then 13 else 16) s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 1#64 ∧
    read_mem_bytes 4 (r (.GPR 4#5) s0) sf = read_mem_bytes 4 (r (.GPR 4#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_right
  by_cases h1 : (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat
  · simp only [h1, ite_true] at h_run; step_pad_r [h1]; ty_pad_err_exit
  · have h2 : ¬ (setWidth 32 (r (.GPR 3#5) s0)).toNat < (r (.GPR 2#5) s0).toNat := by
      simp only [w32] at h_oob; omega
    simp only [h1, ite_false] at h_run; step_pad_r [h1, h2]; ty_pad_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_right_invalid_tag (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_arena : mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat)
      (r (.GPR 31#5) s0 - 16#64) 16)
    (h_idx : (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat)
    (h_tag : 2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat)
    (h_run : sf = run 21 s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 2#64 ∧
    read_mem_bytes 4 (r (.GPR 4#5) s0) sf = read_mem_bytes 4 (r (.GPR 4#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_right; rw [sub16] at h_arena
  simp only [w32, tyTag, entryAddr] at h_idx h_tag
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have sT := entry_sep h_arena h_idx
  step_pad_r [hlen, h_idx, rd_wr_sep sT, h_tag]; ty_pad_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_right_not_sum (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_arena : mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat)
      (r (.GPR 31#5) s0 - 16#64) 16)
    (h_idx : (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat)
    (h_tag : tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 0#32 ∨
      tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 2#32)
    (h_run : sf = run 23 s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 5#64 ∧
    read_mem_bytes 4 (r (.GPR 4#5) s0) sf = read_mem_bytes 4 (r (.GPR 4#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_right; rw [sub16] at h_arena
  have ht2 : ¬ 2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat := by rcases h_tag with h | h <;> rw [h] <;> decide
  have ht1 : ¬ (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = 1 := by rcases h_tag with h | h <;> rw [h] <;> decide
  simp only [w32, tyTag, entryAddr] at h_idx ht1 ht2
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have sT := entry_sep h_arena h_idx
  step_pad_r [hlen, h_idx, rd_wr_sep sT, ht1, ht2]; ty_pad_err_exit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4s_ty_pad_right_invalid_child (s0 sf : ArmState)
    (h_pre : TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0)
    (h_len : (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat)
    (h_arena : mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat)
      (r (.GPR 31#5) s0 - 16#64) 16)
    (h_idx : (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat)
    (h_tag : tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 1#32)
    (h_child : (r (.GPR 2#5) s0).toNat ≤ (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∨
      (r (.GPR 2#5) s0).toNat ≤ (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat)
    (h_run : sf = run (if (r (.GPR 2#5) s0).toNat ≤
      (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat then 26 else 29) s0) :
    TyPost s0 sf ∧ r (.GPR 0#5) sf = 3#64 ∧
    read_mem_bytes 4 (r (.GPR 4#5) s0) sf = read_mem_bytes 4 (r (.GPR 4#5) s0) s0 ∧
    MEM_UNCHANGED_EXCEPT [(r (.GPR 31#5) s0 - 16#64, 16)] (sf, s0) := by
  ty_pad_setup entry_r4s_ty_pad_right; rw [sub16] at h_arena
  generalize hl : tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = lv at h_child h_run
  generalize hr : tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = rv at h_child
  simp only [w32, tyTag, tyLeft, tyRight, entryAddr] at h_idx h_tag hl hr
  have hlen : ¬ (r (.GPR 1#5) s0).toNat < (r (.GPR 2#5) s0).toNat := by omega
  have sT := entry_sep h_arena h_idx; have sL := field_sep h_arena h_idx 4 (by decide)
  by_cases hcl : (r (.GPR 2#5) s0).toNat ≤ lv.toNat
  · have hl' : ¬ lv.toNat < (r (.GPR 2#5) s0).toNat := by omega
    simp only [hcl, ite_true] at h_run
    step_pad_r [hlen, h_idx, rd_wr_sep sT, rd_wr_sep sL, h_tag, hl, hl']; ty_pad_err_exit
  · have hl' : lv.toNat < (r (.GPR 2#5) s0).toNat := by omega
    have hr' : ¬ rv.toNat < (r (.GPR 2#5) s0).toNat := by omega
    have sR := field_sep h_arena h_idx 8 (by decide)
    simp only [hcl, ite_false] at h_run
    step_pad_r [hlen, h_idx, rd_wr_sep sT, rd_wr_sep sL, rd_wr_sep sR, h_tag, hl, hr, hl', hr']
    ty_pad_err_exit

/-! ## Non-vacuity -/

def nodes : Ty → Nat
  | .unit => 1
  | .sum A B | .prod A B => nodes A + nodes B + 1

def arena : Ty → Nat → List (Nat × Nat × Nat × Nat)
  | .unit, _ => [(0, 0, 0, 0)]
  | .sum A B, base => arena A base ++ arena B (base + nodes A) ++
      [(1, base + nodes A - 1, base + nodes A + nodes B - 1, (Ty.sum A B).bitSize)]
  | .prod A B, base => arena A base ++ arena B (base + nodes A) ++
      [(2, base + nodes A - 1, base + nodes A + nodes B - 1, (Ty.prod A B).bitSize)]

theorem arena_length : ∀ (A : Ty) (base : Nat), (arena A base).length = nodes A
  | .unit, _ => rfl
  | .sum A B, base | .prod A B, base => by
    simp only [arena, nodes, List.length_append, List.length_singleton, arena_length]

theorem getD_app_l {α : Type} {l₁ l₂ : List α} {i : Nat} (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r {α : Type} {l₁ l₂ : List α} {i : Nat} (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

def field (e : Nat × Nat × Nat × Nat) : Nat → Nat
  | 0 => e.1 | 1 => e.2.1 | 2 => e.2.2.1 | _ => e.2.2.2

def arenaMem (E : List (Nat × Nat × Nat × Nat)) : Memory := fun a =>
  if (a - 0x30000#64).toNat < 16 * E.length then
    extractLsb' (8 * ((a - 0x30000#64).toNat % 4)) 8 (BitVec.ofNat 32
      (field (E.getD ((a - 0x30000#64).toNat / 16) (0, 0, 0, 0)) ((a - 0x30000#64).toNat % 16 / 4)))
  else 0#8

private theorem arenaMem_read (E : List (Nat × Nat × Nat × Nat)) (a : BitVec 64) (i j : Nat)
    (hi : i < E.length) (hj : j < 4) (hA0 : (a - 0x30000#64).toNat = 16 * i + 4 * j)
    (hA : ∀ c < 4, (a + BitVec.ofNat 64 c - 0x30000#64).toNat = 16 * i + 4 * j + c) :
    Memory.read_bytes 4 a (arenaMem E) = BitVec.ofNat 32 (field (E.getD i (0, 0, 0, 0)) j) := by
  rw [SimplicityBin.SHA256.read_bytes_4]
  simp only [Memory.read, read_store, arenaMem, hA 3 (by decide), hA 2 (by decide),
    hA 1 (by decide), hA0]
  have e1 : ∀ c < 4, (16 * i + 4 * j + c) / 16 = i := fun c hc => by omega
  have e2 : ∀ c < 4, (16 * i + 4 * j + c) % 16 / 4 = j := fun c hc => by omega
  have e3 : ∀ c < 4, (16 * i + 4 * j + c) % 4 = c := fun c hc => by omega
  have e4 : ∀ c < 4, 16 * i + 4 * j + c < 16 * E.length := fun c hc => by omega
  simp only [e1 3 (by decide), e2 3 (by decide), e3 3 (by decide), e4 3 (by decide),
    e1 2 (by decide), e2 2 (by decide), e3 2 (by decide), e4 2 (by decide),
    e1 1 (by decide), e2 1 (by decide), e3 1 (by decide), e4 1 (by decide),
    show (16 * i + 4 * j) / 16 = i by omega, show (16 * i + 4 * j) % 16 / 4 = j by omega,
    show (16 * i + 4 * j) % 4 = 0 by omega, show 16 * i + 4 * j < 16 * E.length by omega,
    ↓reduceIte, Nat.reduceMul]
  exact Hash256.wordToBytes_roundtrip _

theorem arenaMem_field (E : List (Nat × Nat × Nat × Nat)) (hE : E.length < 2 ^ 28) (i : Nat)
    (hi : i < E.length) :
    Memory.read_bytes 4 (entryAddr 0x30000#64 i) (arenaMem E) = BitVec.ofNat 32 (field (E.getD i (0, 0, 0, 0)) 0) ∧
    Memory.read_bytes 4 (entryAddr 0x30000#64 i + 4#64) (arenaMem E) = BitVec.ofNat 32 (field (E.getD i (0, 0, 0, 0)) 1) ∧
    Memory.read_bytes 4 (entryAddr 0x30000#64 i + 8#64) (arenaMem E) = BitVec.ofNat 32 (field (E.getD i (0, 0, 0, 0)) 2) ∧
    Memory.read_bytes 4 (entryAddr 0x30000#64 i + 12#64) (arenaMem E) = BitVec.ofNat 32 (field (E.getD i (0, 0, 0, 0)) 3) := by
  refine ⟨arenaMem_read E _ i 0 hi (by decide) ?_ ?_, arenaMem_read E _ i 1 hi (by decide) ?_ ?_,
    arenaMem_read E _ i 2 hi (by decide) ?_ ?_, arenaMem_read E _ i 3 hi (by decide) ?_ ?_⟩
  all_goals (try intro c hc)
  all_goals simp only [entryAddr, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega

theorem arena_tyAt (E : List (Nat × Nat × Nat × Nat)) (hE : E.length < 2 ^ 28) (s : ArmState)
    (hs : ∀ a, read_mem_bytes 4 a s = Memory.read_bytes 4 a (arenaMem E)) (A : Ty) :
    ∀ base, base + nodes A ≤ E.length → A.bitSize < 2 ^ 32 →
      (∀ k < nodes A, E.getD (base + k) (0, 0, 0, 0) = (arena A base).getD k (0, 0, 0, 0)) →
      TyAt 0x30000#64 E.length s (base + nodes A - 1) A := by
  induction A with
  | unit =>
    intro base hb _ hsub
    have hr := hsub 0 (by decide)
    obtain ⟨hT, -, -, hW⟩ := arenaMem_field E hE base (by simp only [nodes] at hb; omega)
    simp only [nodes, Nat.add_sub_cancel, Nat.add_zero] at hr ⊢
    exact ⟨by simp only [nodes] at hb; omega, by rw [tyTag, hs, hT, hr]; rfl, by rw [tyWidth, hs, hW, hr]; rfl⟩
  | sum A B ihA ihB | prod A B ihA ihB =>
    intro base hb hbs hsub
    simp only [nodes] at hb hsub ⊢
    have hlA := arena_length A base; have hlB := arena_length B (base + nodes A)
    have hroot := hsub (nodes A + nodes B) (by omega)
    rw [arena, getD_app_r _ (by simp only [List.length_append]; omega)] at hroot
    simp only [List.length_append, hlA, hlB, Nat.sub_self, List.getD_cons_zero] at hroot
    obtain ⟨hT, hL, hR, hW⟩ := arenaMem_field E hE (base + (nodes A + nodes B)) (by omega)
    rw [hroot] at hT hL hR hW; simp only [field] at hT hL hR hW
    rw [show base + (nodes A + nodes B + 1) - 1 = base + (nodes A + nodes B) by omega]
    refine ⟨by omega, by rw [tyTag, hs, hT], hbs, by rw [tyWidth, hs, hW], ?_, ?_⟩
    · rw [tyLeft, hs, hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ihA base (by omega) (by simp only [Ty.bitSize] at hbs; omega) fun k hk => ?_
      rw [hsub k (by omega), arena, getD_app_l _ (by simp only [List.length_append]; omega), getD_app_l _ (by omega)]
    · rw [tyRight, hs, hR, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ihB (base + nodes A) (by omega) (by simp only [Ty.bitSize] at hbs; omega) fun k hk => ?_
      rw [Nat.add_assoc, hsub (nodes A + k) (by omega), arena,
        getD_app_l _ (by simp only [List.length_append]; omega), getD_app_r _ (by omega), hlA, Nat.add_sub_cancel_left]

theorem ty_witness (entry x1 x2 x3 : BitVec 64) (E : List (Nat × Nat × Nat × Nat)) :
    ∃ s0 : ArmState, Entry text_program entry s0 ∧
      r (.GPR 0#5) s0 = 0x30000#64 ∧ r (.GPR 1#5) s0 = x1 ∧ r (.GPR 2#5) s0 = x2 ∧
      r (.GPR 3#5) s0 = x3 ∧ r (.GPR 4#5) s0 = 0x200000000#64 ∧ r (.GPR 31#5) s0 = 0x300000000#64 ∧
      ∀ a, read_mem_bytes 4 a s0 = Memory.read_bytes 4 a (arenaMem E) := by
  obtain ⟨s0, he, h0, h1, h2, h3, h4, hsp, -, hm⟩ :=
    args5_witness text_program entry 0x30000#64 x1 x2 x3 0x200000000#64 0x300000000#64 (by decide) (arenaMem E)
  exact ⟨s0, he, h0, h1, h2, h3, h4, hsp, fun a => hm 4 a⟩

private theorem ty_witness_tyAt (entry : BitVec 64) (A : Ty) (hA : A.bitSize < 2 ^ 32)
    (hn : nodes A < 2 ^ 28) : ∃ s0 : ArmState, Entry text_program entry s0 ∧
      r (.GPR 0#5) s0 = 0x30000#64 ∧ (r (.GPR 1#5) s0).toNat = nodes A ∧
      (r (.GPR 2#5) s0).toNat = nodes A ∧ r (.GPR 4#5) s0 = 0x200000000#64 ∧
      r (.GPR 31#5) s0 = 0x300000000#64 ∧
      TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (w32 3#5 s0).toNat A := by
  obtain ⟨s0, he, x0, x1, x2, x3, x4, sp, hmem⟩ := ty_witness entry
    (BitVec.ofNat 64 (nodes A)) (BitVec.ofNat 64 (nodes A)) (BitVec.ofNat 64 (nodes A - 1)) (arena A 0)
  have hl := arena_length A 0
  have hN : (BitVec.ofNat 64 (nodes A)).toNat = nodes A := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hI : (setWidth 32 (BitVec.ofNat 64 (nodes A - 1))).toNat = 0 + nodes A - 1 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.zero_add]
  have h := arena_tyAt (arena A 0) (by omega) s0 hmem A 0 (by omega) hA (fun k _ => by rw [Nat.zero_add])
  rw [hl] at h
  exact ⟨s0, he, x0, by rw [x1, hN], by rw [x2, hN], x4, sp, by rw [x0, x2, hN, w32, x3, hI]; exact h⟩

theorem r4s_ty_bit_width_pre_satisfiable (A : Ty) (hA : A.bitSize < 2 ^ 32)
    (hn : nodes A < 2 ^ 28) : ∃ s0 : ArmState, TyPre entry_r4s_ty_bit_width [] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (w32 3#5 s0).toNat A := by
  obtain ⟨s0, he, -, x1, x2, -, -, h⟩ := ty_witness_tyAt entry_r4s_ty_bit_width A hA hn
  exact ⟨s0, ⟨he, List.pairwise_singleton _ _⟩, by omega, h⟩

private theorem ty_pad_pre_sat (entry : BitVec 64) (A B : Ty) (hA : (Ty.sum A B).bitSize < 2 ^ 32)
    (hn : nodes (.sum A B) < 2 ^ 28) : ∃ s0 : ArmState,
      TyPre entry [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (w32 3#5 s0).toNat (.sum A B) := by
  obtain ⟨s0, he, x0, x1, x2, x4, sp, h⟩ := ty_witness_tyAt entry _ hA hn
  refine ⟨s0, ⟨he, by simp only [x4, sp]; simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega]⟩,
    by omega, by rw [x0, x2, sp]; sep_omega, h⟩

theorem r4s_ty_pad_left_pre_satisfiable (A B : Ty) (hA : (Ty.sum A B).bitSize < 2 ^ 32)
    (hn : nodes (.sum A B) < 2 ^ 28) : ∃ s0 : ArmState,
      TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (w32 3#5 s0).toNat (.sum A B) :=
  ty_pad_pre_sat entry_r4s_ty_pad_left A B hA hn

theorem r4s_ty_pad_right_pre_satisfiable (A B : Ty) (hA : (Ty.sum A B).bitSize < 2 ^ 32)
    (hn : nodes (.sum A B) < 2 ^ 28) : ∃ s0 : ArmState,
      TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      TyAt (r (.GPR 0#5) s0) (r (.GPR 2#5) s0).toNat s0 (w32 3#5 s0).toNat (.sum A B) :=
  ty_pad_pre_sat entry_r4s_ty_pad_right A B hA hn

private theorem ty_oob_pre_sat (entry : BitVec 64) (tys_len len idx : Nat)
    (h1 : tys_len < 2 ^ 64) (h2 : len < 2 ^ 64) (h3 : idx < 2 ^ 32) : ∃ s0 : ArmState,
      TyPre entry [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧ TyPre entry [] s0 ∧
      (r (.GPR 1#5) s0).toNat = tys_len ∧ (r (.GPR 2#5) s0).toNat = len ∧ (w32 3#5 s0).toNat = idx := by
  obtain ⟨s0, he, -, x1, x2, x3, x4, sp, -⟩ :=
    ty_witness entry (BitVec.ofNat 64 tys_len) (BitVec.ofNat 64 len) (BitVec.ofNat 64 idx) []
  exact ⟨s0,
    ⟨he, by simp only [x4, sp]; simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega]⟩,
    ⟨he, List.pairwise_singleton _ _⟩,
    by rw [x1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1],
    by rw [x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2],
    by rw [w32, x3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega⟩

theorem r4s_ty_bit_width_oob_pre_satisfiable (tys_len len idx : Nat) (h1 : tys_len < 2 ^ 64)
    (h2 : len < 2 ^ 64) (h3 : idx < 2 ^ 32) : ∃ s0 : ArmState, TyPre entry_r4s_ty_bit_width [] s0 ∧
      (r (.GPR 1#5) s0).toNat = tys_len ∧ (r (.GPR 2#5) s0).toNat = len ∧ (w32 3#5 s0).toNat = idx := by
  obtain ⟨s0, -, h, a, b, c⟩ := ty_oob_pre_sat entry_r4s_ty_bit_width tys_len len idx h1 h2 h3
  exact ⟨s0, h, a, b, c⟩

theorem r4s_ty_pad_left_oob_pre_satisfiable (tys_len len idx : Nat) (h1 : tys_len < 2 ^ 64)
    (h2 : len < 2 ^ 64) (h3 : idx < 2 ^ 32) : ∃ s0 : ArmState,
      TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 1#5) s0).toNat = tys_len ∧ (r (.GPR 2#5) s0).toNat = len ∧ (w32 3#5 s0).toNat = idx := by
  obtain ⟨s0, h, -, a, b, c⟩ := ty_oob_pre_sat entry_r4s_ty_pad_left tys_len len idx h1 h2 h3
  exact ⟨s0, h, a, b, c⟩

theorem r4s_ty_pad_right_oob_pre_satisfiable (tys_len len idx : Nat) (h1 : tys_len < 2 ^ 64)
    (h2 : len < 2 ^ 64) (h3 : idx < 2 ^ 32) : ∃ s0 : ArmState,
      TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 1#5) s0).toNat = tys_len ∧ (r (.GPR 2#5) s0).toNat = len ∧ (w32 3#5 s0).toNat = idx := by
  obtain ⟨s0, h, -, a, b, c⟩ := ty_oob_pre_sat entry_r4s_ty_pad_right tys_len len idx h1 h2 h3
  exact ⟨s0, h, a, b, c⟩

private theorem ty_entry_witness (entry : BitVec 64) (tag left right : Nat) : ∃ s0 : ArmState,
    TyPre entry [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧ TyPre entry [] s0 ∧
    (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
    mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
    (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧ (r (.GPR 2#5) s0).toNat = 1 ∧
    tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = BitVec.ofNat 32 tag ∧
    tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = BitVec.ofNat 32 left ∧
    tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = BitVec.ofNat 32 right := by
  obtain ⟨s0, he, x0, x1, x2, x3, x4, sp, hmem⟩ := ty_witness entry 1#64 1#64 0#64 [(tag, left, right, 0)]
  obtain ⟨hT, hL, hR, -⟩ := arenaMem_field [(tag, left, right, 0)] (by simp) 0 (by simp)
  simp only [List.getD_cons_zero, field] at hT hL hR
  have hi : (w32 3#5 s0).toNat = 0 := by rw [w32, x3]; decide
  exact ⟨s0,
    ⟨he, by simp only [x4, sp]; simp [Memory.Region.pairwiseSeparate, Memory.Region.separate, mem_separate'.iff_omega]⟩,
    ⟨he, List.pairwise_singleton _ _⟩, by rw [x1, x2]; decide,
    by rw [x0, x2, sp, mem_separate'.iff_omega]; decide,
    by rw [hi, x2]; decide, by rw [x2]; decide, by rw [tyTag, hi, x0, hmem, hT],
    by rw [tyLeft, hi, x0, hmem, hL], by rw [tyRight, hi, x0, hmem, hR]⟩

theorem r4s_ty_bit_width_invalid_tag_pre_satisfiable (tag : Nat) (h : 2 < tag) (ht : tag < 2 ^ 32) :
    ∃ s0 : ArmState, TyPre entry_r4s_ty_bit_width [] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag := by
  obtain ⟨s0, -, hpre, hlen, -, hidx, -, hT, -, -⟩ := ty_entry_witness entry_r4s_ty_bit_width tag 0 0
  have hv : (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag := by rw [hT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  exact ⟨s0, hpre, hlen, hidx, hv ▸ h, hv⟩

private theorem ty_pad_invalid_tag_sat (entry : BitVec 64) (tag : Nat) (h : 2 < tag) (ht : tag < 2 ^ 32) :
    ∃ s0 : ArmState, TyPre entry [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag := by
  obtain ⟨s0, hpre, -, hlen, hsep, hidx, -, hT, -, -⟩ := ty_entry_witness entry tag 0 0
  have hv : (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag := by rw [hT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  exact ⟨s0, hpre, hlen, hsep, hidx, hv ▸ h, hv⟩

private theorem ty_pad_not_sum_sat (entry : BitVec 64) (tag : Nat) (h : tag = 0 ∨ tag = 2) :
    ∃ s0 : ArmState, TyPre entry [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 0#32 ∨ tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 2#32) ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag := by
  obtain ⟨s0, hpre, -, hlen, hsep, hidx, -, hT, -, -⟩ := ty_entry_witness entry tag 0 0
  exact ⟨s0, hpre, hlen, hsep, hidx, h.elim (fun e => Or.inl (e ▸ hT)) (fun e => Or.inr (e ▸ hT)),
    by rw [hT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩

private theorem ty_pad_invalid_child_sat (entry : BitVec 64) (left right : Nat) (hl : left < 2 ^ 32)
    (hr : right < 2 ^ 32) (h : 1 ≤ left ∨ 1 ≤ right) : ∃ s0 : ArmState,
      TyPre entry [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 1#32 ∧
      ((r (.GPR 2#5) s0).toNat ≤ (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∨
        (r (.GPR 2#5) s0).toNat ≤ (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat) ∧
      (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = left ∧
      (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = right := by
  obtain ⟨s0, hpre, -, hlen, hsep, hidx, hn, hT, hL, hR⟩ := ty_entry_witness entry 1 left right
  have hvl : (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = left := by rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  have hvr : (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = right := by rw [hR, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  exact ⟨s0, hpre, hlen, hsep, hidx, hT, by rw [hn, hvl, hvr]; exact h, hvl, hvr⟩

theorem r4s_ty_pad_left_invalid_tag_pre_satisfiable (tag : Nat) (h : 2 < tag) (ht : tag < 2 ^ 32) :
    ∃ s0 : ArmState, TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag :=
  ty_pad_invalid_tag_sat entry_r4s_ty_pad_left tag h ht

theorem r4s_ty_pad_left_not_sum_pre_satisfiable (tag : Nat) (h : tag = 0 ∨ tag = 2) :
    ∃ s0 : ArmState, TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 0#32 ∨ tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 2#32) ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag :=
  ty_pad_not_sum_sat entry_r4s_ty_pad_left tag h

theorem r4s_ty_pad_left_invalid_child_pre_satisfiable (left right : Nat) (hl : left < 2 ^ 32)
    (hr : right < 2 ^ 32) (h : 1 ≤ left ∨ 1 ≤ right) : ∃ s0 : ArmState,
      TyPre entry_r4s_ty_pad_left [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 1#32 ∧
      ((r (.GPR 2#5) s0).toNat ≤ (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∨
        (r (.GPR 2#5) s0).toNat ≤ (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat) ∧
      (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = left ∧
      (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = right :=
  ty_pad_invalid_child_sat entry_r4s_ty_pad_left left right hl hr h

theorem r4s_ty_pad_right_invalid_tag_pre_satisfiable (tag : Nat) (h : 2 < tag) (ht : tag < 2 ^ 32) :
    ∃ s0 : ArmState, TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      2 < (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag :=
  ty_pad_invalid_tag_sat entry_r4s_ty_pad_right tag h ht

theorem r4s_ty_pad_right_not_sum_pre_satisfiable (tag : Nat) (h : tag = 0 ∨ tag = 2) :
    ∃ s0 : ArmState, TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 0#32 ∨ tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 2#32) ∧
      (tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = tag :=
  ty_pad_not_sum_sat entry_r4s_ty_pad_right tag h

theorem r4s_ty_pad_right_invalid_child_pre_satisfiable (left right : Nat) (hl : left < 2 ^ 32)
    (hr : right < 2 ^ 32) (h : 1 ≤ left ∨ 1 ≤ right) : ∃ s0 : ArmState,
      TyPre entry_r4s_ty_pad_right [(r (.GPR 31#5) s0 - 16#64, 16)] s0 ∧
      (r (.GPR 2#5) s0).toNat ≤ (r (.GPR 1#5) s0).toNat ∧
      mem_separate' (r (.GPR 0#5) s0) (16 * (r (.GPR 2#5) s0).toNat) (r (.GPR 31#5) s0 - 16#64) 16 ∧
      (w32 3#5 s0).toNat < (r (.GPR 2#5) s0).toNat ∧
      tyTag (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0 = 1#32 ∧
      ((r (.GPR 2#5) s0).toNat ≤ (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat ∨
        (r (.GPR 2#5) s0).toNat ≤ (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat) ∧
      (tyLeft (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = left ∧
      (tyRight (r (.GPR 0#5) s0) (w32 3#5 s0).toNat s0).toNat = right :=
  ty_pad_invalid_child_sat entry_r4s_ty_pad_right left right hl hr h

end SimplicityBin.Types
