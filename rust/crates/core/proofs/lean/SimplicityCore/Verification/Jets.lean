/- Panic-freedom proofs for `simplicity_core::jets` and
`simplicity_core::jets::core`.

Proves unconditional panic-freedom and termination (`*_total`): every public
function returns `ok` on all inputs, including hostile cursors and cell
arrays:
- MSB-first cell I/O (`read_bit`, `write_bit`, `read_u32`, `write_u32`,
  `read_u32s_8`, `write_u32s_8`, `read_bytes_64`);
- core jet metadata lookups (`core_jet_in_bits`, `core_jet_out_bits`,
  `core_jet_cost`, `core_jet_cmr`);
- the pure jet functions (`jet_add_32`, `jet_full_add_32`, `jet_eq_32`,
  `jet_and_32`, `jet_or_32`, `jet_xor_32`, `jet_ch_32`, `jet_maj_32`,
  `jet_sha_256_block`);
- the dispatcher `exec_core_jet`. -/
import SimplicityCore.Extraction
import SimplicityCore.Verification.Sha256

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Sha256

namespace SimplicityCore.Verification.Jets

open simplicity_core

/-! ### Scalar helpers -/

private theorem u32_max_eq : U32.max = 4294967295 := by
  simp [U32.max, U32.numBits]

private theorem u32_val_le_max (x : Std.U32) : x.val ≤ U32.max := by
  have := x.hBounds
  change x.val < 2 ^ 32 at this
  rw [u32_max_eq]
  omega

private theorem u32_max_val : core.num.U32.MAX.val = 4294967295 := by
  unfold core.num.U32.MAX; decide

private theorem u32_eq_iff (a b : Std.U32) : a = b ↔ a.val = b.val := by
  cases a; cases b; simp [UScalar.val, BitVec.toNat_eq]

private theorem slice_len_ok {α : Type} (s : Slice α) :
    core.slice.Slice.len s = ok (Slice.len s) := rfl

private theorem u32_checked_add_total (x y : Std.U32) :
    ∃ o, core.num.U32.checked_add x y = ok o ∧
      ∀ w, o = core.option.Option.Some w → w.val = x.val + y.val := by
  unfold core.num.U32.checked_add core.num.U32.overflowing_add
    rust_primitives.arithmetic.overflowing_add_u32 UScalar.overflowing_add
  simp only [bind_tc_ok]
  by_cases hov : BitVec.uaddOverflow x.bv y.bv
  · simp only [hov]
    exact ⟨core.option.Option.None, rfl, fun _ h => by cases h⟩
  · simp only [hov]
    refine ⟨core.option.Option.Some ⟨x.bv + y.bv⟩, rfl, ?_⟩
    intro w hw
    cases hw
    have hlt : x.val + y.val < 2 ^ 32 := by
      have : ¬ (2 ^ 32 ≤ x.val + y.val) := by
        intro hge; apply hov
        simp only [BitVec.uaddOverflow, UScalar.bv_toNat]
        exact decide_eq_true hge
      omega
    change (x.bv + y.bv).toNat = x.val + y.val
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hlt

private theorem u32_add_ok {x y : Std.U32} (h : x.val + y.val ≤ U32.max) :
    ∃ z, (x + y) = ok z ∧ z.val = x.val + y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem u32_sub_ok {x y : Std.U32} (h : y.val ≤ x.val) :
    ∃ z, (x - y) = ok z ∧ z.val = x.val - y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem u32_div_ok (x : Std.U32) {y : Std.U32} (hy : 0 < y.val) :
    ∃ z, (x / y) = ok z ∧ z.val = x.val / y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem u32_rem_ok (x : Std.U32) {y : Std.U32} (hy : 0 < y.val) :
    ∃ z, (x % y) = ok z ∧ z.val = x.val % y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem usize_add_ok {x y : Std.Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z, (x + y) = ok z ∧ z.val = x.val + y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem usize_small_le_max {n : Nat} (h : n ≤ 4294967295) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with h1 | h1 <;> rw [h1]
  · rw [u32_max_eq]; exact h
  · have : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
    rw [this]; omega

private theorem u32_max_sub_ok (y : Std.U32) :
    ∃ z, (core.num.U32.MAX - y) = ok z := by
  obtain ⟨z, hz, _⟩ := u32_sub_ok (x := core.num.U32.MAX) (y := y)
    (by rw [u32_max_val]; have := u32_val_le_max y; rw [u32_max_eq] at this; exact this)
  exact ⟨z, hz⟩

private theorem u32_shl_ok (x s : Std.U32) (hs : s.val < 32) :
    (x <<< s) = ok ⟨x.bv.shiftLeft s.val⟩ := by
  show UScalar.shiftLeft_UScalar _ s = _
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  simp [UScalarTy.numBits, hs]

private theorem u32_shr_ok (x s : Std.U32) (hs : s.val < 32) :
    (x >>> s) = ok ⟨x.bv.ushiftRight s.val⟩ := by
  show UScalar.shiftRight_UScalar _ s = _
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight
  simp [UScalarTy.numBits, hs]

private theorem wrapping_add_ok (x y : Std.U32) :
    ∃ z, core.num.U32.wrapping_add x y = ok z := by
  obtain ⟨z, hz, _⟩ := wrapping_add_bv x y
  exact ⟨z, hz⟩

private theorem array_index_ok {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) : ∃ x, Array.index_usize a i = ok x := by
  have hlt : i.val < a.val.length := by rw [Array.length_eq]; exact hi
  exact ⟨a.val[i.val]'hlt, by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]⟩

private theorem array_update_ok {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (x : α) (hi : i.val < n.val) : ∃ a', Array.update a i x = ok a' := by
  have hlt : i.val < a.val.length := by rw [Array.length_eq]; exact hi
  simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
  exact ⟨_, rfl⟩

/-- A bind of two total computations is total. -/
private theorem bind_total {α β : Type} {m : RustM α} {f : α → RustM β}
    (hm : ∃ a, m = ok a) (hf : ∀ a, ∃ b, f a = ok b) : ∃ b, (m >>= f) = ok b := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hf a
  exact ⟨b, by rw [ha, bind_tc_ok, hb]⟩

private theorem pair_total {α β : Type} {m : RustM (α × β)}
    (h : ∃ a b, m = ok (a, b)) : ∃ p, m = ok p := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨(a, b), h⟩

private theorem total_pair {α β : Type} {m : RustM (α × β)}
    (h : ∃ p, m = ok p) : ∃ a b, m = ok (a, b) := by
  obtain ⟨⟨a, b⟩, h⟩ := h
  exact ⟨a, b, h⟩

/-! ### Cell I/O -/

theorem bits_fit_total (len : Std.Usize) (e : Std.U32) :
    ∃ b, jets.bits_fit len e = ok b := by
  unfold jets.bits_fit
  by_cases h0 : e = 0#u32
  · simp only [h0, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h0, ↓reduceIte]
    have hpos : 1 ≤ e.val := by
      by_contra h; apply h0; rw [u32_eq_iff]; change e.val = 0; omega
    obtain ⟨i, hi, _⟩ := u32_sub_ok (x := e) (y := 1#u32) (by change 1 ≤ e.val; omega)
    obtain ⟨i1, hi1, _⟩ := u32_div_ok i (y := 8#u32) (by decide)
    rw [hi, bind_tc_ok, hi1, bind_tc_ok]
    exact ⟨_, rfl⟩

theorem range_fits_total (len : Std.Usize) (pos n : Std.U32) :
    ∃ b, jets.range_fits len pos n = ok b := by
  unfold jets.range_fits
  obtain ⟨o, ho, _⟩ := u32_checked_add_total pos n
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some e => exact bits_fit_total len e

/-- `read_bit` never panics on any inputs. -/
theorem read_bit_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_bit cells pos = ok res := by
  unfold jets.read_bit
  obtain ⟨i, hi, _⟩ := u32_div_ok pos (y := 8#u32) (by decide)
  rw [hi, bind_tc_ok]
  simp only [lift, slice_len_ok, bind_tc_ok]
  by_cases hge : UScalar.cast .Usize i ≥ Slice.len cells
  · exact ⟨core.result.Result.Err jets.JetError.OutOfBounds, by simp [hge]⟩
  · simp only [hge, ↓reduceIte]
    have hlt : (UScalar.cast .Usize i).val < cells.val.length := by
      have : ¬ ((Slice.len cells).val ≤ (UScalar.cast .Usize i).val) := hge
      rw [Slice.len_val, Slice.length] at this; omega
    have hget : Slice.index_usize cells (UScalar.cast .Usize i) =
        ok (cells.val[(UScalar.cast .Usize i).val]'hlt) := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
    obtain ⟨i3, hi3, hi3_val⟩ := u32_rem_ok pos (y := 8#u32) (by decide)
    have hi3_le : i3.val ≤ (7#u32).val := by
      change i3.val ≤ 7; rw [hi3_val]; change pos.val % 8 ≤ 7; omega
    obtain ⟨i4, hi4, hi4_val⟩ := u32_sub_ok hi3_le
    have hi4_lt : i4.val < 8 := by
      rw [hi4_val]; change 7 - i3.val < 8; omega
    have hshr : (cells.val[(UScalar.cast .Usize i).val]'hlt >>> i4) =
        ok ⟨(cells.val[(UScalar.cast .Usize i).val]'hlt).bv.ushiftRight i4.val⟩ := by
      show UScalar.shiftRight_UScalar _ i4 = _
      unfold UScalar.shiftRight_UScalar UScalar.shiftRight
      simp [UScalarTy.numBits, hi4_lt]
    rw [hget, bind_tc_ok, hi3, bind_tc_ok, hi4, bind_tc_ok, hshr, bind_tc_ok]
    exact ⟨_, rfl⟩

/-- `write_bit` never panics on any inputs. -/
theorem write_bit_total (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', jets.write_bit cells pos bit = ok (res, cells') := by
  unfold jets.write_bit
  obtain ⟨i, hi, _⟩ := u32_div_ok pos (y := 8#u32) (by decide)
  rw [hi, bind_tc_ok]
  simp only [lift, slice_len_ok, bind_tc_ok]
  by_cases hge : UScalar.cast .Usize i ≥ Slice.len cells
  · exact ⟨core.result.Result.Err jets.JetError.OutOfBounds, cells, by simp [hge]⟩
  · simp only [hge, ↓reduceIte]
    have hlt : (UScalar.cast .Usize i).val < cells.val.length := by
      have : ¬ ((Slice.len cells).val ≤ (UScalar.cast .Usize i).val) := hge
      rw [Slice.len_val, Slice.length] at this; omega
    obtain ⟨i2, hi2, hi2_val⟩ := u32_rem_ok pos (y := 8#u32) (by decide)
    have hi2_le : i2.val ≤ (7#u32).val := by
      change i2.val ≤ 7; rw [hi2_val]; change pos.val % 8 ≤ 7; omega
    obtain ⟨shift, hshift, hshift_val⟩ := u32_sub_ok hi2_le
    have hshift_lt : shift.val < 8 := by
      rw [hshift_val]; change 7 - i2.val < 8; omega
    have hshl1 : (1#u8 <<< shift) = ok ⟨(1#u8).bv.shiftLeft shift.val⟩ := by
      show UScalar.shiftLeft_UScalar _ shift = _
      unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
      simp [UScalarTy.numBits, hshift_lt]
    have hshl2 : ((bit &&& 1#u8) <<< shift) = ok ⟨(bit &&& 1#u8).bv.shiftLeft shift.val⟩ := by
      show UScalar.shiftLeft_UScalar _ shift = _
      unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
      simp [UScalarTy.numBits, hshift_lt]
    have hget : Slice.index_usize cells (UScalar.cast .Usize i) =
        ok (cells.val[(UScalar.cast .Usize i).val]'hlt) := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
    set i8 : Std.U8 :=
      (cells.val[(UScalar.cast .Usize i).val]'hlt &&&
        ~~~ (⟨(1#u8).bv.shiftLeft shift.val⟩ : Std.U8)) |||
      (⟨(bit &&& 1#u8).bv.shiftLeft shift.val⟩ : Std.U8)
    have hupd : Slice.update cells (UScalar.cast .Usize i) i8 =
        ok (cells.set (UScalar.cast .Usize i) i8) := by
      simp only [Slice.update, List.getElem?_eq_getElem hlt, Slice.set, Slice.setAtNat]
    rw [hi2, bind_tc_ok, hshift, bind_tc_ok, hshl1, bind_tc_ok, hget, bind_tc_ok,
        hshl2, bind_tc_ok, hupd, bind_tc_ok]
    exact ⟨_, _, rfl⟩

private theorem read_be_loop_total (cells : Slice Std.U8) (e acc p : Std.U32) :
    ∃ res acc', jets.read_be_loop cells e acc p = ok (res, acc') := by
  have hspec : jets.read_be_loop cells e acc p ⦃ fun _ => True ⦄ := by
    unfold jets.read_be_loop
    apply loop.spec_decr_nat
      (measure := fun (_, pK) => e.val - pK.val)
      (inv := fun _ => True)
    · rintro ⟨accK, pK⟩ _
      unfold jets.read_be_loop.body
      by_cases hp : pK < e
      · have hp_lt : pK.val < e.val := by simpa using hp
        simp only [hp, ↓reduceIte]
        obtain ⟨r, hr⟩ := read_bit_total cells pK
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok bit =>
          obtain ⟨p1, hp1, hp1_val⟩ := u32_add_ok (x := pK) (y := 1#u32)
            (by have := u32_val_le_max e; change pK.val + 1 ≤ U32.max; omega)
          change p1.val = pK.val + 1 at hp1_val
          simp [u32_shl_ok accK 1#u32 (by decide), lift, hp1, WP.spec_ok]
          omega
      · simp [hp, WP.spec_ok]
    · trivial
  obtain ⟨⟨res, acc'⟩, h, _⟩ := WP.spec_imp_exists hspec
  exact ⟨res, acc', h⟩

private theorem read_be_total (cells : Slice Std.U8) (pos n : Std.U32) :
    ∃ res, jets.read_be cells pos n = ok res := by
  unfold jets.read_be
  obtain ⟨o, ho, _⟩ := u32_checked_add_total pos n
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some e =>
    dsimp only
    rw [slice_len_ok, bind_tc_ok]
    obtain ⟨b, hb⟩ := bits_fit_total (Slice.len cells) e
    rw [hb, bind_tc_ok]
    split
    · obtain ⟨res, acc', hl⟩ := read_be_loop_total cells e 0#u32 pos
      rw [hl, bind_tc_ok]
      cases res <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- `read_u32` never panics on any inputs. -/
theorem read_u32_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32 cells pos = ok res := by
  unfold jets.read_u32
  exact read_be_total cells pos 32#u32

private theorem write_u32_loop_total (cells : Slice Std.U8) (e p v : Std.U32) :
    ∃ res cells', jets.write_u32_loop cells e p v = ok (res, cells') := by
  have hspec : jets.write_u32_loop cells e p v ⦃ fun _ => True ⦄ := by
    unfold jets.write_u32_loop
    apply loop.spec_decr_nat
      (measure := fun (_, pK, _) => e.val - pK.val)
      (inv := fun _ => True)
    · rintro ⟨cellsK, pK, vK⟩ _
      unfold jets.write_u32_loop.body
      by_cases hp : pK < e
      · have hp_lt : pK.val < e.val := by simpa using hp
        simp only [hp, ↓reduceIte]
        rw [u32_shr_ok vK 31#u32 (by decide), bind_tc_ok]
        simp only [lift, bind_tc_ok]
        obtain ⟨r, cells1, hr⟩ := write_bit_total cellsK pK
          (UScalar.cast .U8 (⟨vK.bv.ushiftRight (31#u32).val⟩ : Std.U32))
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok _ =>
          obtain ⟨p1, hp1, hp1_val⟩ := u32_add_ok (x := pK) (y := 1#u32)
            (by have := u32_val_le_max e; change pK.val + 1 ≤ U32.max; omega)
          change p1.val = pK.val + 1 at hp1_val
          simp [u32_shl_ok vK 1#u32 (by decide), hp1, WP.spec_ok]
          omega
      · simp [hp, WP.spec_ok]
    · trivial
  obtain ⟨⟨res, cells'⟩, h, _⟩ := WP.spec_imp_exists hspec
  exact ⟨res, cells', h⟩

/-- `write_u32` never panics on any inputs. -/
theorem write_u32_total (cells : Slice Std.U8) (pos val : Std.U32) :
    ∃ res cells', jets.write_u32 cells pos val = ok (res, cells') := by
  unfold jets.write_u32
  obtain ⟨o, ho, _⟩ := u32_checked_add_total pos 32#u32
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some e =>
    dsimp only
    rw [slice_len_ok, bind_tc_ok]
    obtain ⟨b, hb⟩ := bits_fit_total (Slice.len cells) e
    rw [hb, bind_tc_ok]
    split
    · exact write_u32_loop_total cells e pos val
    · exact ⟨_, _, rfl⟩

private theorem read_u32s_8_loop_total (cells : Slice Std.U8) (out : Array Std.U32 8#usize)
    (i : Std.Usize) (p : Std.U32) :
    ∃ res out', jets.read_u32s_8_loop cells out i p = ok (res, out') := by
  have hspec : jets.read_u32s_8_loop cells out i p ⦃ fun _ => True ⦄ := by
    unfold jets.read_u32s_8_loop
    apply loop.spec_decr_nat
      (measure := fun (_, iK, _) => 8 - iK.val)
      (inv := fun _ => True)
    · rintro ⟨outK, iK, pK⟩ _
      unfold jets.read_u32s_8_loop.body
      by_cases hi : iK < 8#usize
      · have hi_lt : iK.val < 8 := by simpa using hi
        simp only [hi, ↓reduceIte]
        obtain ⟨r, hr⟩ := read_u32_total cells pK
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok w =>
          dsimp only
          obtain ⟨a, ha⟩ := array_update_ok outK iK w (by change iK.val < 8; omega)
          obtain ⟨p1, hp1⟩ := wrapping_add_ok pK 32#u32
          obtain ⟨i1, hi1, hi1_val⟩ := usize_add_ok (x := iK) (y := 1#usize)
            (usize_small_le_max (by change iK.val + 1 ≤ 4294967295; omega))
          change i1.val = iK.val + 1 at hi1_val
          simp [ha, hp1, hi1, WP.spec_ok]
          omega
      · simp [hi, WP.spec_ok]
    · trivial
  obtain ⟨⟨res, out'⟩, h, _⟩ := WP.spec_imp_exists hspec
  exact ⟨res, out', h⟩

/-- `read_u32s_8` never panics on any inputs. -/
theorem read_u32s_8_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32s_8 cells pos = ok res := by
  unfold jets.read_u32s_8
  rw [slice_len_ok, bind_tc_ok]
  obtain ⟨b, hb⟩ := range_fits_total (Slice.len cells) pos 256#u32
  rw [hb, bind_tc_ok]
  split
  · obtain ⟨res, out', hl⟩ :=
      read_u32s_8_loop_total cells (Array.repeat 8#usize 0#u32) 0#usize pos
    simp only [hl, bind_tc_ok]
    cases res <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem write_u32s_8_loop_total (cells : Slice Std.U8) (words : Array Std.U32 8#usize)
    (i : Std.Usize) (p : Std.U32) :
    ∃ res cells', jets.write_u32s_8_loop cells words i p = ok (res, cells') := by
  have hspec : jets.write_u32s_8_loop cells words i p ⦃ fun _ => True ⦄ := by
    unfold jets.write_u32s_8_loop
    apply loop.spec_decr_nat
      (measure := fun (_, iK, _) => 8 - iK.val)
      (inv := fun _ => True)
    · rintro ⟨cellsK, iK, pK⟩ _
      unfold jets.write_u32s_8_loop.body
      by_cases hi : iK < 8#usize
      · have hi_lt : iK.val < 8 := by simpa using hi
        simp only [hi, ↓reduceIte]
        obtain ⟨w, hw⟩ := array_index_ok words iK (by change iK.val < 8; omega)
        rw [hw, bind_tc_ok]
        obtain ⟨r, cells1, hr⟩ := write_u32_total cellsK pK w
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok _ =>
          obtain ⟨p1, hp1⟩ := wrapping_add_ok pK 32#u32
          obtain ⟨i1, hi1, hi1_val⟩ := usize_add_ok (x := iK) (y := 1#usize)
            (usize_small_le_max (by change iK.val + 1 ≤ 4294967295; omega))
          change i1.val = iK.val + 1 at hi1_val
          simp [hp1, hi1, WP.spec_ok]
          omega
      · simp [hi, WP.spec_ok]
    · trivial
  obtain ⟨⟨res, cells'⟩, h, _⟩ := WP.spec_imp_exists hspec
  exact ⟨res, cells', h⟩

/-- `write_u32s_8` never panics on any inputs. -/
theorem write_u32s_8_total (cells : Slice Std.U8) (pos : Std.U32)
    (words : Array Std.U32 8#usize) :
    ∃ res cells', jets.write_u32s_8 cells pos words = ok (res, cells') := by
  unfold jets.write_u32s_8
  rw [slice_len_ok, bind_tc_ok]
  obtain ⟨b, hb⟩ := range_fits_total (Slice.len cells) pos 256#u32
  rw [hb, bind_tc_ok]
  split
  · exact write_u32s_8_loop_total cells words 0#usize pos
  · exact ⟨_, _, rfl⟩

private theorem read_bytes_64_loop_total (cells : Slice Std.U8) (out : Array Std.U8 64#usize)
    (i : Std.Usize) (p : Std.U32) :
    ∃ res out', jets.read_bytes_64_loop cells out i p = ok (res, out') := by
  have hspec : jets.read_bytes_64_loop cells out i p ⦃ fun _ => True ⦄ := by
    unfold jets.read_bytes_64_loop
    apply loop.spec_decr_nat
      (measure := fun (_, iK, _) => 64 - iK.val)
      (inv := fun _ => True)
    · rintro ⟨outK, iK, pK⟩ _
      unfold jets.read_bytes_64_loop.body
      by_cases hi : iK < 64#usize
      · have hi_lt : iK.val < 64 := by simpa using hi
        simp only [hi, ↓reduceIte]
        obtain ⟨r, hr⟩ := read_be_total cells pK 8#u32
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok b =>
          dsimp only
          simp only [lift, bind_tc_ok]
          obtain ⟨a, ha⟩ := array_update_ok outK iK (UScalar.cast .U8 b)
            (by change iK.val < 64; omega)
          obtain ⟨p1, hp1⟩ := wrapping_add_ok pK 8#u32
          obtain ⟨i1, hi1, hi1_val⟩ := usize_add_ok (x := iK) (y := 1#usize)
            (usize_small_le_max (by change iK.val + 1 ≤ 4294967295; omega))
          change i1.val = iK.val + 1 at hi1_val
          simp [ha, hp1, hi1, WP.spec_ok]
          omega
      · simp [hi, WP.spec_ok]
    · trivial
  obtain ⟨⟨res, out'⟩, h, _⟩ := WP.spec_imp_exists hspec
  exact ⟨res, out', h⟩

/-- `read_bytes_64` never panics on any inputs. -/
theorem read_bytes_64_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_bytes_64 cells pos = ok res := by
  unfold jets.read_bytes_64
  rw [slice_len_ok, bind_tc_ok]
  obtain ⟨b, hb⟩ := range_fits_total (Slice.len cells) pos 512#u32
  rw [hb, bind_tc_ok]
  split
  · obtain ⟨res, out', hl⟩ :=
      read_bytes_64_loop_total cells (Array.repeat 64#usize 0#u8) 0#usize pos
    simp only [hl, bind_tc_ok]
    cases res <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ### Core jet metadata -/

private theorem core_jet_count_val : jets.core.CORE_JET_COUNT.val = 11 := by
  unfold jets.core.CORE_JET_COUNT; rfl

private theorem core_index_spec (jet_id : Std.U32) :
    ∃ res, jets.core.core_index jet_id = ok res ∧
      ∀ i, res = core.result.Result.Ok i → i.val < 11 := by
  unfold jets.core.core_index
  simp only [lift, bind_tc_ok]
  by_cases hge : UScalar.cast .Usize jet_id ≥ jets.core.CORE_JET_COUNT
  · simp only [hge, ↓reduceIte]
    exact ⟨_, rfl, fun _ h => by cases h⟩
  · simp only [hge, ↓reduceIte]
    refine ⟨_, rfl, fun i h => ?_⟩
    cases h
    have : ¬ (jets.core.CORE_JET_COUNT.val ≤ (UScalar.cast .Usize jet_id).val) := hge
    rw [core_jet_count_val] at this
    omega

/-- `core_jet_in_bits` never panics on any inputs. -/
theorem core_jet_in_bits_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_in_bits jet_id = ok res := by
  unfold jets.core.core_jet_in_bits
  obtain ⟨r, hr, hlt⟩ := core_index_spec jet_id
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok i =>
    obtain ⟨x, hx⟩ := array_index_ok jets.core.CORE_JET_IN_BITS i
      (by have := hlt i rfl; change i.val < 11; omega)
    simp only [hx, bind_tc_ok]
    exact ⟨_, rfl⟩

/-- `core_jet_out_bits` never panics on any inputs. -/
theorem core_jet_out_bits_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_out_bits jet_id = ok res := by
  unfold jets.core.core_jet_out_bits
  obtain ⟨r, hr, hlt⟩ := core_index_spec jet_id
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok i =>
    obtain ⟨x, hx⟩ := array_index_ok jets.core.CORE_JET_OUT_BITS i
      (by have := hlt i rfl; change i.val < 11; omega)
    simp only [hx, bind_tc_ok]
    exact ⟨_, rfl⟩

/-- `core_jet_cost` never panics on any inputs. -/
theorem core_jet_cost_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_cost jet_id = ok res := by
  unfold jets.core.core_jet_cost
  obtain ⟨r, hr, hlt⟩ := core_index_spec jet_id
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok i =>
    obtain ⟨x, hx⟩ := array_index_ok jets.core.CORE_JET_COSTS i
      (by have := hlt i rfl; change i.val < 11; omega)
    simp only [hx, bind_tc_ok]
    exact ⟨_, rfl⟩

/-- `core_jet_cmr` never panics on any inputs. -/
theorem core_jet_cmr_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_cmr jet_id = ok res := by
  unfold jets.core.core_jet_cmr
  obtain ⟨r, hr, hlt⟩ := core_index_spec jet_id
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok i =>
    obtain ⟨x, hx⟩ := array_index_ok jets.core.CORE_JET_CMRS i
      (by have := hlt i rfl; change i.val < 11; omega)
    simp only [hx, bind_tc_ok]
    exact ⟨_, rfl⟩

/-! ### Pure jet functions -/

private theorem add_carries_total (x y : Std.U32) :
    ∃ b, jets.core.add_carries x y = ok b := by
  unfold jets.core.add_carries
  obtain ⟨z, hz⟩ := u32_max_sub_ok y
  rw [hz, bind_tc_ok]
  exact ⟨_, rfl⟩

/-- `jet_add_32` never panics on any inputs. -/
theorem jet_add_32_total (x y : Std.U32) :
    ∃ res, jets.core.jet_add_32 x y = ok res := by
  unfold jets.core.jet_add_32
  obtain ⟨b, hb⟩ := add_carries_total x y
  obtain ⟨s, hs⟩ := wrapping_add_ok x y
  rw [hb, bind_tc_ok, hs, bind_tc_ok]
  exact ⟨_, rfl⟩

/-- `jet_full_add_32` never panics on any inputs. -/
theorem jet_full_add_32_total (c : Bool) (x y : Std.U32) :
    ∃ res, jets.core.jet_full_add_32 c x y = ok res := by
  unfold jets.core.jet_full_add_32
  obtain ⟨z, hz⟩ : ∃ z, (if c then ok 1#u32 else ok 0#u32 : RustM Std.U32) = ok z := by
    cases c <;> exact ⟨_, rfl⟩
  rw [hz, bind_tc_ok]
  obtain ⟨s, hs⟩ := wrapping_add_ok x y
  rw [hs, bind_tc_ok]
  obtain ⟨b, hb⟩ := add_carries_total x y
  rw [hb, bind_tc_ok]
  obtain ⟨b1, hb1⟩ : ∃ b1,
      (if b then ok true else jets.core.add_carries s z : RustM Bool) = ok b1 := by
    cases b
    · exact add_carries_total s z
    · exact ⟨_, rfl⟩
  rw [hb1, bind_tc_ok]
  obtain ⟨t, ht⟩ := wrapping_add_ok s z
  rw [ht, bind_tc_ok]
  exact ⟨_, rfl⟩

/-- `jet_eq_32` never panics on any inputs. -/
theorem jet_eq_32_total (x y : Std.U32) : ∃ res, jets.core.jet_eq_32 x y = ok res :=
  ⟨_, rfl⟩

/-- `jet_and_32` never panics on any inputs. -/
theorem jet_and_32_total (x y : Std.U32) : ∃ res, jets.core.jet_and_32 x y = ok res :=
  ⟨_, rfl⟩

/-- `jet_or_32` never panics on any inputs. -/
theorem jet_or_32_total (x y : Std.U32) : ∃ res, jets.core.jet_or_32 x y = ok res :=
  ⟨_, rfl⟩

/-- `jet_xor_32` never panics on any inputs. -/
theorem jet_xor_32_total (x y : Std.U32) : ∃ res, jets.core.jet_xor_32 x y = ok res :=
  ⟨_, rfl⟩

/-- `jet_ch_32` never panics on any inputs. -/
theorem jet_ch_32_total (x y z : Std.U32) : ∃ res, jets.core.jet_ch_32 x y z = ok res := by
  unfold jets.core.jet_ch_32
  obtain ⟨r, hr, _⟩ := ch_refines x y z
  exact ⟨r, hr⟩

/-- `jet_maj_32` never panics on any inputs. -/
theorem jet_maj_32_total (x y z : Std.U32) : ∃ res, jets.core.jet_maj_32 x y z = ok res := by
  unfold jets.core.jet_maj_32
  obtain ⟨r, hr, _⟩ := maj_refines x y z
  exact ⟨r, hr⟩

/-- `jet_sha_256_block` never panics on any inputs. -/
theorem jet_sha_256_block_total (h : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    ∃ res, jets.core.jet_sha_256_block h block = ok res := by
  unfold jets.core.jet_sha_256_block
  obtain ⟨r, hr, _⟩ := compress_refines h block
  exact ⟨r, hr⟩

/-! ### Jet execution -/

private theorem bit_of_total (b : Bool) : ∃ x, jets.core.bit_of b = ok x := by
  unfold jets.core.bit_of
  cases b <;> exact ⟨_, rfl⟩

private theorem write_carry_u32_total (cells : Slice Std.U8) (w : Std.U32) (c : Bool)
    (s : Std.U32) :
    ∃ res cells', jets.core.write_carry_u32 cells w c s = ok (res, cells') := by
  unfold jets.core.write_carry_u32
  obtain ⟨o, ho, _⟩ := u32_checked_add_total w 1#u32
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some p =>
    dsimp only
    obtain ⟨x, hx⟩ := bit_of_total c
    rw [hx, bind_tc_ok]
    obtain ⟨r, cells1, hr⟩ := write_bit_total cells w x
    rw [hr, bind_tc_ok]
    cases r with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok _ => exact write_u32_total cells1 p s

private theorem read_u32_pair_total (cells : Slice Std.U8) (r : Std.U32) :
    ∃ res, jets.core.read_u32_pair cells r = ok res := by
  unfold jets.core.read_u32_pair
  obtain ⟨o, ho, _⟩ := u32_checked_add_total r 32#u32
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some p =>
    dsimp only
    obtain ⟨r1, hr1⟩ := read_u32_total cells r
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, rfl⟩
    | Ok v =>
      dsimp only
      obtain ⟨r2, hr2⟩ := read_u32_total cells p
      rw [hr2, bind_tc_ok]
      cases r2 <;> exact ⟨_, rfl⟩

private theorem exec_verify_total (cells : Slice Std.U8) (r : Std.U32) :
    ∃ res, jets.core.exec_verify cells r = ok res := by
  unfold jets.core.exec_verify
  obtain ⟨r1, hr1⟩ := read_bit_total cells r
  rw [hr1, bind_tc_ok]
  cases r1 with
  | Err _ => exact ⟨_, rfl⟩
  | Ok b => dsimp only; split <;> exact ⟨_, rfl⟩

private theorem exec_u32_pair_total (jet_id : Std.U32) (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ res cells', jets.core.exec_u32_pair jet_id cells r w = ok (res, cells') := by
  unfold jets.core.exec_u32_pair
  obtain ⟨r1, hr1⟩ := read_u32_pair_total cells r
  rw [hr1, bind_tc_ok]
  cases r1 with
  | Err _ => exact ⟨_, _, rfl⟩
  | Ok xy =>
    obtain ⟨x, y⟩ := xy
    simp only [uncurry]
    split
    · obtain ⟨⟨c, s⟩, hcs⟩ := jet_add_32_total x y
      simp only [hcs, bind_tc_ok, uncurry]
      exact write_carry_u32_total cells w c s
    · split
      · obtain ⟨b, hb⟩ := jet_eq_32_total x y
        obtain ⟨i, hi⟩ := bit_of_total b
        simp only [hb, hi, bind_tc_ok]
        exact write_bit_total cells w i
      · split
        · obtain ⟨i, hi⟩ := jet_and_32_total x y
          simp only [hi, bind_tc_ok]
          exact write_u32_total cells w i
        · split
          · obtain ⟨i, hi⟩ := jet_or_32_total x y
            simp only [hi, bind_tc_ok]
            exact write_u32_total cells w i
          · split
            · obtain ⟨i, hi⟩ := jet_xor_32_total x y
              simp only [hi, bind_tc_ok]
              exact write_u32_total cells w i
            · exact ⟨_, _, rfl⟩

private theorem exec_full_add_32_total (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ res cells', jets.core.exec_full_add_32 cells r w = ok (res, cells') := by
  unfold jets.core.exec_full_add_32
  obtain ⟨r1, hr1⟩ := read_bit_total cells r
  rw [hr1, bind_tc_ok]
  cases r1 with
  | Err _ => exact ⟨_, _, rfl⟩
  | Ok b =>
    dsimp only
    obtain ⟨o, ho, _⟩ := u32_checked_add_total r 1#u32
    rw [ho, bind_tc_ok]
    cases o with
    | none => exact ⟨_, _, rfl⟩
    | some p =>
      dsimp only
      obtain ⟨r2, hr2⟩ := read_u32_pair_total cells p
      rw [hr2, bind_tc_ok]
      cases r2 with
      | Err _ => exact ⟨_, _, rfl⟩
      | Ok xy =>
        obtain ⟨x, y⟩ := xy
        simp only [uncurry]
        obtain ⟨⟨c, s⟩, hcs⟩ := jet_full_add_32_total (decide (b = 1#u8)) x y
        simp only [hcs, bind_tc_ok, uncurry]
        exact write_carry_u32_total cells w c s

private theorem exec_u32_triple_total (jet_id : Std.U32) (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ res cells', jets.core.exec_u32_triple jet_id cells r w = ok (res, cells') := by
  unfold jets.core.exec_u32_triple
  obtain ⟨o, ho, _⟩ := u32_checked_add_total r 32#u32
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some p =>
    dsimp only
    obtain ⟨r1, hr1⟩ := read_u32_total cells r
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok x =>
      dsimp only
      obtain ⟨r2, hr2⟩ := read_u32_pair_total cells p
      rw [hr2, bind_tc_ok]
      cases r2 with
      | Err _ => exact ⟨_, _, rfl⟩
      | Ok yz =>
        obtain ⟨y, z⟩ := yz
        simp only [uncurry]
        split
        · obtain ⟨i, hi⟩ := jet_ch_32_total x y z
          simp only [hi, bind_tc_ok]
          exact write_u32_total cells w i
        · split
          · obtain ⟨i, hi⟩ := jet_maj_32_total x y z
            simp only [hi, bind_tc_ok]
            exact write_u32_total cells w i
          · exact ⟨_, _, rfl⟩

private theorem exec_sha_256_block_total (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ res cells', jets.core.exec_sha_256_block cells r w = ok (res, cells') := by
  unfold jets.core.exec_sha_256_block
  obtain ⟨o, ho, _⟩ := u32_checked_add_total r 256#u32
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some p =>
    dsimp only
    obtain ⟨r1, hr1⟩ := read_u32s_8_total cells r
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok h =>
      dsimp only
      obtain ⟨r2, hr2⟩ := read_bytes_64_total cells p
      rw [hr2, bind_tc_ok]
      cases r2 with
      | Err _ => exact ⟨_, _, rfl⟩
      | Ok b =>
        dsimp only
        obtain ⟨a, ha⟩ := jet_sha_256_block_total h b
        rw [ha, bind_tc_ok]
        exact write_u32s_8_total cells w a

/-- `exec_core_jet` never panics on any inputs. -/
theorem exec_core_jet_total (jet_id : Std.U32) (cells : Slice Std.U8) (r_cursor w_cursor : Std.U32) :
    ∃ res cells', jets.core.exec_core_jet jet_id cells r_cursor w_cursor = ok (res, cells') := by
  unfold jets.core.exec_core_jet
  obtain ⟨r, hr⟩ := core_jet_in_bits_total jet_id
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, rfl⟩
  | Ok n =>
    dsimp only
    obtain ⟨r1, hr1⟩ := core_jet_out_bits_total jet_id
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok n1 =>
      dsimp only
      rw [slice_len_ok, bind_tc_ok]
      obtain ⟨b, hb⟩ := range_fits_total (Slice.len cells) r_cursor n
      rw [hb, bind_tc_ok]
      rcases b with _ | _
      · exact ⟨_, _, rfl⟩
      rw [if_pos rfl]
      obtain ⟨b1, hb1⟩ := range_fits_total (Slice.len cells) w_cursor n1
      rw [hb1, bind_tc_ok]
      rcases b1 with _ | _
      · exact ⟨_, _, rfl⟩
      rw [if_pos rfl]
      apply total_pair
      refine bind_total ?_ ?_
      swap
      · rintro ⟨cells1, res⟩
        cases res <;> exact ⟨_, rfl⟩
      by_cases h : jet_id = jets.core.JET_VERIFY
      · rw [if_pos h]
        exact bind_total (exec_verify_total cells r_cursor) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_ADD_32
      · rw [if_pos h]
        exact bind_total (pair_total (exec_u32_pair_total jet_id cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_EQ_32
      · rw [if_pos h]
        exact bind_total (pair_total (exec_u32_pair_total jet_id cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_AND_32
      · rw [if_pos h]
        exact bind_total (pair_total (exec_u32_pair_total jet_id cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_OR_32
      · rw [if_pos h]
        exact bind_total (pair_total (exec_u32_pair_total jet_id cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_XOR_32
      · rw [if_pos h]
        exact bind_total (pair_total (exec_u32_pair_total jet_id cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_FULL_ADD_32
      · rw [if_pos h]
        exact bind_total (pair_total (exec_full_add_32_total cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_CH_32
      · rw [if_pos h]
        exact bind_total (pair_total (exec_u32_triple_total jet_id cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_MAJ_32
      · rw [if_pos h]
        exact bind_total (pair_total (exec_u32_triple_total jet_id cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_SHA_256_IV
      · rw [if_pos h]
        exact bind_total (pair_total (write_u32s_8_total cells w_cursor sha256.IV)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      by_cases h : jet_id = jets.core.JET_SHA_256_BLOCK
      · rw [if_pos h]
        exact bind_total (pair_total (exec_sha_256_block_total cells r_cursor w_cursor)) (fun _ => ⟨_, rfl⟩)
      rw [if_neg h]
      exact ⟨_, rfl⟩

end SimplicityCore.Verification.Jets
