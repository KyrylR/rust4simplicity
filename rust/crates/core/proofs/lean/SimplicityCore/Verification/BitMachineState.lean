/- Bit primitives, execution fuel, payload invariants, state refinement, and internal helpers. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.StaticAnalysis
import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Verification.Sha256
import SimplicityCore.Verification.Merkle
import SimplicityCore.Verification.Types
import SimplicityCore.Verification.NodeArena
import SimplicityCore.Verification.Analysis
import SimplicityCore.Verification.Jets

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle
open SimplicityCore.Verification.Types
open SimplicityCore.Verification.Node
open SimplicityCore.Verification.Analysis
open SimplicityCore.Verification.Jets

namespace SimplicityCore.Verification.BitMachine

export SimplicityCore.Verification.Jets (bitAt CellsMatch)

open simplicity_core
namespace Internal
end Internal
open Internal

/-! ### Scalar, slice, loop, and totality helpers -/

theorem Internal.step_goto_val : bit_machine.STEP_GOTO.val = 0 := by unfold bit_machine.STEP_GOTO; decide
theorem Internal.step_move_frame_val : bit_machine.STEP_MOVE_FRAME.val = 1 := by unfold bit_machine.STEP_MOVE_FRAME; decide
theorem Internal.step_drop_frame_val : bit_machine.STEP_DROP_FRAME.val = 2 := by unfold bit_machine.STEP_DROP_FRAME; decide
theorem Internal.step_copy_fwd_val : bit_machine.STEP_COPY_FWD.val = 3 := by unfold bit_machine.STEP_COPY_FWD; decide
theorem Internal.step_back_val : bit_machine.STEP_BACK.val = 4 := by unfold bit_machine.STEP_BACK; decide

theorem Internal.loop_cont {α β : Type} {body : α → RustM (ControlFlow α β)} {x x' : α}
    (h : body x = ok (.cont x')) : loop body x = loop body x' := by
  conv => lhs; rw [loop.eq_def]
  rw [h]

theorem Internal.loop_done {α β : Type} {body : α → RustM (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (.done y)) : loop body x = ok y := by
  conv => lhs; rw [loop.eq_def]
  rw [h]

theorem Internal.u32_ne_of_val_ne {a b : Std.U32} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg UScalar.val heq)

theorem Internal.slice_set_get {α : Type} (s : Slice α) (idx : Std.Usize) (v : α)
    {j : Nat} (hj : j < (s.set idx v).length) :
    (s.set idx v).val[j]'hj =
      if idx.val = j then v else s.val[j]'(by rw [Slice.set_length] at hj; exact hj) := by
  by_cases h : idx.val = j <;> simp [Slice.set_val_eq, h]

theorem Internal.u32_checked_sub_spec (x y : Std.U32) :
    ∃ o, core.num.U32.checked_sub x y = ok o ∧
      if y.val ≤ x.val then ∃ w, o = core.option.Option.Some w ∧ w.val = x.val - y.val
      else o = core.option.Option.None := by
  unfold core.num.U32.checked_sub core.num.U32.overflowing_sub
    rust_primitives.arithmetic.overflowing_sub_u32 uoverflowing_sub
  simp only [bind_tc_ok]
  by_cases hle : y.val ≤ x.val
  · have hnotlt : ¬ (x.val < y.val) := by omega
    simp only [hnotlt, decide_false, ↓reduceIte, hle]
    refine ⟨core.option.Option.Some ⟨x.bv - y.bv⟩, rfl, ⟨x.bv - y.bv⟩, rfl, ?_⟩
    change (x.bv - y.bv).toNat = x.val - y.val
    rw [BitVec.toNat_sub]
    have hx := x.hBounds; have hy := y.hBounds
    change x.val < 2 ^ 32 at hx; change y.val < 2 ^ 32 at hy
    change (2 ^ 32 - y.val + x.val) % 2 ^ 32 = x.val - y.val; omega
  · have hlt : x.val < y.val := by omega
    simp only [hlt, decide_true, ↓reduceIte, hle]
    exact ⟨core.option.Option.None, rfl, rfl⟩

private theorem u32_mul_ok {x y : Std.U32} (h : x.val * y.val ≤ U32.max) :
    ∃ z, (x * y) = ok z ∧ z.val = x.val * y.val :=
  WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)

theorem Internal.usize_sub_ok {x y : Std.Usize} (h : y.val ≤ x.val) :
    ∃ z, (x - y) = ok z ∧ z.val = x.val - y.val :=
  WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)

private theorem max_spec (a b : Std.U32) :
    ∃ r, bit_machine.max a b = ok r ∧ r.val = max a.val b.val := by
  unfold bit_machine.max
  by_cases h : a > b
  · have : b.val < a.val := by simpa using h
    exact ⟨a, by simp [h], by omega⟩
  · have : a.val ≤ b.val := by simp at h; omega
    exact ⟨b, by simp [h], by omega⟩

theorem Internal.inc_spec (x : Std.U32) :
    ∃ res, bit_machine.inc x = ok res ∧
      if x.val + 1 ≤ U32.max then ∃ y, res = core.result.Result.Ok y ∧ y.val = x.val + 1
      else res = core.result.Result.Err bit_machine.ExecError.OutOfBounds := by
  unfold bit_machine.inc
  obtain ⟨o, ho, hspec⟩ := u32_checked_add_spec x 1#u32
  rw [ho, bind_tc_ok]; change (if x.val + 1 ≤ U32.max then _ else _) at hspec
  split at hspec
  · obtain ⟨y, rfl, hy⟩ := hspec
    exact ⟨_, rfl, by rw [if_pos ‹_›]; exact ⟨y, rfl, hy⟩⟩
  · subst hspec; exact ⟨_, rfl, by rw [if_neg ‹_›]⟩

/-! ### 1. Bit-level primitives and CMR-bits bridge -/

theorem get_bit_refines (cells : Slice Std.U8) (pos : Std.U32) :
    bit_machine.get_bit cells pos =
      if pos.val < 8 * cells.length then
        ok (core.result.Result.Ok (if bitAt cells pos.val then 1#u8 else 0#u8))
      else
        ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds) := by
  unfold bit_machine.get_bit; rw [read_bit_refines]; split <;> rfl

theorem get_bit_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, bit_machine.get_bit cells pos = ok res := by
  rw [get_bit_refines]; split <;> exact ⟨_, rfl⟩

theorem set_bit_refines (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', bit_machine.set_bit cells pos bit = ok (res, cells') ∧
      if pos.val < 8 * cells.length then
        res = core.result.Result.Ok () ∧
        cells'.length = cells.length ∧
        bitAt cells' pos.val = (bit.val % 2 == 1) ∧
        ∀ q, q ≠ pos.val → bitAt cells' q = bitAt cells q
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧
        cells' = cells := by
  unfold bit_machine.set_bit
  obtain ⟨r, out, hr, hs⟩ := write_bit_refines cells pos bit
  rw [hr, bind_tc_ok]
  split at hs
  · obtain ⟨rfl, hs⟩ := hs; exact ⟨_, _, rfl, by rw [if_pos ‹_›]; exact ⟨rfl, hs⟩⟩
  · obtain ⟨rfl, rfl⟩ := hs; exact ⟨_, _, rfl, by rw [if_neg ‹_›]; exact ⟨rfl, rfl⟩⟩

theorem set_bit_total (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', bit_machine.set_bit cells pos bit = ok (res, cells') :=
  let ⟨r, c, h, _⟩ := set_bit_refines cells pos bit; ⟨r, c, h⟩

private theorem copy_bits_loop_total (cells : Slice Std.U8) (src_end dst_end s d : Std.U32) :
    ∃ res cells', bit_machine.copy_bits_loop cells src_end dst_end s d = ok (res, cells') := by
  have hspec : bit_machine.copy_bits_loop cells src_end dst_end s d ⦃ fun _ => True ⦄ := by
    unfold bit_machine.copy_bits_loop
    apply loop.spec_decr_nat (measure := fun (_, sK, _) => src_end.val - sK.val) (inv := fun _ => True)
    · rintro ⟨cK, sK, dK⟩ _
      unfold bit_machine.copy_bits_loop.body
      by_cases hs : sK < src_end
      · by_cases hd : dK < dst_end
        · simp only [hs, hd, ↓reduceIte]
          obtain ⟨r, hr⟩ := get_bit_total cK sK; rw [hr, bind_tc_ok]
          cases r with
          | Err _ => simp [WP.spec_ok]
          | Ok b =>
            obtain ⟨r1, c1, hr1⟩ := set_bit_total cK dK b; simp only [hr1, bind_tc_ok]
            cases r1 with
            | Err _ => simp [WP.spec_ok]
            | Ok _ =>
              obtain ⟨s1, hs1, hs1v⟩ := u32_succ_of_lt hs
              obtain ⟨d1, hd1, _⟩ := u32_succ_of_lt hd
              have : sK.val < src_end.val := hs
              simp [hs1, hd1, WP.spec_ok]; omega
        · simp [hs, hd, WP.spec_ok]
      · simp [hs, WP.spec_ok]
    · trivial
  obtain ⟨⟨r, c⟩, h, _⟩ := WP.spec_imp_exists hspec; exact ⟨r, c, h⟩

theorem copy_bits_total (cells : Slice Std.U8) (src dst len : Std.U32) :
    ∃ res cells', bit_machine.copy_bits cells src dst len = ok (res, cells') := by
  unfold bit_machine.copy_bits
  obtain ⟨o, ho, _⟩ := u32_checked_add_spec src len; rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some e =>
    dsimp only
    obtain ⟨o1, ho1, _⟩ := u32_checked_add_spec dst len; rw [ho1, bind_tc_ok]
    cases o1 with
    | none => exact ⟨_, _, rfl⟩
    | some e1 =>
      simp only [slice_len_ok, bits_fit_refines, bind_tc_ok]
      split; · split; exact copy_bits_loop_total cells e e1 src dst; exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩

-- Both extracted loops have the same transition. In-place copies read
-- the current buffer, external copies always read the original source.
private def copyWith (read : Slice Std.U8 → Slice Std.U8) (cells : Slice Std.U8)
    (src dst len : Std.U32) : RustM (core.result.Result Unit bit_machine.ExecError × Slice Std.U8) := do
  let o ← core.num.U32.checked_add src len
  match o with
  | .None => ok (.Err .OutOfBounds, cells)
  | .Some e =>
    let o1 ← core.num.U32.checked_add dst len
    match o1 with
    | .None => ok (.Err .OutOfBounds, cells)
    | .Some e1 =>
      let b ← jets.bits_fit (Slice.len (read cells)) e
      if b then
        let b1 ← jets.bits_fit (Slice.len cells) e1
        if b1 then
          loop (fun (c, s, d) => bit_machine.copy_from_buf_loop.body (read c) e e1 c s d) (cells, src, dst)
        else ok (.Err .OutOfBounds, cells)
      else ok (.Err .OutOfBounds, cells)

-- Expand to the same public postcondition for both source readers.
local macro "copy_result " run:term:max " from " input:term:max src:ident
    " into " cells:ident dst:ident " for " len:ident : term =>
  `(∃ res cells', $run = ok (res, cells') ∧
    if ($src).val + ($len).val ≤ 8 * ($input).length ∧
       ($dst).val + ($len).val ≤ 8 * ($cells).length ∧
       ($src).val + ($len).val ≤ U32.max ∧ ($dst).val + ($len).val ≤ U32.max then
      res = core.result.Result.Ok () ∧ cells'.length = ($cells).length ∧
      (∀ k, k < ($len).val → bitAt cells' (($dst).val + k) = bitAt $input (($src).val + k)) ∧
      (∀ q, ¬ (($dst).val ≤ q ∧ q < ($dst).val + ($len).val) → bitAt cells' q = bitAt $cells q)
    else res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧ cells' = $cells)

private theorem copyWith_refines (read : Slice Std.U8 → Slice Std.U8)
    (cells : Slice Std.U8) (src dst len : Std.U32)
    (stable : ∀ (c : Slice Std.U8) (i : Nat), c.length = cells.length → src.val ≤ i → i < src.val + len.val →
      (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + (i - src.val)) → bitAt c q = bitAt cells q) →
      (read c).length = (read cells).length ∧ bitAt (read c) i = bitAt (read cells) i) :
    copy_result (copyWith read cells src dst len) from (read cells) src into cells dst for len := by
  unfold copyWith
  obtain ⟨o, ho, hos⟩ := u32_checked_add_spec src len; rw [ho, bind_tc_ok]
  by_cases hsu : src.val + len.val ≤ U32.max
  · rw [if_pos hsu] at hos; obtain ⟨e, rfl, he⟩ := hos; dsimp only
    obtain ⟨o1, ho1, ho1s⟩ := u32_checked_add_spec dst len; rw [ho1, bind_tc_ok]
    by_cases hdu : dst.val + len.val ≤ U32.max
    · rw [if_pos hdu] at ho1s; obtain ⟨e1, rfl, he1⟩ := ho1s; dsimp only
      simp only [bits_fit_refines, Slice.len_val, bind_tc_ok]
      by_cases hsf : e.val ≤ 8 * (read cells).length
      · by_cases hdf : e1.val ≤ 8 * cells.length
        · simp only [hsf, hdf, decide_true, ↓reduceIte]
          have hspec :
              loop (fun (c, s, d) => bit_machine.copy_from_buf_loop.body (read c) e e1 c s d)
                (cells, src, dst) ⦃ fun (res, cells') =>
              res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
              (∀ k, k < len.val → bitAt cells' (dst.val + k) = bitAt (read cells) (src.val + k)) ∧
              (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + len.val) → bitAt cells' q = bitAt cells q) ⦄ := by
            apply loop.spec_decr_nat (measure := fun (_, sK, _) => e.val - sK.val)
              (inv := fun (cK, sK, dK) =>
                cK.length = cells.length ∧ src.val ≤ sK.val ∧ sK.val ≤ e.val ∧
                dK.val = dst.val + (sK.val - src.val) ∧
                (∀ k, k < sK.val - src.val → bitAt cK (dst.val + k) = bitAt (read cells) (src.val + k)) ∧
                (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + (sK.val - src.val)) → bitAt cK q = bitAt cells q))
            · rintro ⟨cK, sK, dK⟩ ⟨hlK, hsg, hsl, hdeq, hcp, hpr⟩
              apply WP.exists_imp_spec; unfold bit_machine.copy_from_buf_loop.body
              by_cases hlt : sK < e
              · have hlt' : sK.val < e.val := hlt
                have hdlt : dK < e1 := show dK.val < e1.val by omega
                simp only [hlt, hdlt, ↓reduceIte]
                obtain ⟨hlen, hread⟩ := stable cK sK.val hlK hsg (by omega) hpr
                have hget : bit_machine.get_bit (read cK) sK =
                    ok (core.result.Result.Ok (if bitAt (read cK) sK.val then 1#u8 else 0#u8)) := by
                  rw [get_bit_refines, if_pos (by omega)]
                set bv : Std.U8 := if bitAt (read cK) sK.val then 1#u8 else 0#u8
                obtain ⟨r1, c1, hr1, hr1s⟩ := set_bit_refines cK dK bv
                rw [if_pos (by omega)] at hr1s; obtain ⟨rfl, hl1, hbd, hbo⟩ := hr1s
                obtain ⟨s1, hs1, hs1v⟩ := u32_succ_of_lt hlt
                obtain ⟨d1, hd1, hd1v⟩ := u32_succ_of_lt hdlt
                refine ⟨.cont (c1, s1, d1), by simp only [hget, hr1, hs1, hd1, bind_tc_ok]; rfl, ?_⟩
                dsimp only
                have hbv : (bv.val % 2 == 1) = bitAt (read cells) sK.val := by
                  rw [← hread]; cases h : bitAt (read cK) sK.val <;> simp [bv, h]
                refine ⟨⟨by omega, by omega, by omega, by omega, fun k hk => ?_, fun q hq => ?_⟩, by omega⟩
                · by_cases hl : k = sK.val - src.val
                  · rw [show dst.val + k = dK.val by omega, show src.val + k = sK.val by omega, hbd, hbv]
                  · rw [hbo _ (by omega)]; exact hcp k (by omega)
                · rw [hbo _ (by omega)]; exact hpr q (by omega)
              · have : sK.val = e.val := by simp at hlt; omega
                exact ⟨.done (core.result.Result.Ok (), cK), by simp [hlt],
                  rfl, hlK, fun k hk => hcp k (by omega), fun q hq => hpr q (by omega)⟩
            · exact ⟨rfl, Nat.le_refl _, by omega, by omega, fun _ h => by omega, fun _ _ => rfl⟩
          obtain ⟨⟨r, c'⟩, hl, hp⟩ := WP.spec_imp_exists hspec
          exact ⟨r, c', hl, by rw [if_pos (by omega)]; exact hp⟩
        · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
            by simp [hsf, hdf], by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
      · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
          by simp [hsf], by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
    · rw [if_neg hdu] at ho1s; subst ho1s
      exact ⟨_, _, rfl, by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
  · rw [if_neg hsu] at hos; subst hos
    exact ⟨_, _, rfl, by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩

theorem copy_bits_refines (cells : Slice Std.U8) (src dst len : Std.U32)
    (hdisj : dst.val ≤ src.val ∨ src.val + len.val ≤ dst.val) :
    copy_result (bit_machine.copy_bits cells src dst len) from cells src into cells dst for len := by
  simpa only [bit_machine.copy_bits, slice_len_ok, bind_tc_ok, bit_machine.copy_bits_loop, copyWith] using!
    copyWith_refines id cells src dst len (fun _ i hl _ _ hp => ⟨hl, hp i (by omega)⟩)

theorem copy_from_buf_refines
    (dst_cells : Slice Std.U8) (dst_bit : Std.U32)
    (src_buf : Slice Std.U8) (src_bit len : Std.U32) :
    copy_result (bit_machine.copy_from_buf dst_cells dst_bit src_buf src_bit len)
      from src_buf src_bit into dst_cells dst_bit for len := by
  simpa only [bit_machine.copy_from_buf, slice_len_ok, bind_tc_ok, bit_machine.copy_from_buf_loop, copyWith] using!
    copyWith_refines (fun _ => src_buf) dst_cells src_bit dst_bit len (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩)

theorem copy_from_buf_total
    (dst_cells : Slice Std.U8) (dst_bit : Std.U32)
    (src_buf : Slice Std.U8) (src_bit len : Std.U32) :
    ∃ res dst_cells',
      bit_machine.copy_from_buf dst_cells dst_bit src_buf src_bit len = ok (res, dst_cells') :=
  let ⟨r, c, h, _⟩ := copy_from_buf_refines dst_cells dst_bit src_buf src_bit len; ⟨r, c, h⟩

theorem write_bytes_bits_refines
    (cells : Slice Std.U8) (dst : Std.U32) (bytes : Slice Std.U8) :
    ∃ res cells', bit_machine.write_bytes_bits cells dst bytes = ok (res, cells') ∧
      if dst.val + 8 * bytes.length ≤ 8 * cells.length ∧
         dst.val + 8 * bytes.length ≤ U32.max then
        res = core.result.Result.Ok () ∧
        cells'.length = cells.length ∧
        (∀ k, k < 8 * bytes.length → bitAt cells' (dst.val + k) = bitAt bytes k) ∧
        (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + 8 * bytes.length) →
          bitAt cells' q = bitAt cells q)
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧
        cells' = cells := by
  unfold bit_machine.write_bytes_bits
  obtain ⟨i1, hi1, hi1v⟩ := u32_div_ok core.num.U32.MAX (y := 8#u32) (by decide)
  simp only [slice_len_ok, hi1, lift, bind_tc_ok]
  have hc1 : (UScalar.cast .Usize i1).val = 536870911 := by
    rw [U32.cast_Usize_val_eq, hi1v, u32_max_val]; rfl
  by_cases hgt : Slice.len bytes > UScalar.cast .Usize i1
  · have : 536870911 < bytes.length := by
      have h : (UScalar.cast .Usize i1).val < (Slice.len bytes).val := hgt
      rw [Slice.len_val, hc1] at h; exact h
    exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
      by simp [hgt], by rw [if_neg (by rw [u32_max_eq]; omega)]; exact ⟨rfl, rfl⟩⟩
  · simp only [hgt, ↓reduceIte]
    have hle : bytes.length ≤ 536870911 := by
      have h : ¬ ((UScalar.cast .Usize i1).val < (Slice.len bytes).val) := hgt
      rw [Slice.len_val, hc1] at h; omega
    have hc2 : (UScalar.cast .U32 (Slice.len bytes)).val = bytes.length := by
      rw [← Slice.len_val]
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      change (Slice.len bytes).val < 2 ^ 32; rw [Slice.len_val]; omega
    obtain ⟨i4, hi4, hi4v⟩ := u32_mul_ok (x := UScalar.cast .U32 (Slice.len bytes)) (y := 8#u32)
      (by rw [hc2, u32_max_eq]; change bytes.length * 8 ≤ 4294967295; omega)
    have hi4eq : i4.val = 8 * bytes.length := by rw [hi4v, hc2]; change bytes.length * 8 = _; omega
    rw [hi4, bind_tc_ok]
    obtain ⟨res, c', hcp, hsp⟩ := copy_from_buf_refines cells dst bytes 0#u32 i4
    refine ⟨res, c', hcp, ?_⟩
    have h0 : (0#u32).val = 0 := rfl
    have hiff : ((0#u32).val + i4.val ≤ 8 * bytes.length ∧ dst.val + i4.val ≤ 8 * cells.length ∧
        (0#u32).val + i4.val ≤ U32.max ∧ dst.val + i4.val ≤ U32.max) ↔
        (dst.val + 8 * bytes.length ≤ 8 * cells.length ∧ dst.val + 8 * bytes.length ≤ U32.max) := by
      rw [h0, hi4eq, u32_max_eq]; omega
    by_cases hc : dst.val + 8 * bytes.length ≤ 8 * cells.length ∧ dst.val + 8 * bytes.length ≤ U32.max
    · rw [if_pos (hiff.mpr hc)] at hsp; rw [if_pos hc]
      obtain ⟨rfl, hl, hb, hp⟩ := hsp
      exact ⟨rfl, hl, fun k hk => by simpa only [h0, Nat.zero_add] using hb k (by omega),
        fun q hq => hp q (by omega)⟩
    · rw [if_neg (fun h => hc (hiff.mp h))] at hsp; rwa [if_neg hc]

theorem write_bytes_bits_total
    (cells : Slice Std.U8) (dst : Std.U32) (bytes : Slice Std.U8) :
    ∃ res cells', bit_machine.write_bytes_bits cells dst bytes = ok (res, cells') :=
  let ⟨r, c, h, _⟩ := write_bytes_bits_refines cells dst bytes; ⟨r, c, h⟩

theorem hash256_bytes_match_encode (h : Simplicity.Hash256) (arr : Array Std.U8 32#usize)
    (hbytes : toBytesList arr = h.toBytes) :
    CellsMatch (Array.to_slice arr) 0
      (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv 8).invFun h.toBitVec)) := by
  intro k hk b hget
  have hlen := Simplicity.BitMachine.encode_word_length 8 h.toBitVec
  have hk256 : k < 256 := by omega
  rw [List.getElem?_eq_getElem hk, Simplicity.BitMachine.encode_wordEquiv_bit 8 h.toBitVec k hk256,
    Option.some.injEq, Option.some.injEq] at hget; subst hget
  have hdiv : k / 8 < (Array.to_slice arr).length := by
    simp only [Array.to_slice, Slice.length, arr.property]; change k / 8 < 32; omega
  simp only [Nat.zero_add, bitAt, hdiv, ↓reduceDIte]
  have hbyte : ((Array.to_slice arr).val[k / 8]'hdiv).bv = h.toBytes[k / 8]'(by rw [h.toBytes_length]; omega) := by
    have h1 : (toBytesList arr)[k / 8]'(by rw [toBytesList_length]; change k / 8 < 32; omega) =
        h.toBytes[k / 8]'(by rw [h.toBytes_length]; omega) := by simp [hbytes]
    simpa only [toBytesList, List.getElem_map, Array.to_slice] using h1
  rw [hbyte, ← hash256_toBitVec_byte h (k / 8) (by omega) (k % 8) (by omega), Nat.div_add_mod]

/-! ### 2. Fuel bound `execSteps`, payloads `PayloadsWf`, and jet compatibility -/

def execSteps {J : Simplicity.Ty → Simplicity.Ty → Type} :
    {A B : Simplicity.Ty} → Simplicity.Term J A B → Nat
  | _, _, .iden | _, _, .unit | _, _, .witness _ | _, _, .fail _ _
  | _, _, .word _ _ | _, _, .jet _ => 1
  | _, _, .injl t | _, _, .injr t | _, _, .take t => 1 + execSteps t
  | _, _, .drop t | _, _, .assertl t _ | _, _, .assertr _ t => 2 + execSteps t
  | _, _, .case s t => 2 + max (execSteps s) (execSteps t)
  | _, _, .pair s t => 1 + execSteps s + execSteps t
  | _, _, .comp s t => 3 + execSteps s + execSteps t
  | _, _, .disconnect s t => 5 + execSteps s + execSteps t

theorem execSteps_pos {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    1 ≤ execSteps t := by
  induction t <;> simp only [execSteps] <;> omega

@[simp] theorem execSteps_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    execSteps (castTerm hA hB t) = execSteps t := by subst hA; subst hB; rfl

@[simp] theorem translate_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    (js : Simplicity.JetSem J Env) (env : Env)
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.BitMachine.translate js env (castTerm hA hB t) =
      Simplicity.BitMachine.translate js env t := by subst hA; subst hB; rfl

structure PayloadsWf
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {tyLen : Nat} (tyDenote : Fin tyLen → Simplicity.Ty)
    (nodes : Slice node.Node) (nodeLen : Nat)
    (srcIdx tgtIdx : Fin nodeLen → Fin tyLen)
    (denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i)))
    (witness_bits word_bits : Slice Std.U8) : Prop where
  witness_wf : ∀ (i : Fin nodeLen) (hi : i.val < nodes.length)
    (b : (tyDenote (tgtIdx i)).Sem),
    (nodes.val[i.val]'hi).op = node.OP_WITNESS →
    denote i = .witness b →
    let nd := nodes.val[i.val]'hi
    nd.right.val = (tyDenote (tgtIdx i)).bitSize ∧
    nd.left.val + nd.right.val ≤ 8 * witness_bits.length ∧
    nd.left.val + nd.right.val ≤ U32.max ∧
    CellsMatch witness_bits nd.left.val (Simplicity.BitMachine.encode b)
  word_wf : ∀ (i : Fin nodeLen) (hi : i.val < nodes.length)
    (n : Nat) (w : BitVec (2 ^ n))
    (hsrc : Simplicity.Ty.unit = tyDenote (srcIdx i))
    (htgt : Simplicity.Ty.word n = tyDenote (tgtIdx i)),
    (nodes.val[i.val]'hi).op = node.OP_WORD →
    denote i = castTerm hsrc htgt (.word n w) →
    let nd := nodes.val[i.val]'hi
    nd.left.val + 2 ^ n ≤ 8 * word_bits.length ∧
    nd.left.val + 2 ^ n ≤ U32.max ∧
    CellsMatch word_bits nd.left.val
      (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv n).invFun w))

structure JetCompatible (profile : bit_machine.Environment)
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    (js : Simplicity.JetSem J Env) (env : Env)
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32) : Prop where
  in_bits : ∀ {A B : Simplicity.Ty} (j : J A B),
    ∃ n : Std.U32, bit_machine.input_width profile (jetId j) = ok (core.result.Result.Ok n) ∧ n.val = A.bitSize
  out_bits : ∀ {A B : Simplicity.Ty} (j : J A B),
    ∃ n : Std.U32, bit_machine.output_width profile (jetId j) = ok (core.result.Result.Ok n) ∧ n.val = B.bitSize
  exec : ∀ {A B : Simplicity.Ty} (j : J A B) (cells : Slice Std.U8) (r w : Std.U32) (a : A.Sem),
    r.val + A.bitSize ≤ min (8 * cells.length) U32.max →
    w.val + B.bitSize ≤ min (8 * cells.length) U32.max →
    CellsMatch cells r.val (Simplicity.BitMachine.encode a) →
    ∃ res cells',
      bit_machine.dispatch profile (jetId j) cells r w = ok (res, cells') ∧
      match js.sem j env a with
      | none => res = core.result.Result.Err jets.JetError.Failed ∧ cells' = cells
      | some b =>
          (∃ n : Std.U32, res = core.result.Result.Ok n ∧ n.val = B.bitSize) ∧
          cells'.length = cells.length ∧
          CellsMatch cells' w.val (Simplicity.BitMachine.encode b) ∧
          ∀ q, (q < w.val ∨ w.val + B.bitSize ≤ q) → bitAt cells' q = bitAt cells q

abbrev CoreJetCompatible {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    (js : Simplicity.JetSem J Env) (env : Env)
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32) :=
  JetCompatible .Core js env jetId

theorem CoreJetCompatible.empty {Env : Type} (env : Env) :
    CoreJetCompatible (Simplicity.JetSem.empty (Env := Env)) env (fun j => nomatch j) where
  in_bits j := nomatch j
  out_bits j := nomatch j
  exec j := nomatch j

theorem CoreJetCompatible.coreJet :
    CoreJetCompatible Simplicity.CoreJet.jetSem () coreJetId where
  in_bits j := ⟨_, core_jet_in_bits_refines j, rfl⟩
  out_bits j := ⟨_, core_jet_out_bits_refines j, rfl⟩
  exec j cells r w a hr hw hin := by
    obtain ⟨res, c', hrun, hpost⟩ := exec_core_jet_refines j cells r w a hr hw hin
    refine ⟨res, c', hrun, ?_⟩
    cases he : Simplicity.CoreJet.eval j a with
    | none => simpa only [Simplicity.CoreJet.jetSem, he] using hpost
    | some b =>
      simp only [Simplicity.CoreJet.jetSem, he] at hpost ⊢
      obtain ⟨rfl, hl, hcm, hpr⟩ := hpost
      exact ⟨⟨_, rfl, rfl⟩, hl, hcm, hpr⟩

theorem coreJetCosts_wf :
    JetCostsWf coreJetId Simplicity.CoreJet.jetCost (Array.to_slice jets.catalog.CORE_JET_COSTS) := by
  intro A B j
  have hlen : (Array.to_slice jets.catalog.CORE_JET_COSTS).length = 368 := by
    simp only [Array.to_slice, Slice.length, jets.catalog.CORE_JET_COSTS.property]; decide
  exact ⟨by rw [hlen, coreJetId_val]; exact coreJet_lt j,
    by simpa only [Array.to_slice, coreJetId_val, Simplicity.CoreJet.jetCost] using core_jet_costs_getElem j⟩

/-! ### 3. State refinement (`RefinesState`) -/

/-- Alignment between a concrete read frame descriptor and `Simplicity.BitMachine.ReadFrame`. -/
structure ReadFrameMatches (cells : Slice Std.U8) (f : bit_machine.Frame)
    (rf : Simplicity.BitMachine.ReadFrame) : Prop where
  cursor_eq : f.start.val + rf.prevData.length = f.cursor.val
  end_eq : f.cursor.val + rf.nextData.length = f.«end».val
  pad_zero : f._pad = 0#u32
  cells_match : CellsMatch cells f.start.val (rf.prevData.reverse ++ rf.nextData)

/-- Alignment between a concrete write frame descriptor and `Simplicity.BitMachine.WriteFrame`. -/
structure WriteFrameMatches (cells : Slice Std.U8) (f : bit_machine.Frame)
    (wf : Simplicity.BitMachine.WriteFrame) : Prop where
  cursor_eq : f.start.val + wf.writeData.length = f.cursor.val
  end_eq : f.cursor.val + wf.writeEmpty = f.«end».val
  pad_zero : f._pad = 0#u32
  cells_match : CellsMatch cells f.start.val wf.writeData.reverse

def FramesDisjoint (f₁ f₂ : bit_machine.Frame) : Prop :=
  f₁.«end».val ≤ f₂.start.val ∨ f₂.«end».val ≤ f₁.start.val

theorem FramesDisjoint.symm {f₁ f₂ : bit_machine.Frame} (h : FramesDisjoint f₁ f₂) :
    FramesDisjoint f₂ f₁ := h.elim Or.inr Or.inl

theorem ReadFrameMatches.size_eq {cells : Slice Std.U8} {f : bit_machine.Frame}
    {rf : Simplicity.BitMachine.ReadFrame} (h : ReadFrameMatches cells f rf) :
    f.start.val + Simplicity.BitMachine.readSize rf = f.«end».val := by
  simp only [Simplicity.BitMachine.readSize]; have := h.cursor_eq; have := h.end_eq; omega

theorem WriteFrameMatches.size_eq {cells : Slice Std.U8} {f : bit_machine.Frame}
    {wf : Simplicity.BitMachine.WriteFrame} (h : WriteFrameMatches cells f wf) :
    f.start.val + Simplicity.BitMachine.writeSize wf = f.«end».val := by
  simp only [Simplicity.BitMachine.writeSize]; have := h.cursor_eq; have := h.end_eq; omega

theorem ReadFrameMatches.cells_next {cells : Slice Std.U8} {f : bit_machine.Frame}
    {rf : Simplicity.BitMachine.ReadFrame} (h : ReadFrameMatches cells f rf) :
    CellsMatch cells f.cursor.val rf.nextData := by
  have hr := h.cells_match.append_right; rwa [List.length_reverse, h.cursor_eq] at hr

theorem ReadFrameMatches.congr_cells {cells cells' : Slice Std.U8} {f : bit_machine.Frame}
    {rf : Simplicity.BitMachine.ReadFrame}
    (heq : ∀ q, f.start.val ≤ q → q < f.«end».val → bitAt cells' q = bitAt cells q)
    (h : ReadFrameMatches cells f rf) : ReadFrameMatches cells' f rf :=
  ⟨h.cursor_eq, h.end_eq, h.pad_zero, h.cells_match.congr_range fun k hk => by
    rw [List.length_append, List.length_reverse] at hk
    have := h.cursor_eq; have := h.end_eq; exact heq (f.start.val + k) (by omega) (by omega)⟩

theorem WriteFrameMatches.congr_cells {cells cells' : Slice Std.U8} {f : bit_machine.Frame}
    {wf : Simplicity.BitMachine.WriteFrame}
    (heq : ∀ q, f.start.val ≤ q → q < f.cursor.val → bitAt cells' q = bitAt cells q)
    (h : WriteFrameMatches cells f wf) : WriteFrameMatches cells' f wf :=
  ⟨h.cursor_eq, h.end_eq, h.pad_zero, h.cells_match.congr_range fun k hk => by
    rw [List.length_reverse] at hk; have := h.cursor_eq; exact heq (f.start.val + k) (by omega) (by omega)⟩

/-- Full BitMachine state refinement: frame stacks, cursors, cell top, and frame disjointness. -/
structure RefinesState
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (regs : bit_machine.Regs) (s : Simplicity.BitMachine.RunState) : Prop where
  read_len_eq : regs.read_len.val = s.inactiveReadFrames.length + 1
  write_len_eq : regs.write_len.val = s.inactiveWriteFrames.length + 1
  read_len_le : regs.read_len.val ≤ read_frames.length
  write_len_le : regs.write_len.val ≤ write_frames.length
  cell_top_eq : regs.cell_top.val = Simplicity.BitMachine.runStateCells s
  cell_top_le : regs.cell_top.val ≤ 8 * cells.length
  active_read :
    ReadFrameMatches cells
      (read_frames.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < read_frames.length by omega))
      s.activeReadFrame
  inactive_reads : ∀ (j : Nat) (hj : j < regs.read_len.val - 1),
    ReadFrameMatches cells
      (read_frames.val[j]'(show j < read_frames.length by omega))
      (s.inactiveReadFrames[regs.read_len.val - 2 - j]'(by omega))
  active_write :
    WriteFrameMatches cells
      (write_frames.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < write_frames.length by omega))
      s.activeWriteFrame
  inactive_writes : ∀ (j : Nat) (hj : j < regs.write_len.val - 1),
    WriteFrameMatches cells
      (write_frames.val[j]'(show j < write_frames.length by omega))
      (s.inactiveWriteFrames[regs.write_len.val - 2 - j]'(by omega))
  read_end_le : ∀ (j : Nat) (hj : j < regs.read_len.val),
    (read_frames.val[j]'(show j < read_frames.length by omega)).«end».val ≤ regs.cell_top.val
  write_end_le : ∀ (j : Nat) (hj : j < regs.write_len.val),
    (write_frames.val[j]'(show j < write_frames.length by omega)).«end».val ≤ regs.cell_top.val
  read_disjoint : ∀ (i j : Nat) (hi : i < regs.read_len.val) (hj : j < regs.read_len.val),
    i ≠ j → FramesDisjoint
      (read_frames.val[i]'(show i < read_frames.length by omega))
      (read_frames.val[j]'(show j < read_frames.length by omega))
  write_disjoint : ∀ (i j : Nat) (hi : i < regs.write_len.val) (hj : j < regs.write_len.val),
    i ≠ j → FramesDisjoint
      (write_frames.val[i]'(show i < write_frames.length by omega))
      (write_frames.val[j]'(show j < write_frames.length by omega))
  rw_disjoint : ∀ (i j : Nat) (hi : i < regs.read_len.val) (hj : j < regs.write_len.val),
    FramesDisjoint
      (read_frames.val[i]'(show i < read_frames.length by omega))
      (write_frames.val[j]'(show j < write_frames.length by omega))

theorem RefinesState.frames_eq {cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState} (h : RefinesState cells rf wf regs s) :
    regs.read_len.val + regs.write_len.val = Simplicity.BitMachine.runStateFrames s := by
  simp only [Simplicity.BitMachine.runStateFrames]
  have := h.read_len_eq; have := h.write_len_eq; omega

theorem RefinesState.with_stack_len {cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState} (sl : Std.U32)
    (h : RefinesState cells rf wf regs s) :
    RefinesState cells rf wf { regs with stack_len := sl } s :=
  ⟨h.read_len_eq, h.write_len_eq, h.read_len_le, h.write_len_le, h.cell_top_eq, h.cell_top_le,
   h.active_read, h.inactive_reads, h.active_write, h.inactive_writes, h.read_end_le,
   h.write_end_le, h.read_disjoint, h.write_disjoint, h.rw_disjoint⟩

theorem RefinesState.advance_write
    {cells cells' : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    {regs : bit_machine.Regs} {s : Simplicity.BitMachine.RunState}
    (h : RefinesState cells rf wf regs s)
    (written : List Simplicity.BitMachine.Cell)
    (hn : written.length ≤ s.activeWriteFrame.writeEmpty)
    (hlen' : cells'.length = cells.length)
    (c : Std.U32) (idx : Std.Usize) (hidx : idx.val = regs.write_len.val - 1)
    (hc : c.val =
      (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
        have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val + written.length)
    (hmatch : CellsMatch cells'
      (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
        have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val written)
    (hpres : ∀ q,
      ¬ ((wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
            have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val ≤ q ∧
         q < (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
            have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val + written.length) →
      bitAt cells' q = bitAt cells q) :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
      have := h.write_len_eq; have := h.write_len_le; omega)
    RefinesState cells' rf (wf.set idx { w with cursor := c, _pad := 0#u32 }) regs
      { s with activeWriteFrame :=
          ⟨written.reverse ++ s.activeWriteFrame.writeData,
           s.activeWriteFrame.writeEmpty - written.length⟩ } := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := h.write_len_eq; omega
  have hr_pos : 1 ≤ regs.read_len.val := by have := h.read_len_eq; omega
  intro w; have hw_m : WriteFrameMatches cells w s.activeWriteFrame := h.active_write
  have hc' : c.val = w.cursor.val + written.length := hc
  have hpres' : ∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + written.length) → bitAt cells' q = bitAt cells q := hpres
  have hdisj_p : ∀ f, FramesDisjoint f w → ∀ q, f.start.val ≤ q → q < f.«end».val → bitAt cells' q = bitAt cells q :=
    fun f hd q h1 h2 => hpres' q (by have := hw_m.cursor_eq; have := hw_m.end_eq; rcases hd with hle | hge <;> omega)
  refine
    { read_len_eq := h.read_len_eq, write_len_eq := h.write_len_eq, read_len_le := h.read_len_le
      write_len_le := by rw [Slice.set_length]; exact h.write_len_le
      cell_top_eq := by
        rw [h.cell_top_eq]
        simp only [Simplicity.BitMachine.runStateCells, Simplicity.BitMachine.writeSize,
          List.length_append, List.length_reverse]; omega
      cell_top_le := by rw [hlen']; exact h.cell_top_le
      active_read := h.active_read.congr_cells (hdisj_p _ (h.rw_disjoint _ _ (by omega) (by omega)))
      inactive_reads := fun j hj => (h.inactive_reads j hj).congr_cells (hdisj_p _ (h.rw_disjoint _ _ (by omega) (by omega)))
      active_write := by
        rw [slice_set_get, if_pos hidx]
        refine ⟨by simp only [List.length_append, List.length_reverse]; have := hw_m.cursor_eq; omega,
          by dsimp only; have := hw_m.end_eq; omega, rfl, ?_⟩
        simp only [List.reverse_append, List.reverse_reverse]
        have hprev : CellsMatch cells' w.start.val s.activeWriteFrame.writeData.reverse :=
          hw_m.cells_match.congr_range fun k hk => by
            rw [List.length_reverse] at hk; exact hpres' _ (by have := hw_m.cursor_eq; omega)
        exact hprev.append (by rw [List.length_reverse, hw_m.cursor_eq]; exact hmatch)
      inactive_writes := fun j hj => by
        rw [slice_set_get, if_neg (by omega)]
        exact (h.inactive_writes j hj).congr_cells fun q h1 h2 =>
          hdisj_p _ (h.write_disjoint j _ (by omega) (by omega) (by omega)) q h1
            (by have := (h.inactive_writes j hj).end_eq; omega)
      read_end_le := h.read_end_le
      write_end_le := fun j hj => by
        rw [slice_set_get]; split
        · exact h.write_end_le (regs.write_len.val - 1) (by omega)
        · exact h.write_end_le j hj
      read_disjoint := h.read_disjoint
      write_disjoint := fun i j hi hj hne => by
        rw [slice_set_get, slice_set_get]; split <;> split
        · omega
        · exact h.write_disjoint (regs.write_len.val - 1) j (by omega) hj (by omega)
        · exact h.write_disjoint i (regs.write_len.val - 1) hi (by omega) (by omega)
        · exact h.write_disjoint i j hi hj hne
      rw_disjoint := fun i j hi hj => by
        rw [slice_set_get]; split
        · exact h.rw_disjoint i (regs.write_len.val - 1) hi (by omega)
        · exact h.rw_disjoint i j hi hj }

theorem RefinesState.move_read_cursor
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    {regs : bit_machine.Regs} {s : Simplicity.BitMachine.RunState}
    (h : RefinesState cells rf wf regs s) (rfNew : Simplicity.BitMachine.ReadFrame)
    (hrev : rfNew.prevData.reverse ++ rfNew.nextData = s.activeReadFrame.prevData.reverse ++ s.activeReadFrame.nextData)
    (hsize : Simplicity.BitMachine.readSize rfNew = Simplicity.BitMachine.readSize s.activeReadFrame)
    (c : Std.U32) (idx : Std.Usize) (hidx : idx.val = regs.read_len.val - 1)
    (hc : c.val =
      (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by
        have := h.read_len_eq; have := h.read_len_le; omega)).start.val + rfNew.prevData.length) :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by
      have := h.read_len_eq; have := h.read_len_le; omega)
    RefinesState cells (rf.set idx { r with cursor := c, _pad := 0#u32 }) wf regs
      { s with activeReadFrame := rfNew } := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := h.read_len_eq; omega
  intro r; have hr_m : ReadFrameMatches cells r s.activeReadFrame := h.active_read
  have hc' : c.val = r.start.val + rfNew.prevData.length := hc
  refine
    { read_len_eq := h.read_len_eq, write_len_eq := h.write_len_eq
      read_len_le := by rw [Slice.set_length]; exact h.read_len_le
      write_len_le := h.write_len_le
      cell_top_eq := by rw [h.cell_top_eq]; simp only [Simplicity.BitMachine.runStateCells, hsize]
      cell_top_le := h.cell_top_le
      active_read := by
        rw [slice_set_get, if_pos hidx]
        exact ⟨hc'.symm, by dsimp only; have := hr_m.size_eq; simp only [Simplicity.BitMachine.readSize] at hsize this; omega,
          rfl, by rw [hrev]; exact hr_m.cells_match⟩
      inactive_reads := fun j hj => by rw [slice_set_get, if_neg (by omega)]; exact h.inactive_reads j hj
      active_write := h.active_write, inactive_writes := h.inactive_writes
      read_end_le := fun j hj => by
        rw [slice_set_get]; split
        · exact h.read_end_le (regs.read_len.val - 1) (by omega)
        · exact h.read_end_le j hj
      write_end_le := h.write_end_le
      read_disjoint := fun i j hi hj hne => by
        rw [slice_set_get, slice_set_get]; split <;> split
        · omega
        · exact h.read_disjoint (regs.read_len.val - 1) j (by omega) hj (by omega)
        · exact h.read_disjoint i (regs.read_len.val - 1) hi (by omega) (by omega)
        · exact h.read_disjoint i j hi hj hne
      write_disjoint := h.write_disjoint
      rw_disjoint := fun i j hi hj => by
        rw [slice_set_get]; split
        · exact h.rw_disjoint (regs.read_len.val - 1) j (by omega) hj
        · exact h.rw_disjoint i j hi hj }

/-! ### 4. Internal machine helpers: exact specifications -/

private theorem top_spec (frames : Slice bit_machine.Frame) (len : Std.U32) :
    bit_machine.top frames len =
      if h0 : len.val = 0 then
        ok (core.result.Result.Err bit_machine.ExecError.FrameOrder)
      else if hge : len.val - 1 ≥ frames.length then
        ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds)
      else
        ok (core.result.Result.Ok (frames.val[len.val - 1]'(show len.val - 1 < frames.length by omega))) := by
  unfold bit_machine.top
  by_cases h0 : len.val = 0
  · simp [show len = 0#u32 from (u32_eq_iff _ _).mpr h0]
  · have hne : len ≠ 0#u32 := u32_ne_of_val_ne h0
    obtain ⟨i, hi, hiv⟩ := u32_sub_ok (x := len) (y := 1#u32) (by change 1 ≤ len.val; omega)
    have hcast : (UScalar.cast .Usize i).val = len.val - 1 := by rw [U32.cast_Usize_val_eq, hiv]; rfl
    simp only [h0, hne, ↓reduceDIte, ↓reduceIte, hi, lift, slice_len_ok, bind_tc_ok]
    by_cases hge : len.val - 1 ≥ frames.length
    · have hc : UScalar.cast .Usize i ≥ Slice.len frames := by
        show (Slice.len frames).val ≤ (UScalar.cast .Usize i).val; rw [Slice.len_val, hcast]; omega
      simp [hge, hc]
    · have hc : ¬ (UScalar.cast .Usize i ≥ Slice.len frames) := by
        show ¬ ((Slice.len frames).val ≤ (UScalar.cast .Usize i).val); rw [Slice.len_val, hcast]; omega
      simp [hge, hc, slice_index_eq frames hcast (show len.val - 1 < frames.val.length by show len.val - 1 < frames.length; omega)]

theorem Internal.top_ok {frames : Slice bit_machine.Frame} {len : Std.U32}
    (hpos : 1 ≤ len.val) (hle : len.val ≤ frames.length) :
    bit_machine.top frames len =
      ok (core.result.Result.Ok (frames.val[len.val - 1]'(show len.val - 1 < frames.length by omega))) := by
  rw [top_spec, dif_neg (by omega), dif_neg (by omega)]

theorem top_total (frames : Slice bit_machine.Frame) (len : Std.U32) :
    ∃ res, bit_machine.top frames len = ok res := by
  rw [top_spec]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

theorem Internal.set_top_ok {frames : Slice bit_machine.Frame} {len : Std.U32}
    (f : bit_machine.Frame) (hpos : 1 ≤ len.val) (hle : len.val ≤ frames.length) :
    ∃ idx : Std.Usize, idx.val = len.val - 1 ∧
      bit_machine.set_top frames len f = ok (core.result.Result.Ok (), frames.set idx f) := by
  unfold bit_machine.set_top
  have hne : len ≠ 0#u32 := u32_ne_of_val_ne (by change len.val ≠ 0; omega)
  obtain ⟨i, hi, hiv⟩ := u32_sub_ok (x := len) (y := 1#u32) (by change 1 ≤ len.val; omega)
  have hc : (UScalar.cast .Usize i).val = len.val - 1 := by rw [U32.cast_Usize_val_eq, hiv]; rfl
  have hng : ¬ (UScalar.cast .Usize i ≥ Slice.len frames) := by
    show ¬ ((Slice.len frames).val ≤ (UScalar.cast .Usize i).val); rw [Slice.len_val, hc]; omega
  refine ⟨UScalar.cast .Usize i, hc, ?_⟩
  simp only [hne, ↓reduceIte, hi, lift, slice_len_ok, hng, bind_tc_ok,
    slice_update_ok frames (UScalar.cast .Usize i) f (by omega)]

theorem Internal.set_top_total (frames : Slice bit_machine.Frame) (len : Std.U32) (f : bit_machine.Frame) :
    ∃ res frames', bit_machine.set_top frames len f = ok (res, frames') := by
  unfold bit_machine.set_top
  by_cases h0 : len = 0#u32
  · simp only [h0, ↓reduceIte]; exact ⟨_, _, rfl⟩
  · have hpos : 1 ≤ len.val := by by_contra h; exact h0 ((u32_eq_iff _ _).mpr (by change len.val = 0; omega))
    obtain ⟨i, hi, _⟩ := u32_sub_ok (x := len) (y := 1#u32) (by change 1 ≤ len.val; omega)
    simp only [h0, ↓reduceIte, hi, lift, slice_len_ok, bind_tc_ok]
    by_cases hge : UScalar.cast .Usize i ≥ Slice.len frames
    · simp only [hge, ↓reduceIte]; exact ⟨_, _, rfl⟩
    · have hlt : (UScalar.cast .Usize i).val < frames.length := by
        have : ¬ ((Slice.len frames).val ≤ (UScalar.cast .Usize i).val) := hge; rw [Slice.len_val] at this; omega
      simp only [hge, ↓reduceIte, slice_update_ok frames _ f hlt, bind_tc_ok]; exact ⟨_, _, rfl⟩

theorem Internal.advance_spec (f : bit_machine.Frame) (n : Std.U32) :
    ∃ res, bit_machine.advance f n = ok res ∧
      if f.cursor.val + n.val ≤ f.«end».val then
        ∃ c, res = core.result.Result.Ok c ∧ c.val = f.cursor.val + n.val
      else res = core.result.Result.Err bit_machine.ExecError.OutOfBounds := by
  unfold bit_machine.advance
  obtain ⟨o, ho, hos⟩ := u32_checked_add_spec f.cursor n; rw [ho, bind_tc_ok]
  have hend := u32_val_le_max f.«end»
  by_cases hu : f.cursor.val + n.val ≤ U32.max
  · rw [if_pos hu] at hos; obtain ⟨c, rfl, hcv⟩ := hos; dsimp only
    by_cases hgt : c > f.«end»
    · have : f.«end».val < c.val := hgt
      exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, by simp [hgt], by rw [if_neg (by omega)]⟩
    · have : c.val ≤ f.«end».val := by simp at hgt; omega
      exact ⟨core.result.Result.Ok c, by simp [hgt], by rw [if_pos (by omega)]; exact ⟨c, rfl, hcv⟩⟩
  · rw [if_neg hu] at hos; subst hos; exact ⟨_, rfl, by rw [if_neg (by omega)]⟩

theorem Internal.with_cursor_eq (f : bit_machine.Frame) (cursor : Std.U32) :
    bit_machine.with_cursor f cursor = ok { f with cursor, _pad := 0#u32 } := rfl

theorem Internal.push_ok {cs : Slice bit_machine.CallStep} {regs : bit_machine.Regs}
    (tag arg : Std.U32) (hlen : regs.stack_len.val < cs.length) (hu32 : regs.stack_len.val + 1 ≤ U32.max) :
    ∃ (l : Std.U32) (idx : Std.Usize), l.val = regs.stack_len.val + 1 ∧ idx.val = regs.stack_len.val ∧
      bit_machine.push cs regs tag arg =
        ok (core.result.Result.Ok (), cs.set idx { tag, arg }, { regs with stack_len := l }) := by
  unfold bit_machine.push
  obtain ⟨r, hr, hrs⟩ := inc_spec regs.stack_len; rw [if_pos hu32] at hrs; obtain ⟨l, rfl, hlv⟩ := hrs
  have hc : (UScalar.cast .Usize regs.stack_len).val = regs.stack_len.val := U32.cast_Usize_val_eq _
  have hng : ¬ (UScalar.cast .Usize regs.stack_len ≥ Slice.len cs) := by
    show ¬ ((Slice.len cs).val ≤ (UScalar.cast .Usize regs.stack_len).val); rw [Slice.len_val, hc]; omega
  refine ⟨l, UScalar.cast .Usize regs.stack_len, hlv, hc, ?_⟩
  simp only [hr, lift, slice_len_ok, hng, ↓reduceIte, bind_tc_ok,
    slice_update_ok cs (UScalar.cast .Usize regs.stack_len) { tag, arg } (by omega)]

theorem Internal.push_total (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) (tag arg : Std.U32) :
    ∃ res cs' regs', bit_machine.push cs regs tag arg = ok (res, cs', regs') := by
  unfold bit_machine.push
  obtain ⟨r, hr, _⟩ := inc_spec regs.stack_len; rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, _, rfl⟩
  | Ok l =>
    simp only [lift, slice_len_ok, bind_tc_ok]
    by_cases hge : UScalar.cast .Usize regs.stack_len ≥ Slice.len cs
    · simp only [hge, ↓reduceIte]; exact ⟨_, _, _, rfl⟩
    · have hlt : (UScalar.cast .Usize regs.stack_len).val < cs.length := by
        have : ¬ ((Slice.len cs).val ≤ (UScalar.cast .Usize regs.stack_len).val) := hge; rw [Slice.len_val] at this; omega
      simp only [hge, ↓reduceIte, slice_update_ok cs _ _ hlt, bind_tc_ok]; exact ⟨_, _, _, rfl⟩

private theorem node_at_spec (nodes : Slice node.Node) (node_len : Std.Usize) (idx : Std.U32) :
    bit_machine.node_at nodes node_len idx =
      if idx.val ≥ node_len.val then ok (core.result.Result.Err bit_machine.ExecError.InvalidNode)
      else if hn : idx.val ≥ nodes.length then ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds)
      else ok (core.result.Result.Ok (nodes.val[idx.val]'(show idx.val < nodes.length by omega))) := by
  unfold bit_machine.node_at; simp only [lift, slice_len_ok, bind_tc_ok]
  have hc : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
  by_cases h1 : idx.val ≥ node_len.val
  · simp [h1, show UScalar.cast .Usize idx ≥ node_len by show node_len.val ≤ _; omega]
  · simp only [h1, show ¬ (UScalar.cast .Usize idx ≥ node_len) by show ¬ (node_len.val ≤ _); omega, ↓reduceIte]
    by_cases h2 : idx.val ≥ nodes.length
    · simp [h2, show UScalar.cast .Usize idx ≥ Slice.len nodes by show (Slice.len nodes).val ≤ _; rw [Slice.len_val]; omega]
    · simp [h2, show ¬ (UScalar.cast .Usize idx ≥ Slice.len nodes) by show ¬ ((Slice.len nodes).val ≤ _); rw [Slice.len_val]; omega,
        slice_index_eq nodes hc (show idx.val < nodes.val.length by show idx.val < nodes.length; omega)]

theorem node_at_total (nodes : Slice node.Node) (node_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.node_at nodes node_len idx = ok res := by
  rw [node_at_spec]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

theorem Internal.node_at_ok {nodes : Slice node.Node} {node_len : Std.Usize} {idx : Std.U32}
    (hidx : idx.val < node_len.val) (hlen : node_len.val ≤ nodes.length) :
    bit_machine.node_at nodes node_len idx =
      ok (core.result.Result.Ok (nodes.val[idx.val]'(show idx.val < nodes.length by omega))) := by
  rw [node_at_spec, if_neg (by omega), dif_neg (by omega)]

private theorem ty_at_spec (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    bit_machine.ty_at tys ty_len idx =
      if idx.val ≥ ty_len.val then ok (core.result.Result.Err bit_machine.ExecError.InvalidNode)
      else if ht : idx.val ≥ tys.length then ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds)
      else ok (core.result.Result.Ok (tys.val[idx.val]'(show idx.val < tys.length by omega))) := by
  unfold bit_machine.ty_at; simp only [lift, slice_len_ok, bind_tc_ok]
  have hc : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
  by_cases h1 : idx.val ≥ ty_len.val
  · simp [h1, show UScalar.cast .Usize idx ≥ ty_len by show ty_len.val ≤ _; omega]
  · simp only [h1, show ¬ (UScalar.cast .Usize idx ≥ ty_len) by show ¬ (ty_len.val ≤ _); omega, ↓reduceIte]
    by_cases h2 : idx.val ≥ tys.length
    · simp [h2, show UScalar.cast .Usize idx ≥ Slice.len tys by show (Slice.len tys).val ≤ _; rw [Slice.len_val]; omega]
    · simp [h2, show ¬ (UScalar.cast .Usize idx ≥ Slice.len tys) by show ¬ ((Slice.len tys).val ≤ _); rw [Slice.len_val]; omega,
        slice_index_eq tys hc (show idx.val < tys.val.length by show idx.val < tys.length; omega)]

private theorem ty_at_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.ty_at tys ty_len idx = ok res := by
  rw [ty_at_spec]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

theorem ty_width_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.ty_width tys ty_len idx = ok res := by
  unfold bit_machine.ty_width
  obtain ⟨r, hr⟩ := ty_at_total tys ty_len idx; rw [hr, bind_tc_ok]; cases r <;> exact ⟨_, rfl⟩

theorem Internal.ty_split_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx tag : Std.U32) :
    ∃ res, bit_machine.ty_split tys ty_len idx tag = ok res := by
  unfold bit_machine.ty_split
  obtain ⟨r, hr⟩ := ty_at_total tys ty_len idx; rw [hr, bind_tc_ok]
  cases r with | Err _ => exact ⟨_, rfl⟩ | Ok _ => dsimp only; split <;> exact ⟨_, rfl⟩

theorem Internal.sum_pads_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.sum_pads tys ty_len idx = ok res := by
  unfold bit_machine.sum_pads
  apply isOk_bind (ty_split_total tys ty_len idx types.TY_SUM); rintro (⟨a, b⟩ | _); swap; · exact ⟨_, rfl⟩
  apply isOk_bind (ty_width_total tys ty_len a); rintro (w | _); swap; · exact ⟨_, rfl⟩
  apply isOk_bind (ty_width_total tys ty_len b); rintro (w1 | _); swap; · exact ⟨_, rfl⟩
  obtain ⟨m, hm, hmv⟩ := max_spec w w1
  obtain ⟨i, hi, _⟩ := u32_sub_ok (x := m) (y := w) (by omega)
  obtain ⟨i1, hi1, _⟩ := u32_sub_ok (x := m) (y := w1) (by omega)
  simp only [hm, hi, hi1, bind_tc_ok]; exact ⟨_, rfl⟩

theorem Internal.ty_width_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {idx : Std.U32} (hidx : idx.val < ty_len.val) :
    ∃ w, bit_machine.ty_width tys ty_len idx = ok (core.result.Result.Ok w) ∧
      w.val = (tyDenote ⟨idx.val, hidx⟩).bitSize := by
  unfold bit_machine.ty_width
  rw [ty_at_spec, if_neg (by omega), dif_neg (by have := hwf.len_le_tys; omega), bind_tc_ok]
  exact ⟨_, rfl, (hwf.entry_wf ⟨idx.val, hidx⟩).1⟩

theorem Internal.ty_split_prod_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {idx : Std.U32} (hidx : idx.val < ty_len.val)
    {A B : Simplicity.Ty} (hprod : tyDenote ⟨idx.val, hidx⟩ = .prod A B) :
    ∃ (a b : Std.U32) (ha : a.val < ty_len.val) (hb : b.val < ty_len.val),
      bit_machine.ty_split tys ty_len idx types.TY_PROD = ok (core.result.Result.Ok (a, b)) ∧
      tyDenote ⟨a.val, ha⟩ = A ∧ tyDenote ⟨b.val, hb⟩ = B := by
  rcases (hwf.entry_wf ⟨idx.val, hidx⟩).2.2.2 with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨hl, hr, ht, h⟩ <;>
    rw [hprod] at h <;> cases h
  refine ⟨_, _, Nat.lt_trans hl hidx, Nat.lt_trans hr hidx, ?_, rfl, rfl⟩
  unfold bit_machine.ty_split
  rw [ty_at_spec, if_neg (by omega), dif_neg (by have := hwf.len_le_tys; omega), bind_tc_ok]; simp [ht]

private theorem ty_split_sum_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {idx : Std.U32} (hidx : idx.val < ty_len.val)
    {A B : Simplicity.Ty} (hsum : tyDenote ⟨idx.val, hidx⟩ = .sum A B) :
    ∃ (a b : Std.U32) (ha : a.val < ty_len.val) (hb : b.val < ty_len.val),
      bit_machine.ty_split tys ty_len idx types.TY_SUM = ok (core.result.Result.Ok (a, b)) ∧
      tyDenote ⟨a.val, ha⟩ = A ∧ tyDenote ⟨b.val, hb⟩ = B := by
  rcases (hwf.entry_wf ⟨idx.val, hidx⟩).2.2.2 with ⟨_, h⟩ | ⟨hl, hr, ht, h⟩ | ⟨_, _, _, h⟩ <;>
    rw [hsum] at h <;> cases h
  refine ⟨_, _, Nat.lt_trans hl hidx, Nat.lt_trans hr hidx, ?_, rfl, rfl⟩
  unfold bit_machine.ty_split
  rw [ty_at_spec, if_neg (by omega), dif_neg (by have := hwf.len_le_tys; omega), bind_tc_ok]; simp [ht]

theorem Internal.sum_pads_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {idx : Std.U32} (hidx : idx.val < ty_len.val)
    {A B : Simplicity.Ty} (hsum : tyDenote ⟨idx.val, hidx⟩ = .sum A B) :
    ∃ pad_l pad_r, bit_machine.sum_pads tys ty_len idx = ok (core.result.Result.Ok (pad_l, pad_r)) ∧
      pad_l.val = Simplicity.Ty.padL A B ∧ pad_r.val = Simplicity.Ty.padR A B := by
  unfold bit_machine.sum_pads
  obtain ⟨a, b, ha, hb, hsp, hA, hB⟩ := ty_split_sum_wf hwf hidx hsum
  obtain ⟨wa, hwa, hwav⟩ := ty_width_wf hwf ha
  obtain ⟨wb, hwb, hwbv⟩ := ty_width_wf hwf hb
  obtain ⟨m, hm, hmv⟩ := max_spec wa wb
  obtain ⟨pl, hpl, hplv⟩ := u32_sub_ok (x := m) (y := wa) (by omega)
  obtain ⟨pr, hpr, hprv⟩ := u32_sub_ok (x := m) (y := wb) (by omega)
  exact ⟨pl, pr, by simp [hsp, hwa, hwb, hm, hpl, hpr],
    by simp [Simplicity.Ty.padL, hplv, hmv, hwav, hwbv, hA, hB],
    by simp [Simplicity.Ty.padR, hprv, hmv, hwav, hwbv, hA, hB]⟩


end SimplicityCore.Verification.BitMachine
