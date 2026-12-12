/- Total-correctness refinement proofs for `simplicity_core::bit_machine`
against `Simplicity.BitMachine`, `Simplicity.BitMachine.translate`,
`Simplicity.StaticAnalysis`, `Simplicity.eval`, and `WfTyArena` / `WfNodeArena` / `BoundsRefines`. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.Translate
import SimplicityCore.Spec.StaticAnalysis
import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Verification.Sha256
import SimplicityCore.Verification.Merkle
import SimplicityCore.Verification.Types
import SimplicityCore.Verification.Node
import SimplicityCore.Verification.Analysis
import SimplicityCore.Verification.JetsElements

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

/-! ### Scalar, slice, loop, and totality helpers -/

private theorem step_goto_val : bit_machine.STEP_GOTO.val = 0 := by unfold bit_machine.STEP_GOTO; decide
private theorem step_move_frame_val : bit_machine.STEP_MOVE_FRAME.val = 1 := by unfold bit_machine.STEP_MOVE_FRAME; decide
private theorem step_drop_frame_val : bit_machine.STEP_DROP_FRAME.val = 2 := by unfold bit_machine.STEP_DROP_FRAME; decide
private theorem step_copy_fwd_val : bit_machine.STEP_COPY_FWD.val = 3 := by unfold bit_machine.STEP_COPY_FWD; decide
private theorem step_back_val : bit_machine.STEP_BACK.val = 4 := by unfold bit_machine.STEP_BACK; decide

private theorem loop_cont {α β : Type} {body : α → RustM (ControlFlow α β)} {x x' : α}
    (h : body x = ok (.cont x')) : loop body x = loop body x' := by
  conv => lhs; rw [loop.eq_def]
  rw [h]

private theorem loop_done {α β : Type} {body : α → RustM (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (.done y)) : loop body x = ok y := by
  conv => lhs; rw [loop.eq_def]
  rw [h]

private abbrev IsOk {α : Type} (m : RustM α) : Prop := ∃ x, m = ok x

private theorem isOk_bind {α β : Type} {m : RustM α} {f : α → RustM β}
    (hm : IsOk m) (hf : ∀ x, IsOk (f x)) : IsOk (m >>= f) := by
  rcases hm with ⟨x, hx⟩; rw [hx, bind_tc_ok]; exact hf x

private theorem u32_ne_of_val_ne {a b : Std.U32} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg UScalar.val heq)

private theorem slice_set_get {α : Type} (s : Slice α) (idx : Std.Usize) (v : α)
    {j : Nat} (hj : j < (s.set idx v).length) :
    (s.set idx v).val[j]'hj =
      if idx.val = j then v else s.val[j]'(by rw [Slice.set_length] at hj; exact hj) := by
  by_cases h : idx.val = j <;> simp [Slice.set_val_eq, h]

private theorem u32_checked_sub_spec (x y : Std.U32) :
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

private theorem usize_sub_ok {x y : Std.Usize} (h : y.val ≤ x.val) :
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

private theorem inc_spec (x : Std.U32) :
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

theorem copy_bits_refines (cells : Slice Std.U8) (src dst len : Std.U32)
    (hdisj : dst.val ≤ src.val ∨ src.val + len.val ≤ dst.val) :
    ∃ res cells', bit_machine.copy_bits cells src dst len = ok (res, cells') ∧
      if src.val + len.val ≤ 8 * cells.length ∧
         dst.val + len.val ≤ 8 * cells.length ∧
         src.val + len.val ≤ U32.max ∧
         dst.val + len.val ≤ U32.max then
        res = core.result.Result.Ok () ∧
        cells'.length = cells.length ∧
        (∀ k, k < len.val → bitAt cells' (dst.val + k) = bitAt cells (src.val + k)) ∧
        (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + len.val) → bitAt cells' q = bitAt cells q)
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧
        cells' = cells := by
  unfold bit_machine.copy_bits
  obtain ⟨o, ho, hos⟩ := u32_checked_add_spec src len; rw [ho, bind_tc_ok]
  by_cases hsu : src.val + len.val ≤ U32.max
  · rw [if_pos hsu] at hos; obtain ⟨e, rfl, he⟩ := hos; dsimp only
    obtain ⟨o1, ho1, ho1s⟩ := u32_checked_add_spec dst len; rw [ho1, bind_tc_ok]
    by_cases hdu : dst.val + len.val ≤ U32.max
    · rw [if_pos hdu] at ho1s; obtain ⟨e1, rfl, he1⟩ := ho1s; dsimp only
      simp only [slice_len_ok, bits_fit_refines, Slice.len_val, bind_tc_ok]
      by_cases hsf : e.val ≤ 8 * cells.length
      · by_cases hdf : e1.val ≤ 8 * cells.length
        · simp only [hsf, hdf, decide_true, ↓reduceIte]
          have hspec : bit_machine.copy_bits_loop cells e e1 src dst ⦃ fun (res, cells') =>
              res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
              (∀ k, k < len.val → bitAt cells' (dst.val + k) = bitAt cells (src.val + k)) ∧
              (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + len.val) → bitAt cells' q = bitAt cells q) ⦄ := by
            unfold bit_machine.copy_bits_loop
            apply loop.spec_decr_nat (measure := fun (_, sK, _) => e.val - sK.val)
              (inv := fun (cK, sK, dK) =>
                cK.length = cells.length ∧ src.val ≤ sK.val ∧ sK.val ≤ e.val ∧
                dK.val = dst.val + (sK.val - src.val) ∧
                (∀ k, k < sK.val - src.val → bitAt cK (dst.val + k) = bitAt cells (src.val + k)) ∧
                (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + (sK.val - src.val)) → bitAt cK q = bitAt cells q))
            · rintro ⟨cK, sK, dK⟩ ⟨hlK, hsg, hsl, hdeq, hcp, hpr⟩
              apply WP.exists_imp_spec; unfold bit_machine.copy_bits_loop.body
              by_cases hlt : sK < e
              · have hlt' : sK.val < e.val := hlt
                have hdlt : dK < e1 := show dK.val < e1.val by omega
                simp only [hlt, hdlt, ↓reduceIte]
                have hget : bit_machine.get_bit cK sK =
                    ok (core.result.Result.Ok (if bitAt cK sK.val then 1#u8 else 0#u8)) := by
                  rw [get_bit_refines, if_pos (by omega)]
                set bv : Std.U8 := if bitAt cK sK.val then 1#u8 else 0#u8
                obtain ⟨r1, c1, hr1, hr1s⟩ := set_bit_refines cK dK bv
                rw [if_pos (by omega)] at hr1s; obtain ⟨rfl, hl1, hbd, hbo⟩ := hr1s
                obtain ⟨s1, hs1, hs1v⟩ := u32_succ_of_lt hlt
                obtain ⟨d1, hd1, hd1v⟩ := u32_succ_of_lt hdlt
                refine ⟨.cont (c1, s1, d1), by simp only [hget, hr1, hs1, hd1, bind_tc_ok]; rfl, ?_⟩
                dsimp only
                have hbv : (bv.val % 2 == 1) = bitAt cells sK.val := by
                  rw [← hpr sK.val (by omega)]; cases h : bitAt cK sK.val <;> simp [bv, h]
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

theorem copy_from_buf_refines
    (dst_cells : Slice Std.U8) (dst_bit : Std.U32)
    (src_buf : Slice Std.U8) (src_bit len : Std.U32) :
    ∃ res dst_cells',
      bit_machine.copy_from_buf dst_cells dst_bit src_buf src_bit len = ok (res, dst_cells') ∧
      if src_bit.val + len.val ≤ 8 * src_buf.length ∧
         dst_bit.val + len.val ≤ 8 * dst_cells.length ∧
         src_bit.val + len.val ≤ U32.max ∧
         dst_bit.val + len.val ≤ U32.max then
        res = core.result.Result.Ok () ∧
        dst_cells'.length = dst_cells.length ∧
        (∀ k, k < len.val → bitAt dst_cells' (dst_bit.val + k) = bitAt src_buf (src_bit.val + k)) ∧
        (∀ q, ¬ (dst_bit.val ≤ q ∧ q < dst_bit.val + len.val) →
          bitAt dst_cells' q = bitAt dst_cells q)
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧
        dst_cells' = dst_cells := by
  unfold bit_machine.copy_from_buf
  obtain ⟨o, ho, hos⟩ := u32_checked_add_spec src_bit len; rw [ho, bind_tc_ok]
  by_cases hsu : src_bit.val + len.val ≤ U32.max
  · rw [if_pos hsu] at hos; obtain ⟨e, rfl, he⟩ := hos; dsimp only
    obtain ⟨o1, ho1, ho1s⟩ := u32_checked_add_spec dst_bit len; rw [ho1, bind_tc_ok]
    by_cases hdu : dst_bit.val + len.val ≤ U32.max
    · rw [if_pos hdu] at ho1s; obtain ⟨e1, rfl, he1⟩ := ho1s; dsimp only
      simp only [slice_len_ok, bits_fit_refines, Slice.len_val, bind_tc_ok]
      by_cases hsf : e.val ≤ 8 * src_buf.length
      · by_cases hdf : e1.val ≤ 8 * dst_cells.length
        · simp only [hsf, hdf, decide_true, ↓reduceIte]
          have hspec : bit_machine.copy_from_buf_loop dst_cells src_buf e e1 src_bit dst_bit ⦃ fun (res, c') =>
              res = core.result.Result.Ok () ∧ c'.length = dst_cells.length ∧
              (∀ k, k < len.val → bitAt c' (dst_bit.val + k) = bitAt src_buf (src_bit.val + k)) ∧
              (∀ q, ¬ (dst_bit.val ≤ q ∧ q < dst_bit.val + len.val) → bitAt c' q = bitAt dst_cells q) ⦄ := by
            unfold bit_machine.copy_from_buf_loop
            apply loop.spec_decr_nat (measure := fun (_, sK, _) => e.val - sK.val)
              (inv := fun (cK, sK, dK) =>
                cK.length = dst_cells.length ∧ src_bit.val ≤ sK.val ∧ sK.val ≤ e.val ∧
                dK.val = dst_bit.val + (sK.val - src_bit.val) ∧
                (∀ k, k < sK.val - src_bit.val → bitAt cK (dst_bit.val + k) = bitAt src_buf (src_bit.val + k)) ∧
                (∀ q, ¬ (dst_bit.val ≤ q ∧ q < dst_bit.val + (sK.val - src_bit.val)) → bitAt cK q = bitAt dst_cells q))
            · rintro ⟨cK, sK, dK⟩ ⟨hlK, hsg, hsl, hdeq, hcp, hpr⟩
              apply WP.exists_imp_spec; unfold bit_machine.copy_from_buf_loop.body
              by_cases hlt : sK < e
              · have hlt' : sK.val < e.val := hlt
                have hdlt : dK < e1 := show dK.val < e1.val by omega
                simp only [hlt, hdlt, ↓reduceIte]
                have hget : bit_machine.get_bit src_buf sK =
                    ok (core.result.Result.Ok (if bitAt src_buf sK.val then 1#u8 else 0#u8)) := by
                  rw [get_bit_refines, if_pos (by omega)]
                set bv : Std.U8 := if bitAt src_buf sK.val then 1#u8 else 0#u8
                obtain ⟨r1, c1, hr1, hr1s⟩ := set_bit_refines cK dK bv
                rw [if_pos (by omega)] at hr1s; obtain ⟨rfl, hl1, hbd, hbo⟩ := hr1s
                obtain ⟨s1, hs1, hs1v⟩ := u32_succ_of_lt hlt
                obtain ⟨d1, hd1, hd1v⟩ := u32_succ_of_lt hdlt
                refine ⟨.cont (c1, s1, d1), by simp only [hget, hr1, hs1, hd1, bind_tc_ok]; rfl, ?_⟩
                dsimp only
                have hbv : (bv.val % 2 == 1) = bitAt src_buf sK.val := by
                  cases h : bitAt src_buf sK.val <;> simp [bv, h]
                refine ⟨⟨by omega, by omega, by omega, by omega, fun k hk => ?_, fun q hq => ?_⟩, by omega⟩
                · by_cases hl : k = sK.val - src_bit.val
                  · rw [show dst_bit.val + k = dK.val by omega, show src_bit.val + k = sK.val by omega, hbd, hbv]
                  · rw [hbo _ (by omega)]; exact hcp k (by omega)
                · rw [hbo _ (by omega)]; exact hpr q (by omega)
              · have : sK.val = e.val := by simp at hlt; omega
                exact ⟨.done (core.result.Result.Ok (), cK), by simp [hlt],
                  rfl, hlK, fun k hk => hcp k (by omega), fun q hq => hpr q (by omega)⟩
            · exact ⟨rfl, Nat.le_refl _, by omega, by omega, fun _ h => by omega, fun _ _ => rfl⟩
          obtain ⟨⟨r, c'⟩, hl, hp⟩ := WP.spec_imp_exists hspec
          exact ⟨r, c', hl, by rw [if_pos (by omega)]; exact hp⟩
        · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, dst_cells,
            by simp [hsf, hdf], by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
      · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, dst_cells,
          by simp [hsf], by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
    · rw [if_neg hdu] at ho1s; subst ho1s
      exact ⟨_, _, rfl, by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
  · rw [if_neg hsu] at hos; subst hos
    exact ⟨_, _, rfl, by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩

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

structure ReadFrameMatches (cells : Slice Std.U8) (f : bit_machine.Frame)
    (rf : Simplicity.BitMachine.ReadFrame) : Prop where
  cursor_eq : f.start.val + rf.prevData.length = f.cursor.val
  end_eq : f.cursor.val + rf.nextData.length = f.«end».val
  pad_zero : f._pad = 0#u32
  cells_match : CellsMatch cells f.start.val (rf.prevData.reverse ++ rf.nextData)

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

private theorem RefinesState.advance_write
    {cells cells' : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    {regs : bit_machine.Regs} {s : Simplicity.BitMachine.RunState}
    (h : RefinesState cells rf wf regs s)
    (written : List Simplicity.BitMachine.Cell)
    (hn : written.length ≤ s.activeWriteFrame.writeEmpty)
    (hlen' : cells'.length = cells.length)
    (c : Std.U32) (idx : Std.Usize) (hidx : idx.val = regs.write_len.val - 1)
    (hc : c.val = (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val + written.length)
    (hmatch : CellsMatch cells'
      (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val written)
    (hpres : ∀ q,
      ¬ ((wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val ≤ q ∧
         q < (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val + written.length) →
      bitAt cells' q = bitAt cells q) :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)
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

private theorem RefinesState.move_read_cursor
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    {regs : bit_machine.Regs} {s : Simplicity.BitMachine.RunState}
    (h : RefinesState cells rf wf regs s) (rfNew : Simplicity.BitMachine.ReadFrame)
    (hrev : rfNew.prevData.reverse ++ rfNew.nextData = s.activeReadFrame.prevData.reverse ++ s.activeReadFrame.nextData)
    (hsize : Simplicity.BitMachine.readSize rfNew = Simplicity.BitMachine.readSize s.activeReadFrame)
    (c : Std.U32) (idx : Std.Usize) (hidx : idx.val = regs.read_len.val - 1)
    (hc : c.val = (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := h.read_len_eq; have := h.read_len_le; omega)).start.val + rfNew.prevData.length) :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := h.read_len_eq; have := h.read_len_le; omega)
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

private theorem top_ok {frames : Slice bit_machine.Frame} {len : Std.U32}
    (hpos : 1 ≤ len.val) (hle : len.val ≤ frames.length) :
    bit_machine.top frames len =
      ok (core.result.Result.Ok (frames.val[len.val - 1]'(show len.val - 1 < frames.length by omega))) := by
  rw [top_spec, dif_neg (by omega), dif_neg (by omega)]

theorem top_total (frames : Slice bit_machine.Frame) (len : Std.U32) :
    ∃ res, bit_machine.top frames len = ok res := by
  rw [top_spec]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

private theorem set_top_ok {frames : Slice bit_machine.Frame} {len : Std.U32}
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

private theorem set_top_total (frames : Slice bit_machine.Frame) (len : Std.U32) (f : bit_machine.Frame) :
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

private theorem advance_spec (f : bit_machine.Frame) (n : Std.U32) :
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

private theorem with_cursor_eq (f : bit_machine.Frame) (cursor : Std.U32) :
    bit_machine.with_cursor f cursor = ok { f with cursor, _pad := 0#u32 } := rfl

private theorem push_ok {cs : Slice bit_machine.CallStep} {regs : bit_machine.Regs}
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

private theorem push_total (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) (tag arg : Std.U32) :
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

private theorem node_at_ok {nodes : Slice node.Node} {node_len : Std.Usize} {idx : Std.U32}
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

private theorem ty_split_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx tag : Std.U32) :
    ∃ res, bit_machine.ty_split tys ty_len idx tag = ok res := by
  unfold bit_machine.ty_split
  obtain ⟨r, hr⟩ := ty_at_total tys ty_len idx; rw [hr, bind_tc_ok]
  cases r with | Err _ => exact ⟨_, rfl⟩ | Ok _ => dsimp only; split <;> exact ⟨_, rfl⟩

private theorem sum_pads_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.sum_pads tys ty_len idx = ok res := by
  unfold bit_machine.sum_pads
  apply isOk_bind (ty_split_total tys ty_len idx types.TY_SUM); rintro (⟨a, b⟩ | _); swap; · exact ⟨_, rfl⟩
  apply isOk_bind (ty_width_total tys ty_len a); rintro (w | _); swap; · exact ⟨_, rfl⟩
  apply isOk_bind (ty_width_total tys ty_len b); rintro (w1 | _); swap; · exact ⟨_, rfl⟩
  obtain ⟨m, hm, hmv⟩ := max_spec w w1
  obtain ⟨i, hi, _⟩ := u32_sub_ok (x := m) (y := w) (by omega)
  obtain ⟨i1, hi1, _⟩ := u32_sub_ok (x := m) (y := w1) (by omega)
  simp only [hm, hi, hi1, bind_tc_ok]; exact ⟨_, rfl⟩

private theorem ty_width_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {idx : Std.U32} (hidx : idx.val < ty_len.val) :
    ∃ w, bit_machine.ty_width tys ty_len idx = ok (core.result.Result.Ok w) ∧
      w.val = (tyDenote ⟨idx.val, hidx⟩).bitSize := by
  unfold bit_machine.ty_width
  rw [ty_at_spec, if_neg (by omega), dif_neg (by have := hwf.len_le_tys; omega), bind_tc_ok]
  exact ⟨_, rfl, (hwf.entry_wf ⟨idx.val, hidx⟩).1⟩

private theorem ty_split_prod_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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

private theorem sum_pads_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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

/-! ### 5. Unconditional totality of instructions, `exec_step`, and `run` -/

private theorem isOk_of_res2 {α β γ : Type} {m : RustM (α × β × γ)} (h : IsOk m) :
    ∃ a b c, m = ok (a, b, c) := by rcases h with ⟨⟨a, b, c⟩, h⟩; exact ⟨a, b, c, h⟩

private theorem isOk_of_res3 {α β γ δ : Type} {m : RustM (α × β × γ × δ)} (h : IsOk m) :
    ∃ a b c d, m = ok (a, b, c, d) := by rcases h with ⟨⟨a, b, c, d⟩, h⟩; exact ⟨a, b, c, d, h⟩

private theorem isOk_of_res5 {α β γ δ ε : Type} {m : RustM (α × β × γ × δ × ε)} (h : IsOk m) :
    ∃ a b c d e, m = ok (a, b, c, d, e) := by rcases h with ⟨⟨a, b, c, d, e⟩, h⟩; exact ⟨a, b, c, d, e, h⟩

private theorem isOk_of_res6 {α β γ δ ε ζ : Type} {m : RustM (α × β × γ × δ × ε × ζ)} (h : IsOk m) :
    ∃ a b c d e f, m = ok (a, b, c, d, e, f) := by rcases h with ⟨⟨a, b, c, d, e, f⟩, h⟩; exact ⟨a, b, c, d, e, f, h⟩

private theorem advance_isOk (f : bit_machine.Frame) (n : Std.U32) : IsOk (bit_machine.advance f n) :=
  let ⟨r, hr, _⟩ := advance_spec f n; ⟨r, hr⟩

private theorem checked_add_isOk (x y : Std.U32) : IsOk (core.num.U32.checked_add x y) :=
  let ⟨o, ho, _⟩ := u32_checked_add_spec x y; ⟨o, ho⟩

private theorem checked_sub_isOk (x y : Std.U32) : IsOk (core.num.U32.checked_sub x y) :=
  let ⟨o, ho, _⟩ := u32_checked_sub_spec x y; ⟨o, ho⟩

private theorem inc_isOk (x : Std.U32) : IsOk (bit_machine.inc x) :=
  let ⟨r, hr, _⟩ := inc_spec x; ⟨r, hr⟩

private theorem set_bit_isOk (c : Slice Std.U8) (p : Std.U32) (b : Std.U8) : IsOk (bit_machine.set_bit c p b) :=
  let ⟨r, c', h⟩ := set_bit_total c p b; ⟨(r, c'), h⟩

private theorem set_top_isOk (f : Slice bit_machine.Frame) (l : Std.U32) (v : bit_machine.Frame) :
    IsOk (bit_machine.set_top f l v) :=
  let ⟨r, f', h⟩ := set_top_total f l v; ⟨(r, f'), h⟩

private theorem copy_bits_isOk (c : Slice Std.U8) (s d l : Std.U32) : IsOk (bit_machine.copy_bits c s d l) :=
  let ⟨r, c', h⟩ := copy_bits_total c s d l; ⟨(r, c'), h⟩

private theorem copy_from_buf_isOk (c : Slice Std.U8) (d : Std.U32) (b : Slice Std.U8) (s l : Std.U32) :
    IsOk (bit_machine.copy_from_buf c d b s l) :=
  let ⟨r, c', h⟩ := copy_from_buf_total c d b s l; ⟨(r, c'), h⟩

private theorem push_isOk (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) (t a : Std.U32) :
    IsOk (bit_machine.push cs rg t a) :=
  let ⟨r, c', r', h⟩ := push_total cs rg t a; ⟨(r, c', r'), h⟩

private theorem jet_error_isOk (e : jets.JetError) : IsOk (bit_machine.jet_error e) := by
  unfold bit_machine.jet_error; cases e <;> exact ⟨_, rfl⟩

private theorem isOk_ite {α : Type} {c : Prop} [Decidable c] {a b : RustM α}
    (ha : c → IsOk a) (hb : ¬ c → IsOk b) : IsOk (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem isOk_ite_l {α : Type} {c : Prop} [Decidable c] {x : α} {b : RustM α}
    (hb : ¬ c → IsOk b) : IsOk (if c then ok x else b) :=
  isOk_ite (fun _ => ⟨x, rfl⟩) hb

private theorem isOk_ite_r {α : Type} {c : Prop} [Decidable c] {a : RustM α} {x : α}
    (ha : c → IsOk a) : IsOk (if c then a else ok x) :=
  isOk_ite ha (fun _ => ⟨x, rfl⟩)

local macro "bind_res " e:term " as " p:rcasesPat : tactic =>
  `(tactic| (apply isOk_bind $e; rintro ($p | _); swap; exact ⟨_, rfl⟩; try dsimp only))
local macro "bind_res2 " e:term " as " p:rcasesPat : tactic =>
  `(tactic| (apply isOk_bind $e; rintro ⟨($p | _), _⟩; swap; exact ⟨_, rfl⟩; try dsimp only [uncurry]))
local macro "bind_opt " e:term " as " p:rcasesPat : tactic =>
  `(tactic| (apply isOk_bind $e; rintro (_ | $p); exact ⟨_, rfl⟩; try dsimp only))

private theorem write_bit_isOk (c : Slice Std.U8) (wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (b : Std.U8) :
    IsOk (bit_machine.write_bit c wf rg b) := by
  unfold bit_machine.write_bit
  bind_res (top_total wf rg.write_len) as f
  bind_res (advance_isOk f 1#u32) as cur
  bind_res2 (set_bit_isOk c f.cursor b) as _
  rw [with_cursor_eq, bind_tc_ok]; apply isOk_bind (set_top_isOk wf rg.write_len _); rintro ⟨_, _⟩; exact ⟨_, rfl⟩

private theorem skip_isOk (wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (n : Std.U32) :
    IsOk (bit_machine.skip wf rg n) := by
  unfold bit_machine.skip
  bind_res (top_total wf rg.write_len) as f
  bind_res (advance_isOk f n) as cur
  rw [with_cursor_eq, bind_tc_ok]; exact set_top_isOk wf rg.write_len _

private theorem copy_isOk (c : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (n : Std.U32) :
    IsOk (bit_machine.copy c rf wf rg n) := by
  unfold bit_machine.copy
  bind_res (top_total rf rg.read_len) as f
  bind_res (top_total wf rg.write_len) as f1
  bind_res (advance_isOk f n) as _
  bind_res (advance_isOk f1 n) as cur
  bind_res2 (copy_bits_isOk c f.cursor f1.cursor n) as _
  rw [with_cursor_eq, bind_tc_ok]; apply isOk_bind (set_top_isOk wf rg.write_len _); rintro ⟨_, _⟩; exact ⟨_, rfl⟩

private theorem write_buf_isOk (c : Slice Std.U8) (wf : Slice bit_machine.Frame) (rg : bit_machine.Regs)
    (buf : Slice Std.U8) (off n : Std.U32) : IsOk (bit_machine.write_buf c wf rg buf off n) := by
  unfold bit_machine.write_buf
  bind_res (top_total wf rg.write_len) as f
  bind_res (advance_isOk f n) as cur
  bind_res2 (copy_from_buf_isOk c f.cursor buf off n) as _
  rw [with_cursor_eq, bind_tc_ok]; apply isOk_bind (set_top_isOk wf rg.write_len _); rintro ⟨_, _⟩; exact ⟨_, rfl⟩

private theorem fwd_isOk (rf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (n : Std.U32) :
    IsOk (bit_machine.fwd rf rg n) := by
  unfold bit_machine.fwd
  bind_res (top_total rf rg.read_len) as f
  bind_res (advance_isOk f n) as cur
  rw [with_cursor_eq, bind_tc_ok]; exact set_top_isOk rf rg.read_len _

private theorem back_isOk (rf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (n : Std.U32) :
    IsOk (bit_machine.back rf rg n) := by
  unfold bit_machine.back
  bind_res (top_total rf rg.read_len) as f
  bind_opt (checked_sub_isOk f.cursor n) as cur
  split; · exact ⟨_, rfl⟩
  rw [with_cursor_eq, bind_tc_ok]; exact set_top_isOk rf rg.read_len _

private theorem new_frame_isOk (cl rc : Std.Usize) (wf : Slice bit_machine.Frame)
    (rg : bit_machine.Regs) (n : Std.U32) : IsOk (bit_machine.new_frame cl rc wf rg n) := by
  unfold bit_machine.new_frame; simp only [slice_len_ok, lift, bind_tc_ok]
  apply isOk_bind (m := if rc < Slice.len wf then ok rc else ok (Slice.len wf)) (by split <;> exact ⟨_, rfl⟩)
  intro cap
  by_cases h1 : UScalar.cast .Usize rg.write_len ≥ cap
  · simp only [h1, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h1, ↓reduceIte]
    have hle : (UScalar.cast .Usize rg.write_len).val ≤ cap.val := by
      have : ¬ (cap.val ≤ (UScalar.cast .Usize rg.write_len).val) := h1; omega
    apply isOk_bind (let ⟨z, hz, _⟩ := usize_sub_ok hle; ⟨z, hz⟩); intro i2
    by_cases h2 : UScalar.cast .Usize rg.read_len ≥ i2
    · simp only [h2, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [h2, ↓reduceIte]
      bind_opt (checked_add_isOk rg.cell_top n) as e
      rw [bits_fit_refines, bind_tc_ok]; split
      · bind_res (inc_isOk rg.write_len) as _
        by_cases h3 : UScalar.cast .Usize rg.write_len ≥ Slice.len wf
        · simp only [h3, ↓reduceIte]; exact ⟨_, rfl⟩
        · have hlt : (UScalar.cast .Usize rg.write_len).val < wf.length := by
            have : ¬ ((Slice.len wf).val ≤ (UScalar.cast .Usize rg.write_len).val) := h3
            rw [Slice.len_val] at this; omega
          simp only [h3, ↓reduceIte, slice_update_ok wf _ _ hlt, bind_tc_ok]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

private theorem move_frame_isOk (rf wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) :
    IsOk (bit_machine.move_frame rf wf rg) := by
  unfold bit_machine.move_frame
  by_cases hlt : rg.write_len < 2#u32
  · simp only [hlt, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hw2 : 2 ≤ rg.write_len.val := by
      have : ¬ (rg.write_len.val < (2#u32).val) := hlt; change ¬ (rg.write_len.val < 2) at this; omega
    bind_res (top_total wf rg.write_len) as f
    split; · exact ⟨_, rfl⟩
    bind_res (inc_isOk rg.read_len) as _
    simp only [lift, slice_len_ok, bind_tc_ok]
    by_cases hge : UScalar.cast .Usize rg.read_len ≥ Slice.len rf
    · simp only [hge, ↓reduceIte]; exact ⟨_, rfl⟩
    · have hl : (UScalar.cast .Usize rg.read_len).val < rf.length := by
        have : ¬ ((Slice.len rf).val ≤ (UScalar.cast .Usize rg.read_len).val) := hge
        rw [Slice.len_val] at this; omega
      obtain ⟨i1, hi1, _⟩ := u32_sub_ok (x := rg.write_len) (y := 1#u32) (by change 1 ≤ rg.write_len.val; omega)
      simp only [hge, ↓reduceIte, with_cursor_eq, slice_update_ok rf _ _ hl, hi1, bind_tc_ok]; exact ⟨_, rfl⟩

private theorem drop_frame_isOk (rf : Slice bit_machine.Frame) (rg : bit_machine.Regs) :
    IsOk (bit_machine.drop_frame rf rg) := by
  unfold bit_machine.drop_frame
  by_cases hlt : rg.read_len < 2#u32
  · simp only [hlt, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hr2 : 2 ≤ rg.read_len.val := by
      have : ¬ (rg.read_len.val < (2#u32).val) := hlt; change ¬ (rg.read_len.val < 2) at this; omega
    bind_res (top_total rf rg.read_len) as f
    split; · exact ⟨_, rfl⟩
    split; · exact ⟨_, rfl⟩
    obtain ⟨i, hi, _⟩ := u32_sub_ok (x := rg.read_len) (y := 1#u32) (by change 1 ≤ rg.read_len.val; omega)
    simp only [hi, bind_tc_ok]; exact ⟨_, rfl⟩

private theorem exec_inj_isOk (tys : Slice types.TyEntry) (tl : Std.Usize) (nd : node.Node)
    (c : Slice Std.U8) (wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (rg : bit_machine.Regs) (bit : Std.U8) :
    IsOk (bit_machine.exec_inj tys tl nd c wf cs rg bit) := by
  unfold bit_machine.exec_inj
  bind_res (sum_pads_total tys tl nd.tgt_ty) as ⟨pl, pr⟩
  apply isOk_bind (write_bit_isOk c wf rg bit); rintro ⟨(_ | _), c1, wf1⟩; swap; · exact ⟨_, rfl⟩
  apply isOk_bind (m := if bit = 0#u8 then ok pl else ok pr) (by split <;> exact ⟨_, rfl⟩); intro pad
  apply isOk_bind (skip_isOk wf1 rg pad); rintro ⟨(_ | _), wf2⟩; swap; · exact ⟨_, rfl⟩
  apply isOk_bind (push_isOk cs rg bit_machine.STEP_GOTO nd.left); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩

private theorem exec_drop_isOk (tys : Slice types.TyEntry) (tl : Std.Usize) (nd : node.Node)
    (rf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_drop tys tl nd rf cs rg) := by
  unfold bit_machine.exec_drop
  bind_res (ty_split_total tys tl nd.src_ty types.TY_PROD) as ⟨a, _⟩
  bind_res (ty_width_total tys tl a) as w
  bind_res2 (fwd_isOk rf rg w) as _
  apply isOk_bind (push_isOk cs rg bit_machine.STEP_BACK w); rintro ⟨(_ | _), cs1, rg1⟩; swap; · exact ⟨_, rfl⟩
  apply isOk_bind (push_isOk cs1 rg1 bit_machine.STEP_GOTO nd.left); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩

private theorem exec_comp_isOk (tys : Slice types.TyEntry) (tl : Std.Usize)
    (nodes : Slice node.Node) (nl : Std.Usize) (nd : node.Node) (cl rc : Std.Usize)
    (wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_comp tys tl nodes nl nd cl rc wf cs rg) := by
  unfold bit_machine.exec_comp
  bind_res (node_at_total nodes nl nd.left) as n
  bind_res (ty_width_total tys tl n.tgt_ty) as w
  apply isOk_bind (new_frame_isOk cl rc wf rg w); rintro ⟨(_ | _), _, rg1⟩; swap; · exact ⟨_, rfl⟩
  apply isOk_bind (push_isOk cs rg1 bit_machine.STEP_DROP_FRAME 0#u32); rintro ⟨(_ | _), cs1, rg2⟩; swap; · exact ⟨_, rfl⟩
  apply isOk_bind (push_isOk cs1 rg2 bit_machine.STEP_GOTO nd.right); rintro ⟨(_ | _), cs2, rg3⟩; swap; · exact ⟨_, rfl⟩
  apply isOk_bind (push_isOk cs2 rg3 bit_machine.STEP_MOVE_FRAME 0#u32); rintro ⟨(_ | _), cs3, rg4⟩; swap; · exact ⟨_, rfl⟩
  apply isOk_bind (push_isOk cs3 rg4 bit_machine.STEP_GOTO nd.left); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩

private theorem exec_case_isOk (tys : Slice types.TyEntry) (tl : Std.Usize) (nd : node.Node)
    (c : Slice Std.U8) (rf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_case tys tl nd c rf cs rg) := by
  unfold bit_machine.exec_case
  bind_res (ty_split_total tys tl nd.src_ty types.TY_PROD) as ⟨ab, _⟩
  bind_res (sum_pads_total tys tl ab) as ⟨pl, pr⟩
  bind_res (top_total rf rg.read_len) as f
  split; · exact ⟨_, rfl⟩
  bind_res (get_bit_total c f.cursor) as b
  split <;> (split; · exact ⟨_, rfl⟩) <;>
    (bind_opt (checked_add_isOk _ 1#u32) as n
     bind_res2 (fwd_isOk rf rg n) as _
     apply isOk_bind (push_isOk cs rg bit_machine.STEP_BACK n); rintro ⟨(_ | _), cs1, rg1⟩; swap; · exact ⟨_, rfl⟩
     apply isOk_bind (push_isOk cs1 rg1 bit_machine.STEP_GOTO _); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩)

private theorem exec_disconnect_isOk (tys : Slice types.TyEntry) (tl : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nl : Std.Usize) (nd : node.Node)
    (c : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_disconnect tys tl nodes roots nl nd c rf wf cs rg) := by
  unfold bit_machine.exec_disconnect
  bind_res (node_at_total nodes nl nd.left) as n
  simp only [lift, bind_tc_ok]
  by_cases h1 : UScalar.cast .Usize nd.right ≥ nl; · simp only [h1, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [h1, ↓reduceIte, slice_len_ok, bind_tc_ok]
  by_cases h2 : UScalar.cast .Usize nd.right ≥ Slice.len roots; · simp only [h2, ↓reduceIte]; exact ⟨_, rfl⟩
  have hlt : (UScalar.cast .Usize nd.right).val < roots.length := by
    have : ¬ ((Slice.len roots).val ≤ (UScalar.cast .Usize nd.right).val) := h2; rw [Slice.len_val] at this; omega
  simp only [h2, ↓reduceIte, slice_index_usize_ok roots _ hlt, bind_tc_ok]
  bind_res (ty_width_total tys tl n.src_ty) as w
  bind_res (ty_width_total tys tl nd.src_ty) as w1
  bind_res (ty_split_total tys tl n.tgt_ty types.TY_PROD) as ⟨b, _⟩
  bind_res (ty_width_total tys tl n.tgt_ty) as w2
  bind_res (ty_width_total tys tl b) as w3
  bind_opt (checked_add_isOk w1 256#u32) as w4
  apply isOk_ite_l; intro _
  apply isOk_bind (new_frame_isOk _ _ wf rg w); rintro ⟨(_ | _), wf1, rg1⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (write_buf_isOk c wf1 rg1 _ 0#u32 256#u32); rintro ⟨(_ | _), c1, wf2⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (copy_isOk c1 rf wf2 rg1 w1); rintro ⟨(_ | _), c2, wf3⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (move_frame_isOk rf wf3 rg1); rintro ⟨(_ | _), _, rg2⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (new_frame_isOk _ _ wf3 rg2 w2); rintro ⟨(_ | _), _, rg3⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (push_isOk cs rg3 bit_machine.STEP_DROP_FRAME 0#u32); rintro ⟨(_ | _), cs1, rg4⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (push_isOk cs1 rg4 bit_machine.STEP_DROP_FRAME 0#u32); rintro ⟨(_ | _), cs2, rg5⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (push_isOk cs2 rg5 bit_machine.STEP_GOTO nd.right); rintro ⟨(_ | _), cs3, rg6⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (push_isOk cs3 rg6 bit_machine.STEP_COPY_FWD w3); rintro ⟨(_ | _), cs4, rg7⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (push_isOk cs4 rg7 bit_machine.STEP_MOVE_FRAME 0#u32); rintro ⟨(_ | _), cs5, rg8⟩; swap; · exact ⟨_, rfl⟩
  dsimp only [uncurry]
  apply isOk_bind (push_isOk cs5 rg8 bit_machine.STEP_GOTO nd.left); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩

private theorem exec_jet_isOk (env : bit_machine.Environment) (tys : Slice types.TyEntry) (tl : Std.Usize)
    (n : node.Node) (c : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_jet env tys tl n c rf wf rg) := by
  unfold bit_machine.exec_jet
  apply isOk_bind (let ⟨r, hr, _⟩ := WP.spec_imp_exists (Bitcoin.input_width_total env n.aux0); ⟨r, hr⟩)
  rintro (k | e); swap; · apply isOk_bind (jet_error_isOk e); intro _; exact ⟨_, rfl⟩
  apply isOk_bind (let ⟨r, hr, _⟩ := WP.spec_imp_exists (Bitcoin.output_width_total env n.aux0); ⟨r, hr⟩)
  rintro (k1 | e); swap; · apply isOk_bind (jet_error_isOk e); intro _; exact ⟨_, rfl⟩
  bind_res (ty_width_total tys tl n.src_ty) as w
  bind_res (ty_width_total tys tl n.tgt_ty) as w1
  split; · exact ⟨_, rfl⟩
  split; · exact ⟨_, rfl⟩
  bind_res (top_total rf rg.read_len) as f
  bind_res (top_total wf rg.write_len) as f1
  bind_res (advance_isOk f k) as _
  bind_res (advance_isOk f1 k1) as cur
  apply isOk_bind (let ⟨x, hx, _⟩ := WP.spec_imp_exists (Bitcoin.dispatch_total env n.aux0 c f.cursor f1.cursor); ⟨x, hx⟩)
  rintro ⟨(_ | e), c1⟩; swap; · dsimp only [uncurry]; apply isOk_bind (jet_error_isOk e); intro _; exact ⟨_, rfl⟩
  dsimp only [uncurry]; rw [with_cursor_eq, bind_tc_ok]
  apply isOk_bind (set_top_isOk wf rg.write_len _); rintro ⟨_, _⟩; exact ⟨_, rfl⟩

private theorem exec_node_isOk (env : bit_machine.Environment) (tys : Slice types.TyEntry) (tl : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nl : Std.Usize)
    (wb wdb c : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (rg : bit_machine.Regs) (idx : Std.U32) :
    IsOk (bit_machine.exec_node env tys tl nodes roots nl wb wdb c rf wf cs rg idx) := by
  unfold bit_machine.exec_node
  bind_res (node_at_total nodes nl idx) as n
  apply isOk_ite_l; intro _
  apply isOk_ite
  · intro _; bind_res (ty_width_total tys tl n.src_ty) as w
    apply isOk_bind (copy_isOk c rf wf rg w); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩
  intro _; apply isOk_ite (fun _ => by apply isOk_bind (exec_inj_isOk tys tl n c wf cs rg 0#u8); rintro ⟨_, _, _, _, _⟩; exact ⟨_, rfl⟩)
  intro _; apply isOk_ite (fun _ => by apply isOk_bind (exec_inj_isOk tys tl n c wf cs rg 1#u8); rintro ⟨_, _, _, _, _⟩; exact ⟨_, rfl⟩)
  intro _; apply isOk_ite (fun _ => by apply isOk_bind (push_isOk cs rg bit_machine.STEP_GOTO n.left); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩)
  intro _; apply isOk_ite (fun _ => by apply isOk_bind (exec_drop_isOk tys tl n rf cs rg); rintro ⟨_, _, _, _⟩; exact ⟨_, rfl⟩)
  intro _; apply isOk_ite
  · intro _; rw [slice_len_ok, bind_tc_ok, slice_len_ok, bind_tc_ok]
    apply isOk_bind (exec_comp_isOk tys tl nodes nl n _ _ wf cs rg); rintro ⟨_, _, _, _⟩; exact ⟨_, rfl⟩
  intro _; apply isOk_ite (fun _ => by apply isOk_bind (exec_case_isOk tys tl n c rf cs rg); rintro ⟨_, _, _, _⟩; exact ⟨_, rfl⟩)
  intro _; apply isOk_ite (fun _ => by apply isOk_bind (exec_case_isOk tys tl n c rf cs rg); rintro ⟨_, _, _, _⟩; exact ⟨_, rfl⟩)
  intro _; apply isOk_ite (fun _ => by apply isOk_bind (exec_case_isOk tys tl n c rf cs rg); rintro ⟨_, _, _, _⟩; exact ⟨_, rfl⟩)
  intro _; apply isOk_ite
  · intro _
    apply isOk_bind (push_isOk cs rg bit_machine.STEP_GOTO n.right); rintro ⟨(_ | _), cs1, rg1⟩; swap; · exact ⟨_, rfl⟩
    dsimp only [uncurry]
    apply isOk_bind (push_isOk cs1 rg1 bit_machine.STEP_GOTO n.left); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩
  intro _; apply isOk_ite (fun _ => exec_disconnect_isOk tys tl nodes roots nl n c rf wf cs rg)
  intro _; apply isOk_ite
  · intro _; bind_res (ty_width_total tys tl n.tgt_ty) as w
    apply isOk_ite
    · intro _; apply isOk_ite_l; intro _
      apply isOk_bind (write_buf_isOk c wf rg wb n.left w); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩
    · intro _; apply isOk_bind (write_buf_isOk c wf rg wdb n.left w); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩
  intro _; apply isOk_ite
  · intro _; bind_res (ty_width_total tys tl n.tgt_ty) as w
    apply isOk_ite
    · intro _; apply isOk_ite_l; intro _
      apply isOk_bind (write_buf_isOk c wf rg wb n.left w); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩
    · intro _; apply isOk_bind (write_buf_isOk c wf rg wdb n.left w); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩
  intro _; apply isOk_ite_l; intro _
  apply isOk_ite_r; intro _
  apply isOk_bind (exec_jet_isOk env tys tl n c rf wf rg); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩

theorem exec_step_total (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (step : bit_machine.CallStep) :
    ∃ r cells' rf' wf' cs' regs',
      bit_machine.exec_step env tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs step =
        ok (r, cells', rf', wf', cs', regs') := by
  apply isOk_of_res6; unfold bit_machine.exec_step
  split; · exact exec_node_isOk env tys ty_len nodes roots node_len witness_bits word_bits cells rf wf cs regs step.arg
  split; · apply isOk_bind (move_frame_isOk rf wf regs); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩
  split; · apply isOk_bind (drop_frame_isOk rf regs); rintro ⟨_, _⟩; exact ⟨_, rfl⟩
  split
  · apply isOk_bind (copy_isOk cells rf wf regs step.arg); rintro ⟨(_ | _), _, _⟩; swap; · exact ⟨_, rfl⟩
    apply isOk_bind (fwd_isOk rf regs step.arg); rintro ⟨_, _⟩; exact ⟨_, rfl⟩
  split; · apply isOk_bind (back_isOk rf regs step.arg); rintro ⟨_, _⟩; exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩

private theorem run_loop_isOk (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (tl : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nl : Std.Usize)
    (wb wdb cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame)
    (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) (rem : Std.U32) :
    IsOk (bit_machine.run_loop env tys tl nodes roots nl wb wdb cells rf wf cs regs rem) := by
  have hspec : bit_machine.run_loop env tys tl nodes roots nl wb wdb cells rf wf cs regs rem ⦃ fun _ => True ⦄ := by
    unfold bit_machine.run_loop
    apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, r) => r.val) (inv := fun _ => True)
    · rintro ⟨c, rfr, wfr, cst, rg, r⟩ _
      apply WP.exists_imp_spec; unfold bit_machine.run_loop.body
      by_cases hgt : rg.stack_len > 0#u32
      · by_cases hr0 : r = 0#u32
        · simp only [hgt, hr0, ↓reduceIte]; exact ⟨.done _, rfl, trivial⟩
        · have hrp : 1 ≤ r.val := by have : r.val ≠ 0 := fun h => hr0 ((u32_eq_iff _ _).mpr h); omega
          have hsp : 1 ≤ rg.stack_len.val := by have : (0#u32).val < rg.stack_len.val := hgt; change 0 < _ at this; omega
          obtain ⟨r1, hr1, hr1v⟩ := u32_sub_ok (x := r) (y := 1#u32) (by change 1 ≤ r.val; omega)
          change r1.val = r.val - 1 at hr1v
          obtain ⟨i, hi, _⟩ := u32_sub_ok (x := rg.stack_len) (y := 1#u32) (by change 1 ≤ rg.stack_len.val; omega)
          simp only [hgt, hr0, ↓reduceIte, hr1, hi, lift, slice_len_ok, bind_tc_ok]
          by_cases hge : UScalar.cast .Usize i ≥ Slice.len cst
          · simp only [hge, ↓reduceIte]; exact ⟨.done _, rfl, trivial⟩
          · have hlt : (UScalar.cast .Usize i).val < cst.length := by
              have : ¬ ((Slice.len cst).val ≤ (UScalar.cast .Usize i).val) := hge; rw [Slice.len_val] at this; omega
            obtain ⟨res, c1, rf1, wf1, cs1, rg1, hst⟩ :=
              exec_step_total env tys tl nodes roots nl wb wdb c rfr wfr cst { rg with stack_len := i } (cst.val[(UScalar.cast .Usize i).val]'hlt)
            simp only [hge, ↓reduceIte, slice_index_usize_ok cst _ hlt, hst, bind_tc_ok, uncurry]
            cases res with
            | Ok _ => exact ⟨.cont (c1, rf1, wf1, cs1, rg1, r1), rfl, trivial, by dsimp only; omega⟩
            | Err _ => exact ⟨.done _, rfl, trivial⟩
      · simp only [hgt, ↓reduceIte]; exact ⟨.done _, rfl, trivial⟩
    · trivial
  obtain ⟨x, hx, _⟩ := WP.spec_imp_exists hspec; exact ⟨x, hx⟩

theorem run_total (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (max_steps : Std.U32) :
    ∃ res cells' rf' wf' cs',
      bit_machine.run env tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps =
        ok (res, cells', rf', wf', cs') := by
  apply isOk_of_res5; unfold bit_machine.run
  rw [slice_len_ok, bind_tc_ok]; apply isOk_ite_l; intro _
  rw [slice_len_ok, bind_tc_ok]; apply isOk_ite_l; intro _
  rw [slice_len_ok, bind_tc_ok]; apply isOk_ite_l; intro _
  rw [show lift (UScalar.cast .Usize root_idx) = ok (UScalar.cast .Usize root_idx) from rfl, bind_tc_ok]
  apply isOk_ite_l; intro _
  bind_res (node_at_total nodes node_len root_idx) as n
  bind_res (ty_width_total tys ty_len n.src_ty) as w
  bind_res (ty_width_total tys ty_len n.tgt_ty) as w1
  bind_opt (checked_add_isOk w w1) as w2
  rw [slice_len_ok, bind_tc_ok, bits_fit_refines, bind_tc_ok]
  apply isOk_ite_r; intro _
  rw [slice_len_ok, bind_tc_ok]; apply isOk_ite_l; intro hrf
  rw [slice_len_ok, bind_tc_ok]; apply isOk_ite_l; intro hwf
  rw [core.slice.Slice.is_empty, slice_len_ok, bind_tc_ok]
  apply isOk_ite_l; intro hcs
  have h0rf : (0#usize).val < rf.length := by
    have : ¬ ((Slice.len rf).val < (2#usize).val) := hrf; rw [Slice.len_val] at this; change ¬ (rf.length < 2) at this; change 0 < rf.length; omega
  have h0wf : (0#usize).val < wf.length := by
    have : ¬ ((Slice.len wf).val < (2#usize).val) := hwf; rw [Slice.len_val] at this; change ¬ (wf.length < 2) at this; change 0 < wf.length; omega
  have h0cs : (0#usize).val < cs.length := by
    have hne : Slice.len cs ≠ 0#usize := fun h => hcs (by rw [h]; decide)
    have : (Slice.len cs).val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h)
    rw [Slice.len_val] at this; change 0 < cs.length; omega
  rw [slice_update_ok rf 0#usize _ h0rf, bind_tc_ok,
    slice_update_ok wf 0#usize _ h0wf, bind_tc_ok,
    slice_update_ok cs 0#usize _ h0cs, bind_tc_ok]
  apply isOk_bind (run_loop_isOk env tys ty_len nodes roots node_len witness_bits word_bits cells _ _ _ _ max_steps)
  rintro ⟨c1, rf1, wf1, cs1, rg1, _ | _⟩
  · dsimp only [uncurry]
    apply isOk_ite_l; intro _
    apply isOk_ite_l; intro _
    bind_res (top_total wf1 rg1.write_len) as _
    apply isOk_ite_l; intro _; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem exec_into_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32) (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (max_steps : Std.U32) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps = ok (res, cells', rf', wf', cs') :=
  run_total .Core tys ty_len nodes roots node_len root_idx witness_bits word_bits cells rf wf cs max_steps

theorem exec_into_bitcoin_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32) (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (max_steps : Std.U32) (bitcoin : jets.bitcoin.BitcoinRun) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into_bitcoin tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps bitcoin = ok (res, cells', rf', wf', cs') :=
  run_total (.Bitcoin bitcoin) tys ty_len nodes roots node_len root_idx witness_bits word_bits cells rf wf cs max_steps

theorem exec_into_elements_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32) (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (max_steps : Std.U32) (elements : jets.elements.ElementsRun) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into_elements tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps elements = ok (res, cells', rf', wf', cs') :=
  run_total (.Elements elements) tys ty_len nodes roots node_len root_idx witness_bits word_bits cells rf wf cs max_steps

/-! ### 6. Primitive instruction refinements against `Simplicity.BitMachine.exec` -/

private theorem frame_with_cursor_self (f : bit_machine.Frame) (h : f._pad = 0#u32) :
    ({ f with cursor := f.cursor, _pad := 0#u32 } : bit_machine.Frame) = f := by
  cases f; simp only at h; subst h; rfl

private theorem frame_with_cursor_comp (f : bit_machine.Frame) (c₁ c₂ : Std.U32) :
    ({ ({ f with cursor := c₁, _pad := 0#u32 } : bit_machine.Frame) with cursor := c₂, _pad := 0#u32 } : bit_machine.Frame) =
      { f with cursor := c₂, _pad := 0#u32 } := rfl

private theorem write_bit_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s) (b : Bool)
    (hexec : Simplicity.BitMachine.exec (.write b) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ (cells' : Slice Std.U8) (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.write_len.val - 1 ∧ c.val = w.cursor.val + 1 ∧ cells'.length = cells.length ∧
      bit_machine.write_bit cells wf regs (if b then 1#u8 else 0#u8) =
        ok (core.result.Result.Ok (), cells', wf.set idx { w with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells' rf (wf.set idx { w with cursor := c, _pad := 0#u32 }) regs s' ∧
      (∀ q, q ≠ w.cursor.val → bitAt cells' q = bitAt cells q) := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  intro w; have hw_m : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok hw_pos hst.write_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hempty; injection hexec with hs'; subst hs'; unfold bit_machine.write_bit
    obtain ⟨r1, hr1, hr1s⟩ := advance_spec w 1#u32
    rw [if_pos (by have := hw_m.end_eq; change w.cursor.val + 1 ≤ _; omega)] at hr1s
    obtain ⟨c, rfl, hcv⟩ := hr1s; change c.val = w.cursor.val + 1 at hcv
    obtain ⟨r2, c1, hr2, hr2s⟩ := set_bit_refines cells w.cursor (if b then 1#u8 else 0#u8)
    have hcur : w.cursor.val < 8 * cells.length := by
      have hw_e : w.«end».val ≤ regs.cell_top.val := hst.write_end_le (regs.write_len.val - 1) (by omega)
      have := hst.cell_top_le; have := hw_m.end_eq; omega
    rw [if_pos hcur] at hr2s; obtain ⟨rfl, hl1, hbs, hbo⟩ := hr2s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨c1, idx, c, hidx, hcv, hl1,
      by simp [htop, hr1, hr2, with_cursor_eq, hset], ?_, hbo⟩
    have hcm := CellsMatch.singleton c1 w.cursor.val b (by rw [hbs]; cases b <;> rfl)
    simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.length_singleton] using
      hst.advance_write [some b] hempty hl1 c idx hidx hcv hcm (fun q hq => hbo q (by change ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + 1) at hq; omega))
  · cases hexec

private theorem skip_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s) (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.skip n.val) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.write_len.val - 1 ∧ c.val = w.cursor.val + n.val ∧
      bit_machine.skip wf regs n =
        ok (core.result.Result.Ok (), wf.set idx { w with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells rf (wf.set idx { w with cursor := c, _pad := 0#u32 }) regs s' := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  intro w; have hw_m : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok hw_pos hst.write_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hempty; injection hexec with hs'; subst hs'; unfold bit_machine.skip
    obtain ⟨r1, hr1, hr1s⟩ := advance_spec w n
    rw [if_pos (by have := hw_m.end_eq; omega)] at hr1s; obtain ⟨c, rfl, hcv⟩ := hr1s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨idx, c, hidx, hcv, by simp [htop, hr1, with_cursor_eq, hset], ?_⟩
    simpa only [List.reverse_replicate, List.length_replicate] using
      hst.advance_write (List.replicate n.val none) (by simp [hempty]) rfl c idx hidx
        (by change c.val = w.cursor.val + (List.replicate n.val none).length; simp [hcv])
        (CellsMatch.replicate_none cells w.cursor.val n.val) (fun _ _ => rfl)
  · cases hexec

private theorem copy_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s) (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.copy n.val) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ (cells' : Slice Std.U8) (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.write_len.val - 1 ∧ c.val = w.cursor.val + n.val ∧ cells'.length = cells.length ∧
      bit_machine.copy cells rf wf regs n =
        ok (core.result.Result.Ok (), cells', wf.set idx { w with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells' rf (wf.set idx { w with cursor := c, _pad := 0#u32 }) regs s' ∧
      (∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + n.val) → bitAt cells' q = bitAt cells q) := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  intro w; let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_le; omega)
  have hr_m : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have hw_m : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  have htop_r : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok hr_pos hst.read_len_le
  have htop_w : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok hw_pos hst.write_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hcond; rcases hcond with ⟨hrn, hwe⟩; injection hexec with hs'; subst hs'; unfold bit_machine.copy
    obtain ⟨r2, hr2, hr2s⟩ := advance_spec r n; rw [if_pos (by have := hr_m.end_eq; omega)] at hr2s; obtain ⟨_, rfl, _⟩ := hr2s
    obtain ⟨r3, hr3, hr3s⟩ := advance_spec w n; rw [if_pos (by have := hw_m.end_eq; omega)] at hr3s; obtain ⟨c, rfl, hcv⟩ := hr3s
    have hdj : w.cursor.val ≤ r.cursor.val ∨ r.cursor.val + n.val ≤ w.cursor.val := by
      have := hr_m.cursor_eq; have := hw_m.cursor_eq; have := hr_m.end_eq; have := hw_m.end_eq
      have hd : FramesDisjoint r w := hst.rw_disjoint _ _ (by omega) (by omega)
      rcases hd with h | h <;> omega
    obtain ⟨r4, c1, hr4, hr4s⟩ := copy_bits_refines cells r.cursor w.cursor n hdj
    have hbd : r.cursor.val + n.val ≤ 8 * cells.length ∧ w.cursor.val + n.val ≤ 8 * cells.length ∧
        r.cursor.val + n.val ≤ U32.max ∧ w.cursor.val + n.val ≤ U32.max := by
      have hre : r.«end».val ≤ regs.cell_top.val := hst.read_end_le _ (by omega)
      have hwe' : w.«end».val ≤ regs.cell_top.val := hst.write_end_le _ (by omega)
      have := hst.cell_top_le; have := u32_val_le_max r.«end»; have := u32_val_le_max w.«end»
      have := hr_m.end_eq; have := hw_m.end_eq; omega
    rw [if_pos hbd] at hr4s; obtain ⟨rfl, hl1, hcp, hpr⟩ := hr4s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨c1, idx, c, hidx, hcv, hl1,
      by simp [htop_r, htop_w, hr2, hr3, hr4, with_cursor_eq, hset],
      ?_, hpr⟩
    set bits := s.activeReadFrame.nextData.take n.val
    have hbl : bits.length = n.val := by simp [bits, Nat.min_eq_left hrn]
    simpa only [hbl] using hst.advance_write bits (by omega) hl1 c idx hidx (by change c.val = w.cursor.val + bits.length; omega)
      ((hr_m.cells_next.take n.val).copy_range fun k hk => hcp k (by omega)) (by simpa only [hbl] using hpr)
  · cases hexec

private theorem write_buf_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s)
    (buf : Slice Std.U8) (off n : Std.U32) (cs : List Simplicity.BitMachine.Cell)
    (hcs_len : cs.length = n.val) (hbuf_len : off.val + n.val ≤ 8 * buf.length)
    (hbuf_u32 : off.val + n.val ≤ U32.max) (hbuf_match : CellsMatch buf off.val cs)
    (hexec : Simplicity.BitMachine.exec (.writeCells cs) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ (cells' : Slice Std.U8) (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.write_len.val - 1 ∧ c.val = w.cursor.val + n.val ∧ cells'.length = cells.length ∧
      bit_machine.write_buf cells wf regs buf off n =
        ok (core.result.Result.Ok (), cells', wf.set idx { w with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells' rf (wf.set idx { w with cursor := c, _pad := 0#u32 }) regs s' ∧
      (∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + n.val) → bitAt cells' q = bitAt cells q) := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  intro w; have hw_m : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok hw_pos hst.write_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hwe; injection hexec with hs'; subst hs'; unfold bit_machine.write_buf
    obtain ⟨r1, hr1, hr1s⟩ := advance_spec w n; rw [if_pos (by have := hw_m.end_eq; omega)] at hr1s; obtain ⟨c, rfl, hcv⟩ := hr1s
    obtain ⟨r2, c1, hr2, hr2s⟩ := copy_from_buf_refines cells w.cursor buf off n
    have hbd : off.val + n.val ≤ 8 * buf.length ∧ w.cursor.val + n.val ≤ 8 * cells.length ∧
        off.val + n.val ≤ U32.max ∧ w.cursor.val + n.val ≤ U32.max := by
      have hwe' : w.«end».val ≤ regs.cell_top.val := hst.write_end_le _ (by omega)
      have := hst.cell_top_le; have := u32_val_le_max w.«end»; have := hw_m.end_eq; omega
    rw [if_pos hbd] at hr2s; obtain ⟨rfl, hl1, hcp, hpr⟩ := hr2s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨c1, idx, c, hidx, hcv, hl1,
      by simp [htop, hr1, hr2, with_cursor_eq, hset], ?_, hpr⟩
    exact hst.advance_write cs hwe hl1 c idx hidx (by change c.val = w.cursor.val + cs.length; omega)
      (hbuf_match.copy_range fun k hk => hcp k (by omega)) (by simpa only [hcs_len] using hpr)
  · cases hexec

private theorem fwd_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s) (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.fwd n.val) s = .running s') :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.read_len.val - 1 ∧ c.val = r.cursor.val + n.val ∧
      bit_machine.fwd rf regs n =
        ok (core.result.Result.Ok (), rf.set idx { r with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells (rf.set idx { r with cursor := c, _pad := 0#u32 }) wf regs s' := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  intro r; have hr_m : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok hr_pos hst.read_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hnext; injection hexec with hs'; subst hs'; unfold bit_machine.fwd
    obtain ⟨r1, hr1, hr1s⟩ := advance_spec r n; rw [if_pos (by have := hr_m.end_eq; omega)] at hr1s; obtain ⟨c, rfl, hcv⟩ := hr1s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := rf) { r with cursor := c, _pad := 0#u32 } hr_pos hst.read_len_le
    refine ⟨idx, c, hidx, hcv, by simp [htop, hr1, with_cursor_eq, hset], ?_⟩
    exact hst.move_read_cursor _
      (by simp [List.reverse_append, List.append_assoc])
      (by simp [Simplicity.BitMachine.readSize]; omega)
      c idx hidx (by change c.val = r.start.val + _; simp; have := hr_m.cursor_eq; omega)
  · cases hexec

private theorem back_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s) (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.bwd n.val) s = .running s') :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.read_len.val - 1 ∧ c.val = r.cursor.val - n.val ∧
      bit_machine.back rf regs n =
        ok (core.result.Result.Ok (), rf.set idx { r with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells (rf.set idx { r with cursor := c, _pad := 0#u32 }) wf regs s' := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  intro r; have hr_m : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok hr_pos hst.read_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hprev; injection hexec with hs'; subst hs'; unfold bit_machine.back
    obtain ⟨o, ho, hos⟩ := u32_checked_sub_spec r.cursor n
    rw [if_pos (by have := hr_m.cursor_eq; omega)] at hos; obtain ⟨c, rfl, hcv⟩ := hos
    have hsl : r.start.val ≤ c.val := by have := hr_m.cursor_eq; omega
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := rf) { r with cursor := c, _pad := 0#u32 } hr_pos hst.read_len_le
    refine ⟨idx, c, hidx, hcv, by simp [htop, ho, hsl, with_cursor_eq, hset], ?_⟩
    exact hst.move_read_cursor _
      (by rw [← List.append_assoc, ← List.reverse_append, List.take_append_drop])
      (by simp [Simplicity.BitMachine.readSize]; omega)
      c idx hidx (by change c.val = r.start.val + _; simp; have := hr_m.cursor_eq; omega)
  · cases hexec

private theorem new_frame_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s) (n : Std.U32)
    (hcells_cap : Simplicity.BitMachine.runStateCells s + n.val ≤ min (8 * cells.length) U32.max)
    (hframes_cap : Simplicity.BitMachine.runStateFrames s + 1 ≤ min (min rf.length wf.length) U32.max) :
    ∃ (idx : Std.Usize) (e l : Std.U32),
      idx.val = regs.write_len.val ∧ e.val = regs.cell_top.val + n.val ∧ l.val = regs.write_len.val + 1 ∧
      let fNew : bit_machine.Frame := { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 }
      bit_machine.new_frame (Slice.len cells) (Slice.len rf) wf regs n =
        ok (core.result.Result.Ok (), wf.set idx fNew, { regs with cell_top := e, write_len := l }) ∧
      RefinesState cells rf (wf.set idx fNew) { regs with cell_top := e, write_len := l }
        ⟨s.inactiveReadFrames, s.activeReadFrame,
         Simplicity.BitMachine.newWriteFrame n.val,
         s.activeWriteFrame :: s.inactiveWriteFrames⟩ := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hfr := hst.frames_eq; unfold bit_machine.new_frame; simp only [slice_len_ok, lift, bind_tc_ok]
  set cap := if Slice.len rf < Slice.len wf then Slice.len rf else Slice.len wf
  have hcap_eq : (if Slice.len rf < Slice.len wf then ok (Slice.len rf) else ok (Slice.len wf)) = ok cap := by
    by_cases h : Slice.len rf < Slice.len wf <;> simp [cap, h]
  have hcap_v : cap.val = min rf.length wf.length := by
    by_cases hlt : Slice.len rf < Slice.len wf
    · have : rf.length < wf.length := by simpa [Slice.len_val] using hlt
      simp only [cap, hlt, ↓reduceIte, Slice.len_val]; omega
    · have : wf.length ≤ rf.length := by
        have h : ¬ ((Slice.len rf).val < (Slice.len wf).val) := hlt; simp only [Slice.len_val] at h; omega
      simp only [cap, hlt, ↓reduceIte, Slice.len_val]; omega
  set idx := UScalar.cast .Usize regs.write_len
  have hwc : idx.val = regs.write_len.val := U32.cast_Usize_val_eq _
  have hrc : (UScalar.cast .Usize regs.read_len).val = regs.read_len.val := U32.cast_Usize_val_eq _
  have h1 : ¬ (idx ≥ cap) := by show ¬ (cap.val ≤ idx.val); omega
  obtain ⟨i2, hi2, hi2v⟩ := usize_sub_ok (x := cap) (y := idx) (by omega)
  have h2 : ¬ (UScalar.cast .Usize regs.read_len ≥ i2) := by show ¬ (i2.val ≤ _); omega
  obtain ⟨o, ho, hos⟩ := u32_checked_add_spec regs.cell_top n
  rw [if_pos (by rw [hst.cell_top_eq]; omega)] at hos; obtain ⟨e, rfl, hev⟩ := hos
  have hfit : e.val ≤ 8 * cells.length := by rw [hev, hst.cell_top_eq]; omega
  obtain ⟨r, hr, hrs⟩ := inc_spec regs.write_len; rw [if_pos (by omega)] at hrs; obtain ⟨l, rfl, hlv⟩ := hrs
  have h3 : ¬ (idx ≥ Slice.len wf) := by show ¬ ((Slice.len wf).val ≤ idx.val); rw [Slice.len_val, hwc]; omega
  let fNew : bit_machine.Frame := { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 }
  refine ⟨idx, e, l, hwc, hev, hlv, ?_, ?_⟩
  · rw [hcap_eq, bind_tc_ok]
    simp only [h1, ↓reduceIte, hi2, bind_tc_ok, h2, ho, bits_fit_refines,
      show decide (e.val ≤ 8 * (Slice.len cells).val) = true by rw [Slice.len_val]; exact decide_eq_true hfit,
      hr, h3, slice_update_ok wf idx fNew (by omega), fNew]
  refine
    { read_len_eq := hst.read_len_eq, write_len_eq := by have := hst.write_len_eq; dsimp only; simp; omega
      read_len_le := hst.read_len_le, write_len_le := by dsimp only; rw [Slice.set_length]; omega
      cell_top_eq := by
        dsimp only; rw [Simplicity.BitMachine.exec_newFrame_cells (n := n.val) (s := s) rfl, ← hst.cell_top_eq]; exact hev
      cell_top_le := hfit, active_read := hst.active_read, inactive_reads := hst.inactive_reads
      active_write := by
        dsimp only; rw [slice_set_get, if_pos (by omega)]
        exact ⟨by simp, by simp [hev], rfl, CellsMatch.nil _ _⟩
      inactive_writes := fun j hj => by
        dsimp only at hj ⊢; rw [slice_set_get, if_neg (by omega)]
        by_cases ht : j = regs.write_len.val - 1
        · subst ht; simpa only [show l.val - 2 - (regs.write_len.val - 1) = 0 by omega, List.getElem_cons_zero] using hst.active_write
        · simpa only [show l.val - 2 - j = (regs.write_len.val - 2 - j) + 1 by omega, List.getElem_cons_succ] using hst.inactive_writes j (by omega)
      read_end_le := fun j hj => by dsimp only; exact Nat.le_trans (hst.read_end_le j hj) (by omega)
      write_end_le := fun j hj => by
        dsimp only at hj ⊢; rw [slice_set_get]; split
        · exact Nat.le_refl _
        · exact Nat.le_trans (hst.write_end_le j (by omega)) (by omega)
      read_disjoint := hst.read_disjoint
      write_disjoint := fun i j hi hj hne => by
        dsimp only at hi hj ⊢; rw [slice_set_get, slice_set_get]; split <;> split
        · omega
        · exact Or.inr (hst.write_end_le j (by omega))
        · exact Or.inl (hst.write_end_le i (by omega))
        · exact hst.write_disjoint i j (by omega) (by omega) hne
      rw_disjoint := fun i j hi hj => by
        dsimp only at hi hj ⊢; rw [slice_set_get]; split
        · exact Or.inl (hst.read_end_le i hi)
        · exact hst.rw_disjoint i j hi (by omega) }

private theorem move_frame_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s)
    (hrf_cap : regs.read_len.val < rf.length) (hr_u32 : regs.read_len.val + 1 ≤ U32.max)
    (hexec : Simplicity.BitMachine.exec .moveFrame s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ (idx : Std.Usize) (l i1 : Std.U32),
      idx.val = regs.read_len.val ∧ l.val = regs.read_len.val + 1 ∧ i1.val = regs.write_len.val - 1 ∧
      let rNew : bit_machine.Frame := { w with cursor := w.start, _pad := 0#u32 }
      bit_machine.move_frame rf wf regs =
        ok (core.result.Result.Ok (), rf.set idx rNew, { regs with read_len := l, write_len := i1 }) ∧
      RefinesState cells (rf.set idx rNew) wf { regs with read_len := l, write_len := i1 } s' := by
  rcases s with ⟨irf, arf, ⟨wd, we⟩, iwf⟩
  cases we with | succ _ => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec | zero =>
  cases iwf with | nil => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec | cons awf' iwf' =>
  simp only [Simplicity.BitMachine.exec, Simplicity.BitMachine.Outcome.running.injEq] at hexec; subst hexec
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw2 : 2 ≤ regs.write_len.val := by have := hst.write_len_eq; simp at this; omega
  intro w; have hw_m : WriteFrameMatches cells w _ := hst.active_write; unfold bit_machine.move_frame
  have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok (by omega) hst.write_len_le
  have hnl : ¬ (regs.write_len < 2#u32) := by show ¬ (regs.write_len.val < (2#u32).val); change ¬ (regs.write_len.val < 2); omega
  have hce : w.cursor = w.«end» := (u32_eq_iff _ _).mpr (by have := hw_m.end_eq; dsimp only at this; omega)
  obtain ⟨r1, hr1, hr1s⟩ := inc_spec regs.read_len; rw [if_pos hr_u32] at hr1s; obtain ⟨l, rfl, hlv⟩ := hr1s
  set idx := UScalar.cast .Usize regs.read_len
  have hrc : idx.val = regs.read_len.val := U32.cast_Usize_val_eq _
  have hng : ¬ (idx ≥ Slice.len rf) := by show ¬ ((Slice.len rf).val ≤ idx.val); rw [Slice.len_val, hrc]; omega
  obtain ⟨i1, hi1, hi1v⟩ := u32_sub_ok (x := regs.write_len) (y := 1#u32) (by change 1 ≤ regs.write_len.val; omega)
  change i1.val = regs.write_len.val - 1 at hi1v
  let rNew : bit_machine.Frame := { w with cursor := w.start, _pad := 0#u32 }
  refine ⟨idx, l, i1, hrc, hlv, hi1v,
    by simp only [hnl, ↓reduceIte, htop, bind_tc_ok, hce, bne_self_eq_false, Bool.false_eq_true, hr1,
      lift, slice_len_ok, hng, with_cursor_eq, slice_update_ok rf idx rNew (show idx.val < rf.length by omega), hi1, rNew], ?_⟩
  refine
    { read_len_eq := by dsimp only; have := hst.read_len_eq; dsimp only at this; simp; omega
      write_len_eq := by dsimp only; have := hst.write_len_eq; dsimp only at this; simp at this; omega
      read_len_le := by dsimp only; rw [Slice.set_length]; omega
      write_len_le := by dsimp only; have := hst.write_len_le; omega
      cell_top_eq := by
        dsimp only
        rw [Simplicity.BitMachine.exec_moveFrame_cells (s := ⟨irf, arf, ⟨wd, 0⟩, awf' :: iwf'⟩)
          (s' := ⟨arf :: irf, Simplicity.BitMachine.setFrame wd.reverse, awf', iwf'⟩) (by simp [Simplicity.BitMachine.exec])]
        exact hst.cell_top_eq
      cell_top_le := hst.cell_top_le
      active_read := by
        dsimp only; rw [slice_set_get, if_pos (by omega)]
        exact ⟨by simp, by simp [Simplicity.BitMachine.setFrame]; have := hw_m.cursor_eq; have := hw_m.end_eq; dsimp only at *; omega,
          rfl, by simpa [rNew, Simplicity.BitMachine.setFrame] using hw_m.cells_match⟩
      inactive_reads := fun j hj => by
        dsimp only at hj ⊢; rw [slice_set_get, if_neg (by omega)]
        by_cases ht : j = regs.read_len.val - 1
        · subst ht; simpa only [show l.val - 2 - (regs.read_len.val - 1) = 0 by omega, List.getElem_cons_zero] using hst.active_read
        · simpa only [show l.val - 2 - j = (regs.read_len.val - 2 - j) + 1 by omega, List.getElem_cons_succ] using hst.inactive_reads j (by omega)
      active_write := by
        dsimp only; simpa only [show regs.write_len.val - 2 - (i1.val - 1) = 0 by omega, List.getElem_cons_zero] using hst.inactive_writes (i1.val - 1) (by omega)
      inactive_writes := fun j hj => by
        dsimp only at hj ⊢; simpa only [show regs.write_len.val - 2 - j = (i1.val - 2 - j) + 1 by omega, List.getElem_cons_succ] using hst.inactive_writes j (by omega)
      read_end_le := fun j hj => by
        dsimp only at hj ⊢; rw [slice_set_get]; split
        · exact hst.write_end_le (regs.write_len.val - 1) (by omega)
        · exact hst.read_end_le j (by omega)
      write_end_le := fun j hj => by dsimp only at hj ⊢; exact hst.write_end_le j (by omega)
      read_disjoint := fun i j hi hj hne => by
        dsimp only at hi hj ⊢; rw [slice_set_get, slice_set_get]; split <;> split
        · omega
        · exact (hst.rw_disjoint j (regs.write_len.val - 1) (by omega) (by omega)).symm
        · exact hst.rw_disjoint i (regs.write_len.val - 1) (by omega) (by omega)
        · exact hst.read_disjoint i j (by omega) (by omega) hne
      write_disjoint := fun i j hi hj hne => by dsimp only at hi hj ⊢; exact hst.write_disjoint i j (by omega) (by omega) hne
      rw_disjoint := fun i j hi hj => by
        dsimp only at hi hj ⊢; rw [slice_set_get]; split
        · exact hst.write_disjoint (regs.write_len.val - 1) j (by omega) (by omega) (by omega)
        · exact hst.rw_disjoint i j (by omega) (by omega) }

private theorem drop_frame_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s)
    (hexec : Simplicity.BitMachine.exec .dropFrame s = .running s')
    (hr_end : (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).«end» = regs.cell_top)
    (hrem_r : ∀ (j : Nat) (hj : j < regs.read_len.val - 1),
      (rf.val[j]'(show j < rf.length by have := hst.read_len_le; omega)).«end».val ≤
        (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).start.val)
    (hrem_w : ∀ (j : Nat) (hj : j < regs.write_len.val),
      (wf.val[j]'(show j < wf.length by have := hst.write_len_le; omega)).«end».val ≤
        (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).start.val) :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ i : Std.U32, i.val = regs.read_len.val - 1 ∧
      bit_machine.drop_frame rf regs = ok (core.result.Result.Ok (), { regs with cell_top := r.start, read_len := i }) ∧
      RefinesState cells rf wf { regs with cell_top := r.start, read_len := i } s' := by
  rcases s with ⟨irf, arf, awf, iwf⟩
  cases irf with | nil => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec | cons arf' irf' =>
  simp only [Simplicity.BitMachine.exec, Simplicity.BitMachine.Outcome.running.injEq] at hexec; subst hexec
  have hr2 : 2 ≤ regs.read_len.val := by have := hst.read_len_eq; simp at this; omega
  intro r; have hr_m : ReadFrameMatches cells r _ := hst.active_read; unfold bit_machine.drop_frame
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok (by omega) hst.read_len_le
  have hnl : ¬ (regs.read_len < 2#u32) := by show ¬ (regs.read_len.val < (2#u32).val); change ¬ (regs.read_len.val < 2); omega
  have hre : r.«end» = regs.cell_top := hr_end
  have hrev : r.«end».val = regs.cell_top.val := congrArg UScalar.val hre
  have hnl2 : ¬ (r.start > r.«end») := by show ¬ (r.«end».val < r.start.val); have := hr_m.size_eq; omega
  obtain ⟨i, hi, hiv⟩ := u32_sub_ok (x := regs.read_len) (y := 1#u32) (by change 1 ≤ regs.read_len.val; omega)
  change i.val = regs.read_len.val - 1 at hiv
  refine ⟨i, hiv, by simp only [hnl, ↓reduceIte, htop, bind_tc_ok, hre, bne_self_eq_false, Bool.false_eq_true, show ¬ (r.start > regs.cell_top) by rwa [← hre], hi], ?_⟩
  have hc := Simplicity.BitMachine.exec_dropFrame_cells (s := ⟨arf' :: irf', arf, awf, iwf⟩) (s' := ⟨irf', arf', awf, iwf⟩) rfl
  dsimp only at hc
  refine
    { read_len_eq := by dsimp only; have := hst.read_len_eq; simp at this; omega
      write_len_eq := hst.write_len_eq
      read_len_le := by dsimp only; have := hst.read_len_le; omega
      write_len_le := hst.write_len_le
      cell_top_eq := by dsimp only; have := hr_m.size_eq; dsimp only at this; have := hst.cell_top_eq; omega
      cell_top_le := by dsimp only; have := hr_m.size_eq; have := hst.cell_top_le; omega
      active_read := by dsimp only; simpa only [show regs.read_len.val - 2 - (i.val - 1) = 0 by omega, List.getElem_cons_zero] using hst.inactive_reads (i.val - 1) (by omega)
      inactive_reads := fun j hj => by dsimp only at hj ⊢; simpa only [show regs.read_len.val - 2 - j = (i.val - 2 - j) + 1 by omega, List.getElem_cons_succ] using hst.inactive_reads j (by omega)
      active_write := hst.active_write, inactive_writes := hst.inactive_writes
      read_end_le := fun j hj => by dsimp only at hj ⊢; exact hrem_r j (by omega)
      write_end_le := hrem_w
      read_disjoint := fun a b ha hb hne => by dsimp only at ha hb ⊢; exact hst.read_disjoint a b (by omega) (by omega) hne
      write_disjoint := hst.write_disjoint
      rw_disjoint := fun a b ha hb => by dsimp only at ha hb ⊢; exact hst.rw_disjoint a b (by omega) hb }

/-! ### 7. Compositional loop refinement (`run_loop` vs `Spec/Translate.lean`) -/

private theorem exec_seq_assoc (p q r : Simplicity.BitMachine.Program) (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec (.seq (.seq p q) r) s = Simplicity.BitMachine.exec (.seq p (.seq q r)) s := by
  simp only [Simplicity.BitMachine.exec]; cases Simplicity.BitMachine.exec p s <;> rfl

private theorem exec_seq_running {p q : Simplicity.BitMachine.Program} {s s₁ : Simplicity.BitMachine.RunState}
    (hp : Simplicity.BitMachine.exec p s = .running s₁) :
    Simplicity.BitMachine.exec (.seq p q) s = Simplicity.BitMachine.exec q s₁ := by
  simp only [Simplicity.BitMachine.exec, hp]

private theorem exec_prim_seq {p q : Simplicity.BitMachine.Program} {s : Simplicity.BitMachine.RunState}
    (hne : Simplicity.BitMachine.exec p s ≠ .aborted)
    (hnc : Simplicity.BitMachine.exec (.seq p q) s ≠ .crashed) :
    ∃ s₁, Simplicity.BitMachine.exec p s = .running s₁ ∧
      Simplicity.BitMachine.exec (.seq p q) s = Simplicity.BitMachine.exec q s₁ ∧
      Simplicity.BitMachine.exec q s₁ ≠ .crashed := by
  cases hp : Simplicity.BitMachine.exec p s with
  | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp]))
  | aborted => exact False.elim (hne hp)
  | running s₁ => exact ⟨s₁, rfl, exec_seq_running hp, by rwa [exec_seq_running hp] at hnc⟩

private theorem exec_prim_end {p : Simplicity.BitMachine.Program} {s : Simplicity.BitMachine.RunState}
    (hne : Simplicity.BitMachine.exec p s ≠ .aborted) (hnc : Simplicity.BitMachine.exec p s ≠ .crashed) :
    ∃ s₁, Simplicity.BitMachine.exec p s = .running s₁ := by
  cases hp : Simplicity.BitMachine.exec p s with
  | crashed => exact False.elim (hnc hp)
  | aborted => exact False.elim (hne hp)
  | running s₁ => exact ⟨s₁, rfl⟩

private theorem prim_ne_aborted_write (b) (s) : Simplicity.BitMachine.exec (.write b) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h
private theorem prim_ne_aborted_skip (n) (s) : Simplicity.BitMachine.exec (.skip n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h
private theorem prim_ne_aborted_writeCells (cs) (s) : Simplicity.BitMachine.exec (.writeCells cs) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h
private theorem prim_ne_aborted_copy (n) (s) : Simplicity.BitMachine.exec (.copy n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h
private theorem prim_ne_aborted_fwd (n) (s) : Simplicity.BitMachine.exec (.fwd n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h
private theorem prim_ne_aborted_bwd (n) (s) : Simplicity.BitMachine.exec (.bwd n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h
private theorem prim_ne_aborted_newFrame (n) (s) : Simplicity.BitMachine.exec (.newFrame n) s ≠ .aborted := by
  simp [Simplicity.BitMachine.exec]
private theorem prim_ne_aborted_moveFrame (s) : Simplicity.BitMachine.exec .moveFrame s ≠ .aborted := by
  rcases s with ⟨_, _, ⟨_, _ | _⟩, _ | _⟩ <;> simp [Simplicity.BitMachine.exec]
private theorem prim_ne_aborted_dropFrame (s) : Simplicity.BitMachine.exec .dropFrame s ≠ .aborted := by
  rcases s with ⟨_ | _, _, _, _⟩ <;> simp [Simplicity.BitMachine.exec]

private theorem exec_disconnect_peel (a b c : Nat) (cmr : List Simplicity.BitMachine.Cell)
    (p1 p2 : Simplicity.BitMachine.Program) (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec
      (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq
        (.newFrame (256 + a)) (.writeCells cmr)) (.copy a)) .moveFrame)
        (.newFrame (b + c))) p1) .moveFrame) (.copy b)) (.fwd b)) p2) .dropFrame) .dropFrame) s =
    Simplicity.BitMachine.exec
      (.seq (.newFrame (256 + a)) (.seq (.writeCells cmr) (.seq (.copy a) (.seq .moveFrame
        (.seq (.newFrame (b + c)) (.seq p1 (.seq .moveFrame (.seq (.copy b)
          (.seq (.fwd b) (.seq p2 (.seq .dropFrame .dropFrame))))))))))) s := by
  repeat rw [exec_seq_assoc]

section LoopRefinement
variable {profile : bit_machine.Environment}

private theorem exec_into_loop_done_empty
    {tys : Slice types.TyEntry} {tl : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {nl : Std.Usize} {wb wdb cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem : Std.U32} (hzero : regs.stack_len.val = 0) :
    bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      ok (cells, rf, wf, cs, regs, core.result.Result.Ok ()) := by
  unfold bit_machine.run_loop; apply loop_done; unfold bit_machine.run_loop.body
  have : ¬ (regs.stack_len > 0#u32) := by show ¬ ((0#u32).val < regs.stack_len.val); change ¬ (0 < _); omega
  simp only [this, ↓reduceIte]

private theorem exec_into_loop_step_ok
    {tys : Slice types.TyEntry} {tl : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {nl : Std.Usize} {wb wdb cells c1 : Slice Std.U8}
    {rf rf1 wf wf1 : Slice bit_machine.Frame} {cs cs1 : Slice bit_machine.CallStep}
    {regs rg1 : bit_machine.Regs} {rem : Std.U32} {P : Nat}
    (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length) (hrem : 1 ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), c1, rf1, wf1, cs1, rg1)) :
    ∃ rem1, rem1.val = rem.val - 1 ∧
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
        bit_machine.run_loop profile tys tl nodes roots nl wb wdb c1 rf1 wf1 cs1 rg1 rem1 := by
  obtain ⟨rem1, hrem1, hrem1v⟩ := u32_sub_ok (x := rem) (y := 1#u32) (by change 1 ≤ rem.val; omega)
  change rem1.val = rem.val - 1 at hrem1v; refine ⟨rem1, hrem1v, ?_⟩
  unfold bit_machine.run_loop; apply loop_cont; unfold bit_machine.run_loop.body
  have hgt : regs.stack_len > 0#u32 := by show (0#u32).val < regs.stack_len.val; change 0 < _; omega
  have hne : rem ≠ 0#u32 := u32_ne_of_val_ne (by change rem.val ≠ 0; omega)
  obtain ⟨i, hi, hiv⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  have hieq : i = iP := (u32_eq_iff _ _).mpr (by change i.val = regs.stack_len.val - 1 at hiv; omega)
  subst hieq
  have hc : (UScalar.cast .Usize i).val = P := by rw [U32.cast_Usize_val_eq]; exact hiP
  have hng : ¬ (UScalar.cast .Usize i ≥ Slice.len cs) := by
    show ¬ ((Slice.len cs).val ≤ _); rw [Slice.len_val, hc]; omega
  simp only [hgt, hne, ↓reduceIte, hrem1, hi, lift, slice_len_ok, hng,
    slice_index_eq cs hc hPlt, hstep, bind_tc_ok, uncurry]

private theorem exec_into_loop_step_err
    {tys : Slice types.TyEntry} {tl : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {nl : Std.Usize} {wb wdb cells c1 : Slice Std.U8}
    {rf rf1 wf wf1 : Slice bit_machine.Frame} {cs cs1 : Slice bit_machine.CallStep}
    {regs rg1 : bit_machine.Regs} {rem : Std.U32} {e : bit_machine.ExecError} {P : Nat}
    (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length) (hrem : 1 ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Err e, c1, rf1, wf1, cs1, rg1)) :
    bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      ok (c1, rf1, wf1, cs1, rg1, core.result.Result.Err e) := by
  obtain ⟨rem1, hrem1, _⟩ := u32_sub_ok (x := rem) (y := 1#u32) (by change 1 ≤ rem.val; omega)
  unfold bit_machine.run_loop; apply loop_done; unfold bit_machine.run_loop.body
  have hgt : regs.stack_len > 0#u32 := by show (0#u32).val < regs.stack_len.val; change 0 < _; omega
  have hne : rem ≠ 0#u32 := u32_ne_of_val_ne (by change rem.val ≠ 0; omega)
  obtain ⟨i, hi, hiv⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  have hieq : i = iP := (u32_eq_iff _ _).mpr (by change i.val = regs.stack_len.val - 1 at hiv; omega)
  subst hieq
  have hc : (UScalar.cast .Usize i).val = P := by rw [U32.cast_Usize_val_eq]; exact hiP
  have hng : ¬ (UScalar.cast .Usize i ≥ Slice.len cs) := by
    show ¬ ((Slice.len cs).val ≤ _); rw [Slice.len_val, hc]; omega
  simp only [hgt, hne, ↓reduceIte, hrem1, hi, lift, slice_len_ok, hng,
    slice_index_eq cs hc hPlt, hstep, bind_tc_ok, uncurry]

private theorem slice_val_length {α : Type} (s : Slice α) : s.val.length = s.length := rfl

local macro "somega" : tactic =>
  `(tactic| ((try simp only [slice_val_length, Slice.set_length]); omega))

private theorem slice_set_eq_get {α : Type} {s s' : Slice α} {idx : Std.Usize} {v : α}
    (heq : s.set idx v = s') {k : Nat} (hk : k < s'.val.length) (hk0 : k < s.val.length) :
    s'.val[k]'hk = if idx.val = k then v else s.val[k]'hk0 := by
  subst heq; exact slice_set_get s idx v hk

private theorem push_step {cs : Slice bit_machine.CallStep} {regs : bit_machine.Regs}
    (tag arg : Std.U32) (h1 : regs.stack_len.val < cs.length) (h2 : regs.stack_len.val < U32.max) :
    ∃ (l : Std.U32) (cs' : Slice bit_machine.CallStep) (hl : cs'.length = cs.length),
      l.val = regs.stack_len.val + 1 ∧
      bit_machine.push cs regs tag arg = ok (core.result.Result.Ok (), cs', { regs with stack_len := l }) ∧
      (∀ k (hk : k < cs.length), k ≠ regs.stack_len.val → cs'.val[k]'(by rw [slice_val_length, hl]; exact hk) = cs.val[k]'hk) ∧
      cs'.val[regs.stack_len.val]'(by rw [slice_val_length, hl]; exact h1) = { tag, arg } := by
  obtain ⟨l, idx, hl, hi, hp⟩ := push_ok (cs := cs) (regs := regs) tag arg h1 h2
  exact ⟨l, cs.set idx { tag, arg }, Slice.set_length _ _ _, hl, hp,
    fun k hk hne => by rw [slice_set_get, if_neg (by omega)],
    by rw [slice_set_get, if_pos (by omega)]⟩

/-- Structured postcondition for a `.running s'` execution of `run_loop` starting at depth `P + 1`. -/
private structure RunPost
    (profile : bit_machine.Environment)
    (tys : Slice types.TyEntry) (tl : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (nl : Std.Usize) (wb wdb : Slice Std.U8)
    (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (rem : Std.U32)
    (s : Simplicity.BitMachine.RunState) (hst : RefinesState cells rf wf regs s)
    (P steps : Nat) (hPle : P ≤ cs.length) (s' : Simplicity.BitMachine.RunState)
    (c' : Slice Std.U8) (rf' wf' : Slice bit_machine.Frame) (cs' : Slice bit_machine.CallStep)
    (rg' : bit_machine.Regs) (rem' cw' : Std.U32) : Prop where
  loop_eq : bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
    bit_machine.run_loop profile tys tl nodes roots nl wb wdb c' rf' wf' cs' rg' rem'
  refines : RefinesState c' rf' wf' rg' s'
  clen : c'.length = cells.length
  rflen : rf'.length = rf.length
  wflen : wf'.length = wf.length
  cslen : cs'.length = cs.length
  ct : rg'.cell_top = regs.cell_top
  rl : rg'.read_len = regs.read_len
  wl : rg'.write_len = regs.write_len
  sl : rg'.stack_len.val = P
  rem_ge : rem.val - steps ≤ rem'.val
  rem_le : rem'.val ≤ rem.val
  rf_eq : ∀ k (hk : k < regs.read_len.val),
    rf'.val[k]'(by have := hst.read_len_le; somega) = rf.val[k]'(by have := hst.read_len_le; somega)
  wf_old : ∀ k (hk : k < regs.write_len.val - 1),
    wf'.val[k]'(by have := hst.write_len_le; somega) = wf.val[k]'(by have := hst.write_len_le; somega)
  wf_top :
    wf'.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega) =
      { wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega)
        with cursor := cw', _pad := 0#u32 }
  cw_ge : (wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega)).cursor.val ≤ cw'.val
  cs_eq : ∀ k (hk : k < P), cs'.val[k]'(by somega) = cs.val[k]'(by somega)
  pres : ∀ q, q < regs.cell_top.val →
    ¬ ((wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega)).cursor.val ≤ q ∧ q < cw'.val) →
    bitAt c' q = bitAt cells q

private def LoopRefinesOutcome (profile : bit_machine.Environment)
    (tys : Slice types.TyEntry) (tl : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (nl : Std.Usize) (wb wdb : Slice Std.U8)
    (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (rem : Std.U32)
    (s : Simplicity.BitMachine.RunState) (hst : RefinesState cells rf wf regs s)
    (P steps : Nat) (hPle : P ≤ cs.length) : Simplicity.BitMachine.Outcome → Prop
  | .crashed => False
  | .aborted =>
      ∃ c' rf' wf' cs' rg' e,
        bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
          ok (c', rf', wf', cs', rg', core.result.Result.Err e) ∧
        (e = bit_machine.ExecError.AssertFailed ∨ e = bit_machine.ExecError.FailNode ∨
          e = bit_machine.ExecError.JetFailed)
  | .running s' =>
      ∃ c' rf' wf' cs' rg' rem' cw',
        RunPost profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps hPle s'
          c' rf' wf' cs' rg' rem' cw'

/-- Helper tactic for dispatching `exec_node` / `exec_step` by concrete opcode or step tag. -/
local macro "bm_dispatch" : tactic =>
  `(tactic| simp only [u32_eq_iff,
    step_goto_val, step_move_frame_val, step_drop_frame_val, step_copy_fwd_val, step_back_val,
    op_unit_val, op_iden_val, op_injl_val, op_injr_val, op_take_val, op_drop_val,
    op_comp_val, op_case_val, op_assertl_val, op_assertr_val, op_pair_val,
    op_disconnect_val, op_witness_val, op_word_val, op_fail_val, op_jet_val,
    Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte, slice_len_ok, bind_tc_ok, uncurry])

/-- Single-step helper for `STEP_BACK`, `STEP_MOVE_FRAME`, `STEP_DROP_FRAME`, `STEP_COPY_FWD`. -/
private theorem exec_step_tag_back {tys tl nodes roots nl wb wdb cells rf rf1 wf cs regs n}
    (h : bit_machine.back rf regs n = ok (core.result.Result.Ok (), rf1)) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs
      { tag := bit_machine.STEP_BACK, arg := n } =
    ok (core.result.Result.Ok (), cells, rf1, wf, cs, regs) := by
  unfold bit_machine.exec_step; bm_dispatch; rw [h]; rfl

private theorem exec_step_tag_move {tys tl nodes roots nl wb wdb cells rf rf1 wf cs regs rg1 arg}
    (h : bit_machine.move_frame rf wf regs = ok (core.result.Result.Ok (), rf1, rg1)) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs
      { tag := bit_machine.STEP_MOVE_FRAME, arg := arg } =
    ok (core.result.Result.Ok (), cells, rf1, wf, cs, rg1) := by
  unfold bit_machine.exec_step; bm_dispatch; rw [h]; rfl

private theorem exec_step_tag_drop {tys tl nodes roots nl wb wdb cells rf wf cs regs rg1 arg}
    (h : bit_machine.drop_frame rf regs = ok (core.result.Result.Ok (), rg1)) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs
      { tag := bit_machine.STEP_DROP_FRAME, arg := arg } =
    ok (core.result.Result.Ok (), cells, rf, wf, cs, rg1) := by
  unfold bit_machine.exec_step; bm_dispatch; rw [h]; rfl

private theorem exec_step_tag_copy_fwd {tys tl nodes roots nl wb wdb cells c1 rf rf1 wf wf1 cs regs n}
    (hcp : bit_machine.copy cells rf wf regs n = ok (core.result.Result.Ok (), c1, wf1))
    (hfwd : bit_machine.fwd rf regs n = ok (core.result.Result.Ok (), rf1)) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs
      { tag := bit_machine.STEP_COPY_FWD, arg := n } =
    ok (core.result.Result.Ok (), c1, rf1, wf1, cs, regs) := by
  unfold bit_machine.exec_step; bm_dispatch; simp [hcp, hfwd]

/-- Single-step write leaf (`iden`, `witness`, `word`, succeeding `jet`) produces `RunPost`. -/
private theorem runPost_of_write_step
    {tys tl nodes roots nl wb wdb cells c1 rf wf cs regs rem s s' idx cw1 iP P n}
    (hst : RefinesState cells rf wf regs s) (hst1 : RefinesState c1 rf (wf.set idx { wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega) with cursor := cw1, _pad := 0#u32 }) { regs with stack_len := iP } s')
    (hidx : idx.val = regs.write_len.val - 1)
    (hcw1 : cw1.val = (wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega)).cursor.val + n)
    (hclen : c1.length = cells.length)
    (hpres : ∀ q, ¬ ((wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega)).cursor.val ≤ q ∧
        q < (wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega)).cursor.val + n) →
      bitAt c1 q = bitAt cells q)
    (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length) (hfuel : 1 ≤ rem.val)
    (hiP : iP.val = P)
    (hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), c1, rf, wf.set idx { wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega) with cursor := cw1, _pad := 0#u32 }, cs, { regs with stack_len := iP })) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P 1 (by omega) (.running s') := by
  obtain ⟨rem1, hrem1v, hloop⟩ := exec_into_loop_step_ok hsl hPlt hfuel iP hiP hstep
  exact ⟨c1, rf, _, cs, _, rem1, cw1,
    { loop_eq := hloop, refines := hst1, clen := hclen, rflen := rfl, wflen := Slice.set_length _ _ _,
      cslen := rfl, ct := rfl, rl := rfl, wl := rfl, sl := hiP, rem_ge := by omega, rem_le := by omega,
      rf_eq := fun _ _ => rfl,
      wf_old := fun k hk => by rw [slice_set_get, if_neg (by omega)],
      wf_top := by rw [slice_set_get, if_pos hidx],
      cw_ge := by omega, cs_eq := fun _ _ => rfl, pres := fun q _ hq => hpres q (by omega) }⟩

/-- Reusable bump tail (`fwd n; p; bwd n`) shared by `drop`, `case`, `assertl`, `assertr`. -/
private theorem exec_bump_tail
    {tys tl nodes roots nl wb wdb cells rf wf cs cs1 regs rem rem1 n s s₁ p idxR cr1 P steps childSteps}
    (hst : RefinesState cells rf wf regs s)
    (hst1 : RefinesState cells (rf.set idxR { rf.val[regs.read_len.val - 1]'(by have := hst.read_len_eq; have := hst.read_len_le; somega) with cursor := cr1, _pad := 0#u32 }) wf { regs with stack_len := l2 } s₁)
    (hidxR : idxR.val = regs.read_len.val - 1)
    (hcr1 : cr1.val = (rf.val[regs.read_len.val - 1]'(by have := hst.read_len_eq; have := hst.read_len_le; somega)).cursor.val + n.val)
    (hPle : P ≤ cs.length) (hcs1l : cs1.length = cs.length) (hP1 : P < cs1.length)
    (hpref : ∀ k (hk : k < P), cs1.val[k]'(by somega) = cs.val[k]'(by somega))
    (hback : cs1.val[P]'hP1 = { tag := bit_machine.STEP_BACK, arg := n })
    (hrem1v : rem1.val = rem.val - 1) (hsteps : 2 + childSteps ≤ steps) (hfuel : 2 + childSteps ≤ rem.val)
    (hloop1 : bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells
        (rf.set idxR { rf.val[regs.read_len.val - 1]'(by have := hst.read_len_eq; have := hst.read_len_le; somega) with cursor := cr1, _pad := 0#u32 })
        wf cs1 { regs with stack_len := l2 } rem1)
    (hfwd : Simplicity.BitMachine.exec (.fwd n.val) s = .running s₁)
    (hnc : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s ≠ .crashed)
    (hchild : Simplicity.BitMachine.exec p s₁ ≠ .crashed →
      LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells
        (rf.set idxR { rf.val[regs.read_len.val - 1]'(by have := hst.read_len_eq; have := hst.read_len_le; somega) with cursor := cr1, _pad := 0#u32 })
        wf cs1 { regs with stack_len := l2 } rem1 s₁ hst1 (P + 1) childSteps (by omega)
        (Simplicity.BitMachine.exec p s₁)) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps hPle
      (Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s) := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hbeq : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s =
      Simplicity.BitMachine.exec (.seq p (.bwd n.val)) s₁ := by
    rw [Simplicity.BitMachine.bump, exec_seq_assoc, exec_seq_running hfwd]
  rw [hbeq] at hnc ⊢
  cases hp : Simplicity.BitMachine.exec p s₁ with
  | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp]))
  | aborted =>
    have hr := hchild (by rw [hp]; simp); rw [hp] at hr; rw [show Simplicity.BitMachine.exec (.seq p (.bwd n.val)) s₁ = .aborted by simp [Simplicity.BitMachine.exec, hp]]
    obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hr; exact ⟨c', rf', wf', cs', rg', e, hloop1.trans hl, he⟩
  | running s₂ =>
    have hr := hchild (by rw [hp]; simp); rw [hp] at hr
    rw [exec_seq_running hp] at hnc ⊢
    obtain ⟨s₃, hbwd⟩ := exec_prim_end (prim_ne_aborted_bwd n.val s₂) hnc
    rw [hbwd]; obtain ⟨c₂, rf₂, wf₂, cs₂, rg₂, rem₂, cw₂, h2⟩ := hr
    have hP2 : P < cs₂.length := by have := h2.cslen; omega
    obtain ⟨iP, _, hiPv⟩ := u32_sub_ok (x := rg₂.stack_len) (y := 1#u32) (by have := h2.sl; change 1 ≤ rg₂.stack_len.val; omega)
    have hiP : iP.val = P := by have := h2.sl; change iP.val = rg₂.stack_len.val - 1 at hiPv; omega
    obtain ⟨idxB, cr3, hidxB, hcr3, hbk, hst3⟩ := back_refines_exec (h2.refines.with_stack_len iP) n hbwd
    have hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb c₂ rf₂ wf₂ cs₂ { rg₂ with stack_len := iP } (cs₂.val[P]'hP2) =
        ok (core.result.Result.Ok (), c₂, rf₂.set idxB { rf₂.val[rg₂.read_len.val - 1]'(by have := h2.refines.read_len_eq; have := h2.refines.read_len_le; somega) with cursor := cr3, _pad := 0#u32 }, wf₂, cs₂, { rg₂ with stack_len := iP }) := by
      rw [h2.cs_eq P (by omega), hback]; exact exec_step_tag_back hbk
    obtain ⟨rem₃, hrem3v, hloop3⟩ := exec_into_loop_step_ok (rem := rem₂) h2.sl hP2 (by have := h2.rem_ge; omega) iP hiP hstep
    have hr2_top : rf₂.val[rg₂.read_len.val - 1]'(by have := h2.refines.read_len_eq; have := h2.refines.read_len_le; somega) =
        { rf.val[regs.read_len.val - 1]'(by have := hst.read_len_le; somega) with cursor := cr1, _pad := 0#u32 } := by
      have h := h2.rf_eq (regs.read_len.val - 1) (by dsimp only; omega)
      rw [slice_set_get, if_pos hidxR] at h
      simpa only [h2.rl] using h
    have hcr3_eq : cr3 = (rf.val[regs.read_len.val - 1]'(by have := hst.read_len_le; somega)).cursor := by
      rw [u32_eq_iff]; have h := hcr3; rw [hr2_top] at h; dsimp only at h; omega
    refine ⟨c₂, _, wf₂, cs₂, { rg₂ with stack_len := iP }, rem₃, cw₂,
      { loop_eq := hloop1.trans (h2.loop_eq.trans hloop3), refines := hst3, clen := h2.clen,
        rflen := by rw [Slice.set_length, h2.rflen, Slice.set_length], wflen := h2.wflen, cslen := by rw [h2.cslen, hcs1l],
        ct := h2.ct, rl := h2.rl, wl := h2.wl, sl := hiP, rem_ge := by have := h2.rem_ge; omega, rem_le := by have := h2.rem_le; omega,
        rf_eq := fun k hk => by
          have hrl : rg₂.read_len = regs.read_len := h2.rl
          have hidxB' : idxB.val = regs.read_len.val - 1 := by dsimp only at hidxB; rw [hrl] at hidxB; exact hidxB
          rw [slice_set_get]; split
          · rw [hr2_top, hcr3_eq, frame_with_cursor_comp, frame_with_cursor_self _ hst.active_read.pad_zero]
            have : k = regs.read_len.val - 1 := by omega
            subst this; rfl
          · have h := h2.rf_eq k hk; rw [slice_set_get, if_neg (by omega)] at h; exact h
        wf_old := h2.wf_old, wf_top := h2.wf_top, cw_ge := h2.cw_ge,
        cs_eq := fun k hk => by rw [h2.cs_eq k (by omega), hpref k hk], pres := h2.pres }⟩

/-- Unified handler for `case`, `assertl`, `assertr` (both `false` and `true` branches, both normal and abort). -/
private theorem exec_case_unified
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)} {tl : Std.Usize}
    {tyDenote : Fin tl.val → Simplicity.Ty} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {nl : Std.Usize} {wb wdb cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem : Std.U32} {s : Simplicity.BitMachine.RunState}
    (hwfTy : WfTyArena tys tmrs tl.val tyDenote) (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty} (hsrc_lt : nd.src_ty.val < tl.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    {P steps : Nat} (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length)
    (hP2 : P + 2 ≤ min cs.length U32.max) (iP : Std.U32) (hiP : iP.val = P)
    (hstep_case : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      (do let (r1, rf1, cs1, rg1) ← bit_machine.exec_case tys tl nd cells rf cs { regs with stack_len := iP }
          ok (r1, cells, rf1, wf, cs1, rg1)))
    (pL pR : Simplicity.BitMachine.Program)
    (hnc : Simplicity.BitMachine.exec (.branch pL pR) s ≠ .crashed)
    (hL : ∀ {rest}, s.activeReadFrame.nextData = some false :: rest →
      (pL = .abort ∧ nd.op = node.OP_ASSERTR ∧ 1 ≤ rem.val) ∨
      ∃ prog childSteps, pL = Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) prog ∧
        nd.op ≠ node.OP_ASSERTR ∧ 2 + childSteps ≤ steps ∧ 2 + childSteps ≤ rem.val ∧
        ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
          (l2 rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
          (hst1 : RefinesState cells rf1 wf { regs with stack_len := l2 } s₁),
          rf1.length = rf.length → (hcs2l : cs2.length = cs.length) →
          Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
          Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
          l2.val = P + 2 → childSteps ≤ rem1.val →
          (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
          Simplicity.BitMachine.exec prog s₁ ≠ .crashed →
          LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf1 wf cs2 { regs with stack_len := l2 } rem1 s₁ hst1
            (P + 1) childSteps (by omega) (Simplicity.BitMachine.exec prog s₁))
    (hR : ∀ {rest}, s.activeReadFrame.nextData = some true :: rest →
      (pR = .abort ∧ nd.op = node.OP_ASSERTL ∧ 1 ≤ rem.val) ∨
      ∃ prog childSteps, pR = Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) prog ∧
        nd.op ≠ node.OP_ASSERTL ∧ 2 + childSteps ≤ steps ∧ 2 + childSteps ≤ rem.val ∧
        ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
          (l2 rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
          (hst1 : RefinesState cells rf1 wf { regs with stack_len := l2 } s₁),
          rf1.length = rf.length → (hcs2l : cs2.length = cs.length) →
          Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
          Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
          l2.val = P + 2 → childSteps ≤ rem1.val →
          (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
          Simplicity.BitMachine.exec prog s₁ ≠ .crashed →
          LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf1 wf cs2 { regs with stack_len := l2 } rem1 s₁ hst1
            (P + 1) childSteps (by omega) (Simplicity.BitMachine.exec prog s₁)) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps (by omega)
      (Simplicity.BitMachine.exec (.branch pL pR) s) := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  let r₀ := rf.val[regs.read_len.val - 1]'(by have := hst.read_len_le; somega)
  have hr_m : ReadFrameMatches cells r₀ s.activeReadFrame := hst.active_read
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r₀) := top_ok hr_pos hst.read_len_le
  cases hnext : s.activeReadFrame.nextData with
  | nil => exfalso; apply hnc; unfold Simplicity.BitMachine.exec; simp [hnext]
  | cons c0 rest =>
    cases c0 with
    | none => exfalso; apply hnc; unfold Simplicity.BitMachine.exec; simp [hnext]
    | some bit =>
      have hbr : Simplicity.BitMachine.exec (.branch pL pR) s =
          Simplicity.BitMachine.exec (if bit then pR else pL) s := by
        cases bit <;> simp [Simplicity.BitMachine.exec, hnext]
      rw [hbr] at hnc ⊢
      obtain ⟨ab, _, hab_lt, _, hsp_prod, hab_eq, _⟩ := ty_split_prod_wf hwfTy hsrc_lt hsrc_eq
      obtain ⟨pad_l, pad_r, hsp_pads, hpl, hpr⟩ := sum_pads_wf hwfTy hab_lt hab_eq
      have hlt_end : r₀.cursor.val < r₀.«end».val := by have := hr_m.end_eq; rw [hnext, List.length_cons] at this; omega
      have hin_c : r₀.cursor.val < 8 * cells.length := by
        have hre : r₀.«end».val ≤ regs.cell_top.val := hst.read_end_le _ (by omega); have := hst.cell_top_le; omega
      have hbit : bitAt cells r₀.cursor.val = bit := by
        simpa only [Nat.add_zero] using hr_m.cells_next 0 (by rw [hnext]; simp) bit (by rw [hnext]; rfl)
      have hget : bit_machine.get_bit cells r₀.cursor = ok (core.result.Result.Ok (if bit then 1#u8 else 0#u8)) := by
        rw [get_bit_refines, if_pos hin_c, hbit]
      have hnl : ¬ (r₀.«end».val ≤ r₀.cursor.val) := by omega
      have h10 : (1#u8 : Std.U8) ≠ 0#u8 := by decide
      have hbranch : ∀ (pad : Std.U32) (padN : Nat) (childIdx : Std.U32) (prog : Simplicity.BitMachine.Program)
          (childSteps : Nat),
          pad.val = padN → 2 + childSteps ≤ steps → 2 + childSteps ≤ rem.val →
          (if bit then nd.op ≠ node.OP_ASSERTL ∧ pad = pad_r ∧ childIdx = nd.right
           else nd.op ≠ node.OP_ASSERTR ∧ pad = pad_l ∧ childIdx = nd.left) →
          Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + padN) prog) s ≠ .crashed →
          (∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
            (l2 rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
            (hst1 : RefinesState cells rf1 wf { regs with stack_len := l2 } s₁),
            rf1.length = rf.length → (hcs2l : cs2.length = cs.length) →
            Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
            Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
            l2.val = P + 2 → childSteps ≤ rem1.val →
            (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := childIdx }) →
            Simplicity.BitMachine.exec prog s₁ ≠ .crashed →
            LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf1 wf cs2 { regs with stack_len := l2 } rem1 s₁ hst1
              (P + 1) childSteps (by omega) (Simplicity.BitMachine.exec prog s₁)) →
          LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps (by omega)
            (Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + padN) prog) s) := by
        intro pad padN childIdx prog childSteps hpad hst_le hfuel hcond hnc' hih
        obtain ⟨s₁, hfwd_abs, _, _⟩ := exec_prim_seq (prim_ne_aborted_fwd _ s)
          (by rwa [Simplicity.BitMachine.bump, exec_seq_assoc] at hnc')
        have hfl : 1 + padN ≤ s.activeReadFrame.nextData.length := by
          simp only [Simplicity.BitMachine.exec] at hfwd_abs; split at hfwd_abs; · assumption
          · cases hfwd_abs
        obtain ⟨o, ho, hos⟩ := u32_checked_add_spec pad 1#u32
        rw [if_pos (by have := hr_m.end_eq; have := u32_val_le_max r₀.«end»; change pad.val + 1 ≤ U32.max; omega)] at hos
        obtain ⟨n, rfl, hnv⟩ := hos; have hneq : n.val = 1 + padN := by change n.val = pad.val + 1 at hnv; omega
        obtain ⟨idxR, cr1, hidxR, hcr1, hfwd, hst1⟩ :=
          fwd_refines_exec (hst.with_stack_len iP) n (by rw [hneq]; exact hfwd_abs)
        obtain ⟨l1, i0, hl1, hi0, hp1⟩ := push_ok (cs := cs) (regs := { regs with stack_len := iP }) bit_machine.STEP_BACK n (by dsimp only; omega) (by dsimp only; omega)
        obtain ⟨l2, i1, hl2, hi1, hp2⟩ := push_ok (cs := cs.set i0 { tag := bit_machine.STEP_BACK, arg := n }) (regs := { regs with stack_len := l1 }) bit_machine.STEP_GOTO childIdx
          (by dsimp only at hl1 ⊢; rw [Slice.set_length]; omega) (by dsimp only at hl1 ⊢; omega)
        have hcase_ok : bit_machine.exec_case tys tl nd cells rf cs { regs with stack_len := iP } =
            ok (core.result.Result.Ok (), rf.set idxR { r₀ with cursor := cr1, _pad := 0#u32 },
              (cs.set i0 { tag := bit_machine.STEP_BACK, arg := n }).set i1 { tag := bit_machine.STEP_GOTO, arg := childIdx },
              { regs with stack_len := l2 }) := by
          unfold bit_machine.exec_case
          cases bit <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hcond; rcases hcond with ⟨hne, rfl, rfl⟩; simp [hsp_prod, hsp_pads, htop, hnl, hget, h10, hne, ho, hfwd, hp1, hp2, r₀])
        obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step_ok (rem := rem) hsl hPlt (by omega) iP hiP (by rw [hstep_case, hcase_ok, bind_tc_ok]; rfl)
        rw [← hneq] at hnc' ⊢
        refine exec_bump_tail (childSteps := childSteps) hst (hst1.with_stack_len l2) hidxR hcr1 (by omega)
          (by rw [Slice.set_length, Slice.set_length]) (by rw [Slice.set_length, Slice.set_length]; omega)
          (fun k hk => by rw [slice_set_get, if_neg (by dsimp only at hl1 hi1; omega), slice_set_get, if_neg (by dsimp only at hi0; omega)])
          (by rw [slice_set_get, if_neg (by dsimp only at hl1 hi1; omega), slice_set_get, if_pos (by dsimp only at hi0; omega)])
          hrem1v hst_le hfuel hloop1 (by rw [hneq]; exact hfwd_abs) hnc' fun hnc_c =>
          hih _ _ l2 rem1 s₁ (hst1.with_stack_len l2) (Slice.set_length _ _ _) (by rw [Slice.set_length, Slice.set_length])
            (by rw [← (hst1.with_stack_len l2).cell_top_eq, hst.cell_top_eq])
            (by rw [← (hst1.with_stack_len l2).frames_eq, hst.frames_eq])
            (by dsimp only at hl1 hl2; omega) (by omega)
            (fun _ => by rw [slice_set_get, if_pos (by dsimp only at hl1 hi1; omega)]) hnc_c
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnc ⊢
        rcases hL hnext with ⟨rfl, hop, hrem⟩ | ⟨prog, cs_, rfl, hne, hst_le, hfuel, hih⟩
        · have herr : bit_machine.exec_case tys tl nd cells rf cs { regs with stack_len := iP } =
              ok (core.result.Result.Err bit_machine.ExecError.AssertFailed, rf, cs, { regs with stack_len := iP }) := by
            unfold bit_machine.exec_case; simp [hsp_prod, hsp_pads, htop, hnl, hget, hop]
          exact ⟨cells, rf, wf, cs, { regs with stack_len := iP }, bit_machine.ExecError.AssertFailed,
            exec_into_loop_step_err hsl hPlt hrem iP hiP (by rw [hstep_case, herr, bind_tc_ok]; rfl), Or.inl rfl⟩
        · exact hbranch pad_l _ nd.left prog cs_ hpl hst_le hfuel ⟨hne, rfl, rfl⟩ hnc hih
      · simp only [↓reduceIte] at hnc ⊢
        rcases hR hnext with ⟨rfl, hop, hrem⟩ | ⟨prog, cs_, rfl, hne, hst_le, hfuel, hih⟩
        · have herr : bit_machine.exec_case tys tl nd cells rf cs { regs with stack_len := iP } =
              ok (core.result.Result.Err bit_machine.ExecError.AssertFailed, rf, cs, { regs with stack_len := iP }) := by
            unfold bit_machine.exec_case; simp [hsp_prod, hsp_pads, htop, hnl, hget, h10, hop]
          exact ⟨cells, rf, wf, cs, { regs with stack_len := iP }, bit_machine.ExecError.AssertFailed,
            exec_into_loop_step_err hsl hPlt hrem iP hiP (by rw [hstep_case, herr, bind_tc_ok]; rfl), Or.inl rfl⟩
        · exact hbranch pad_r _ nd.right prog cs_ hpr hst_le hfuel ⟨hne, rfl, rfl⟩ hnc hih

private theorem exec_disconnect_setup
    {tys : Slice types.TyEntry} {ty_len : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem : Std.U32}
    {s s₁ s₂ s₃ s₄ s₅ : Simplicity.BitMachine.RunState} {P : Nat}
    (hst : RefinesState cells rf wf regs s)
    (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length)
    (iP : Std.U32) (hiP : iP.val = P)
    (nd ns : node.Node) (bIdx cIdx w_in w1 w2 w3 : Std.U32) (A_bs B_bs C_bs : Nat)
    (cmrCells : List Simplicity.BitMachine.Cell)
    (ht_lt_nl : nd.right.val < node_len.val) (ht_rlt : nd.right.val < roots.length)
    (hna_s : bit_machine.node_at nodes node_len nd.left = ok (core.result.Result.Ok ns))
    (hw_in : bit_machine.ty_width tys ty_len ns.src_ty = ok (core.result.Result.Ok w_in))
    (hw1 : bit_machine.ty_width tys ty_len nd.src_ty = ok (core.result.Result.Ok w1))
    (hsp_bc : bit_machine.ty_split tys ty_len ns.tgt_ty types.TY_PROD = ok (core.result.Result.Ok (bIdx, cIdx)))
    (hw2 : bit_machine.ty_width tys ty_len ns.tgt_ty = ok (core.result.Result.Ok w2))
    (hw3 : bit_machine.ty_width tys ty_len bIdx = ok (core.result.Result.Ok w3))
    (hwin_eq : w_in.val = 256 + A_bs) (hw1_eq : w1.val = A_bs)
    (hw2_eq : w2.val = B_bs + C_bs) (hw3_eq : w3.val = B_bs)
    (hcmr_len : cmrCells.length = 256)
    (hcmr_match : CellsMatch (Array.to_slice (roots.val[nd.right.val]'ht_rlt).cmr) 0 cmrCells)
    (hstep_disc : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      bit_machine.exec_disconnect tys ty_len nodes roots node_len nd cells rf wf cs { regs with stack_len := iP })
    (he1 : Simplicity.BitMachine.exec (.newFrame (256 + A_bs)) s = .running s₁)
    (he2 : Simplicity.BitMachine.exec (.writeCells cmrCells) s₁ = .running s₂)
    (he3 : Simplicity.BitMachine.exec (.copy A_bs) s₂ = .running s₃)
    (he4 : Simplicity.BitMachine.exec .moveFrame s₃ = .running s₄)
    (he5 : Simplicity.BitMachine.exec (.newFrame (B_bs + C_bs)) s₄ = .running s₅)
    (hcc : Simplicity.BitMachine.runStateCells s + (256 + A_bs + (B_bs + C_bs)) ≤ min (8 * cells.length) U32.max)
    (hcf : Simplicity.BitMachine.runStateFrames s + 2 ≤ min (min rf.length wf.length) U32.max)
    (hcs : P + 6 ≤ min cs.length U32.max) (hrem : 1 ≤ rem.val) :
    ∃ (c2 : Slice Std.U8) (rf1 wf4 : Slice bit_machine.Frame) (cs6 : Slice bit_machine.CallStep)
      (e1 e2 lr1 lw2 l6 rem1 : Std.U32)
      (hrf1l : rf1.length = rf.length)
      (hwf4l : wf4.length = wf.length) (hcs6l : cs6.length = cs.length),
      c2.length = cells.length ∧
      e1.val = regs.cell_top.val + (256 + A_bs) ∧
      e2.val = e1.val + (B_bs + C_bs) ∧
      lr1.val = regs.read_len.val + 1 ∧
      lw2.val = regs.write_len.val + 1 ∧
      l6.val = P + 6 ∧
      rem1.val = rem.val - 1 ∧
      (let rg3 := { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 }
       bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits cells rf wf cs regs rem =
         bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits c2 rf1 wf4 cs6 rg3 rem1 ∧
       RefinesState c2 rf1 wf4 rg3 s₅) ∧
      (∀ (h : regs.read_len.val < rf1.val.length), rf1.val[regs.read_len.val]'h = { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 }) ∧
      (∀ k (hk : k < regs.read_len.val), rf1.val[k]'(by rw [slice_val_length, hrf1l]; have := hst.read_len_le; omega) = rf.val[k]'(by have := hst.read_len_le; somega)) ∧
      (∀ (h : regs.write_len.val < wf4.val.length), wf4.val[regs.write_len.val]'h = { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 }) ∧
      (∀ k (hk : k < regs.write_len.val), wf4.val[k]'(by rw [slice_val_length, hwf4l]; have := hst.write_len_le; omega) = wf.val[k]'(by have := hst.write_len_le; somega)) ∧
      (∀ k (hk : k < P), cs6.val[k]'(by somega) = cs.val[k]'(by somega)) ∧
      cs6.val[P]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 1]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 2]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.right } ∧
      cs6.val[P + 3]'(by somega) = { tag := bit_machine.STEP_COPY_FWD, arg := w3 } ∧
      cs6.val[P + 4]'(by somega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 5]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.left } ∧
      (∀ q, q < regs.cell_top.val → bitAt c2 q = bitAt cells q) := by
  have hstP := hst.with_stack_len iP
  obtain ⟨o4, ho4, ho4s⟩ := u32_checked_add_spec w1 256#u32
  rw [if_pos (by have := u32_val_le_max w_in; change w1.val + 256 ≤ U32.max; omega)] at ho4s
  obtain ⟨w4, rfl, hw4v⟩ := ho4s
  have hw4_eq : w4 = w_in := (u32_eq_iff _ _).mpr (by change w4.val = w1.val + 256 at hw4v; omega)
  obtain ⟨idxW1, e1, lw1, hidxW1, he1v, hlw1, hnf1, hst1⟩ :=
    new_frame_refines_exec hstP w_in (by rw [hwin_eq]; omega) (by omega)
  dsimp only at hidxW1 he1v hlw1
  have hlw1_le : lw1.val ≤ wf.length := by have := hst1.write_len_le; dsimp only at this; rw [Slice.set_length] at this; exact this
  obtain ⟨wf1, hwf1⟩ : ∃ x, wf.set idxW1 { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } = x := ⟨_, rfl⟩
  rw [hwf1] at hnf1 hst1
  have hwf1l : wf1.length = wf.length := by rw [← hwf1]; exact Slice.set_length _ _ _
  have hwf1_top : wf1.val[lw1.val - 1]'(by rw [slice_val_length, hwf1l]; omega) =
      { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } := by
    rw [slice_set_eq_get hwf1 _ (by somega), if_pos (by omega)]
  have hwf1_old : ∀ k (hk : k < regs.write_len.val),
      wf1.val[k]'(by rw [slice_val_length, hwf1l]; have := hst.write_len_le; omega) =
        wf.val[k]'(by have := hst.write_len_le; somega) := fun k hk => by
    rw [slice_set_eq_get hwf1 _ (by have := hst.write_len_le; somega), if_neg (by omega)]
  have hst1' : RefinesState cells rf wf1 { regs with cell_top := e1, write_len := lw1, stack_len := iP } s₁ := by
    rw [show s₁ = _ by simp [Simplicity.BitMachine.exec] at he1; exact he1.symm, ← hwin_eq]; exact hst1
  set nr := roots.val[nd.right.val]'ht_rlt
  obtain ⟨c1, idxW2, cw1, hidxW2, hcw1v, hcl1, hwb, hst2, hpr1⟩ :=
    write_buf_refines_exec hst1' (Array.to_slice nr.cmr) 0#u32 256#u32 cmrCells
      hcmr_len (by simp [Array.to_slice, Slice.length]) (by rw [u32_max_eq]; decide) hcmr_match he2
  dsimp only at hidxW2 hcw1v hwb hst2 hpr1
  obtain ⟨wf2, hwf2⟩ : ∃ x, wf1.set idxW2 { wf1.val[lw1.val - 1]'(by rw [slice_val_length, hwf1l]; omega) with cursor := cw1, _pad := 0#u32 } = x := ⟨_, rfl⟩
  rw [hwf2] at hwb hst2
  have hwf2l : wf2.length = wf.length := by rw [← hwf2, Slice.set_length, hwf1l]
  have hwf2_top : wf2.val[lw1.val - 1]'(by rw [slice_val_length, hwf2l]; omega) =
      { start := regs.cell_top, cursor := cw1, «end» := e1, _pad := 0#u32 } := by
    rw [slice_set_eq_get hwf2 _ (by rw [slice_val_length, hwf1l]; omega), if_pos (by omega), hwf1_top]
  have hwf2_old : ∀ k (hk : k < regs.write_len.val),
      wf2.val[k]'(by rw [slice_val_length, hwf2l]; have := hst.write_len_le; omega) =
        wf.val[k]'(by have := hst.write_len_le; somega) := fun k hk => by
    rw [slice_set_eq_get hwf2 _ (by rw [slice_val_length, hwf1l]; have := hst.write_len_le; omega), if_neg (by omega), hwf1_old k hk]
  obtain ⟨c2, idxW3, cw2, hidxW3, _, hcl2, hcp, hst3, hpr2⟩ :=
    copy_refines_exec hst2 w1 (by rw [hw1_eq]; exact he3)
  dsimp only at hidxW3 hcp hst3 hpr2
  obtain ⟨wf3, hwf3⟩ : ∃ x, wf2.set idxW3 { wf2.val[lw1.val - 1]'(by rw [slice_val_length, hwf2l]; omega) with cursor := cw2, _pad := 0#u32 } = x := ⟨_, rfl⟩
  rw [hwf3] at hcp hst3
  have hwf3l : wf3.length = wf.length := by rw [← hwf3, Slice.set_length, hwf2l]
  have hwf3_top : wf3.val[lw1.val - 1]'(by rw [slice_val_length, hwf3l]; omega) =
      { start := regs.cell_top, cursor := cw2, «end» := e1, _pad := 0#u32 } := by
    rw [slice_set_eq_get hwf3 _ (by rw [slice_val_length, hwf2l]; omega), if_pos (by omega), hwf2_top]
  have hwf3_old : ∀ k (hk : k < regs.write_len.val),
      wf3.val[k]'(by rw [slice_val_length, hwf3l]; have := hst.write_len_le; omega) =
        wf.val[k]'(by have := hst.write_len_le; somega) := fun k hk => by
    rw [slice_set_eq_get hwf3 _ (by rw [slice_val_length, hwf2l]; have := hst.write_len_le; omega), if_neg (by omega), hwf2_old k hk]
  have hfr := hst.frames_eq; have hwp : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  obtain ⟨idxR1, lr1, iw1, hidxR1, hlr1, hiw1, hmv1, hst4⟩ :=
    move_frame_refines_exec hst3 (by dsimp only; omega) (by dsimp only; omega) he4
  dsimp only at hidxR1 hlr1 hiw1 hmv1 hst4
  obtain ⟨rf1, hrf1⟩ : ∃ x, rf.set idxR1 { wf3.val[lw1.val - 1]'(by rw [slice_val_length, hwf3l]; omega) with cursor := (wf3.val[lw1.val - 1]'(by rw [slice_val_length, hwf3l]; omega)).start, _pad := 0#u32 } = x := ⟨_, rfl⟩
  rw [hrf1] at hmv1 hst4
  have hrf1l : rf1.length = rf.length := by rw [← hrf1]; exact Slice.set_length _ _ _
  have hrl_lt : regs.read_len.val < rf.length := by have := hst4.read_len_le; dsimp only at this; rw [hrf1l] at this; omega
  have hrf1_new : ∀ h, rf1.val[regs.read_len.val]'h = { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } := fun h => by
    rw [slice_set_eq_get hrf1 h hrl_lt, if_pos (by omega), hwf3_top]
  have hrf1_old : ∀ k (hk : k < regs.read_len.val),
      rf1.val[k]'(by rw [slice_val_length, hrf1l]; have := hst.read_len_le; omega) =
        rf.val[k]'(by have := hst.read_len_le; somega) := fun k hk => by
    rw [slice_set_eq_get hrf1 _ (by have := hst.read_len_le; somega), if_neg (by omega)]
  have hs4c : Simplicity.BitMachine.runStateCells s₄ = Simplicity.BitMachine.runStateCells s + (256 + A_bs) := by
    have c1 := Simplicity.BitMachine.exec_newFrame_cells he1
    have c2 := Simplicity.BitMachine.runStateCells_of_shape_eq (Simplicity.BitMachine.exec_writeCells_shape he2)
    have c3 := Simplicity.BitMachine.runStateCells_of_shape_eq (Simplicity.BitMachine.exec_copy_shape he3)
    have c4 := Simplicity.BitMachine.exec_moveFrame_cells he4; omega
  have hs4f : Simplicity.BitMachine.runStateFrames s₄ = Simplicity.BitMachine.runStateFrames s + 1 := by
    have f1 := Simplicity.BitMachine.exec_newFrame_frames he1
    have f2 := Simplicity.BitMachine.runStateFrames_of_shape_eq (Simplicity.BitMachine.exec_writeCells_shape he2)
    have f3 := Simplicity.BitMachine.runStateFrames_of_shape_eq (Simplicity.BitMachine.exec_copy_shape he3)
    have f4 := Simplicity.BitMachine.exec_moveFrame_frames he4; omega
  obtain ⟨idxW4, e2, lw2, hidxW4, he2v, hlw2, hnf2, hst5⟩ :=
    new_frame_refines_exec hst4 w2 (by rw [hs4c, hw2_eq, hcl2, hcl1]; omega)
      (by rw [hs4f, hrf1l, hwf3l]; omega)
  dsimp only at hidxW4 he2v hlw2 hnf2 hst5
  obtain ⟨wf4, hwf4⟩ : ∃ x, wf3.set idxW4 { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 } = x := ⟨_, rfl⟩
  rw [hwf4] at hnf2 hst5
  have hwf4l : wf4.length = wf.length := by rw [← hwf4, Slice.set_length, hwf3l]
  have hwf4_new : ∀ h, wf4.val[regs.write_len.val]'h = { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 } := fun h => by
    rw [slice_set_eq_get hwf4 h (by rw [slice_val_length, hwf3l]; omega), if_pos (by omega)]
  have hwf4_old : ∀ k (hk : k < regs.write_len.val),
      wf4.val[k]'(by rw [slice_val_length, hwf4l]; have := hst.write_len_le; omega) =
        wf.val[k]'(by have := hst.write_len_le; somega) := fun k hk => by
    rw [slice_set_eq_get hwf4 _ (by rw [slice_val_length, hwf3l]; have := hst.write_len_le; omega), if_neg (by omega), hwf3_old k hk]
  have hst5' : RefinesState c2 rf1 wf4 { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := iP } s₅ := by
    rw [show s₅ = _ by simp [Simplicity.BitMachine.exec] at he5; exact he5.symm, ← hw2_eq]; exact hst5
  let rg3 := { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := iP }
  obtain ⟨l1, cs1, hcs1l, hl1, hp1, hcs1_o, hcs1_n⟩ := push_step (cs := cs) (regs := rg3) bit_machine.STEP_DROP_FRAME 0#u32 (by dsimp only [rg3]; omega) (by dsimp only [rg3]; omega)
  obtain ⟨l2, cs2, hcs2l, hl2, hp2, hcs2_o, hcs2_n⟩ := push_step (cs := cs1) (regs := { rg3 with stack_len := l1 }) bit_machine.STEP_DROP_FRAME 0#u32 (by dsimp only [rg3] at hl1 ⊢; omega) (by dsimp only [rg3] at hl1 ⊢; omega)
  obtain ⟨l3, cs3, hcs3l, hl3, hp3, hcs3_o, hcs3_n⟩ := push_step (cs := cs2) (regs := { rg3 with stack_len := l2 }) bit_machine.STEP_GOTO nd.right (by dsimp only [rg3] at hl1 hl2 ⊢; omega) (by dsimp only [rg3] at hl1 hl2 ⊢; omega)
  obtain ⟨l4, cs4, hcs4l, hl4, hp4, hcs4_o, hcs4_n⟩ := push_step (cs := cs3) (regs := { rg3 with stack_len := l3 }) bit_machine.STEP_COPY_FWD w3 (by dsimp only [rg3] at hl1 hl2 hl3 ⊢; omega) (by dsimp only [rg3] at hl1 hl2 hl3 ⊢; omega)
  obtain ⟨l5, cs5, hcs5l, hl5, hp5, hcs5_o, hcs5_n⟩ := push_step (cs := cs4) (regs := { rg3 with stack_len := l4 }) bit_machine.STEP_MOVE_FRAME 0#u32 (by dsimp only [rg3] at hl1 hl2 hl3 hl4 ⊢; omega) (by dsimp only [rg3] at hl1 hl2 hl3 hl4 ⊢; omega)
  obtain ⟨l6, cs6, hcs6l, hl6, hp6, hcs6_o, hcs6_n⟩ := push_step (cs := cs5) (regs := { rg3 with stack_len := l5 }) bit_machine.STEP_GOTO nd.left (by dsimp only [rg3] at hl1 hl2 hl3 hl4 hl5 ⊢; omega) (by dsimp only [rg3] at hl1 hl2 hl3 hl4 hl5 ⊢; omega)
  dsimp only [rg3] at hl1 hl2 hl3 hl4 hl5 hl6 hcs1_o hcs1_n hcs2_o hcs2_n hcs3_o hcs3_n hcs4_o hcs4_n hcs5_o hcs5_n hcs6_o hcs6_n
  have hcs6l' : cs6.length = cs.length := by omega
  have hlen_c2 : Slice.len c2 = Slice.len cells := UScalar.eq_of_val_eq (by simp only [Slice.len_val]; omega)
  have hlen_rf1 : Slice.len rf1 = Slice.len rf := UScalar.eq_of_val_eq (by simp only [Slice.len_val, hrf1l])
  rw [hlen_c2, hlen_rf1] at hnf2
  have hng1 : ¬ (UScalar.cast .Usize nd.right ≥ node_len) := by show ¬ (node_len.val ≤ _); rw [U32.cast_Usize_val_eq]; omega
  have hng2 : ¬ (UScalar.cast .Usize nd.right ≥ Slice.len roots) := by show ¬ ((Slice.len roots).val ≤ _); rw [Slice.len_val, U32.cast_Usize_val_eq]; omega
  have hstep1 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), c2, rf1, wf4, cs6, { rg3 with stack_len := l6 }) := by
    rw [hstep_disc]; unfold bit_machine.exec_disconnect
    rw [hna_s, bind_tc_ok]; dsimp only
    rw [show lift (UScalar.cast .Usize nd.right) = ok (UScalar.cast .Usize nd.right) from rfl, bind_tc_ok]
    simp only [hng1, hng2, ↓reduceIte, slice_len_ok, bind_tc_ok, slice_index_eq roots (U32.cast_Usize_val_eq nd.right) ht_rlt,
      hw_in, hw1, hsp_bc]
    simp [hw2, hw3, ho4, hw4_eq, hnf1, lift, hwb, hcp, hmv1, hlen_c2, hnf2, hp1, hp2, hp3, hp4, hp5, hp6, nr, rg3]
  obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step_ok (rem := rem) hsl hPlt hrem iP hiP hstep1
  refine ⟨c2, rf1, wf4, cs6, e1, e2, lr1, lw2, l6, rem1, hrf1l, hwf4l, hcs6l', hcl2.trans hcl1,
    by omega, by omega, hlr1, by omega, by omega, hrem1v,
    ⟨hloop1, hst5'.with_stack_len l6⟩, hrf1_new, hrf1_old, hwf4_new, hwf4_old,
    fun k hk => by rw [hcs6_o k (by omega) (by omega), hcs5_o k (by omega) (by omega), hcs4_o k (by omega) (by omega), hcs3_o k (by omega) (by omega), hcs2_o k (by omega) (by omega), hcs1_o k (by omega) (by omega)],
    by rw [hcs6_o P (by omega) (by omega), hcs5_o P (by omega) (by omega), hcs4_o P (by omega) (by omega), hcs3_o P (by omega) (by omega), hcs2_o P (by omega) (by omega)]; simpa only [hiP] using hcs1_n,
    by rw [hcs6_o (P + 1) (by omega) (by omega), hcs5_o (P + 1) (by omega) (by omega), hcs4_o (P + 1) (by omega) (by omega), hcs3_o (P + 1) (by omega) (by omega)]; simpa only [hl1, hiP] using hcs2_n,
    by rw [hcs6_o (P + 2) (by omega) (by omega), hcs5_o (P + 2) (by omega) (by omega), hcs4_o (P + 2) (by omega) (by omega)]; simpa only [hl2, hl1, hiP] using hcs3_n,
    by rw [hcs6_o (P + 3) (by omega) (by omega), hcs5_o (P + 3) (by omega) (by omega)]; simpa only [hl3, hl2, hl1, hiP] using hcs4_n,
    by rw [hcs6_o (P + 4) (by omega) (by omega)]; simpa only [hl4, hl3, hl2, hl1, hiP] using hcs5_n,
    by simpa only [hl5, hl4, hl3, hl2, hl1, hiP] using hcs6_n,
    fun q hq => by
      have hcw1' : cw1.val = regs.cell_top.val + 256 := by rw [hwf1_top] at hcw1v; exact hcw1v
      rw [hpr2 q (by rw [hwf2_top]; dsimp only; omega), hpr1 q (by rw [hwf1_top]; dsimp only; omega)]⟩

set_option maxHeartbeats 800000 in
private theorem exec_disconnect_tail
    {tys : Slice types.TyEntry} {ty_len : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells c2 : Slice Std.U8}
    {rf rf1 wf wf4 : Slice bit_machine.Frame} {cs cs6 : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem rem1 e1 e2 lr1 lw2 l6 w3 : Std.U32}
    {s s₅ : Simplicity.BitMachine.RunState} {P sSteps tSteps A_bs B_bs C_bs : Nat}
    {nd : node.Node} {p1 p2 : Simplicity.BitMachine.Program}
    (hst : RefinesState cells rf wf regs s)
    (hcl2 : c2.length = cells.length) (hrf1l : rf1.length = rf.length)
    (hwf4l : wf4.length = wf.length) (hcs6l : cs6.length = cs.length)
    (he1v : e1.val = regs.cell_top.val + (256 + A_bs)) (he2v : e2.val = e1.val + (B_bs + C_bs))
    (hlr1 : lr1.val = regs.read_len.val + 1) (hlw2 : lw2.val = regs.write_len.val + 1)
    (_hl6 : l6.val = P + 6) (hrem1v : rem1.val = rem.val - 1) (hw3_eq : w3.val = B_bs)
    (hPle : P + 6 ≤ min cs.length U32.max)
    (hcf : Simplicity.BitMachine.runStateFrames s + 2 ≤ min (min rf.length wf.length) U32.max)
    (hfuel : 5 + sSteps + tSteps ≤ rem.val)
    (hloop1 : bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits cells rf wf cs regs rem =
      bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits
        c2 rf1 wf4 cs6 { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 } rem1)
    (hst5 : RefinesState c2 rf1 wf4 { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 } s₅)
    (hrf1_new : ∀ h, rf1.val[regs.read_len.val]'h = { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 })
    (hrf1_old : ∀ k (hk : k < regs.read_len.val), rf1.val[k]'(by rw [slice_val_length, hrf1l]; have := hst.read_len_le; omega) = rf.val[k]'(by have := hst.read_len_le; somega))
    (hwf4_new : ∀ h, wf4.val[regs.write_len.val]'h = { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 })
    (hwf4_old : ∀ k (hk : k < regs.write_len.val), wf4.val[k]'(by rw [slice_val_length, hwf4l]; have := hst.write_len_le; omega) = wf.val[k]'(by have := hst.write_len_le; somega))
    (hcs6_old : ∀ k (hk : k < P), cs6.val[k]'(by somega) = cs.val[k]'(by somega))
    (hcs6_0 : cs6.val[P]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hcs6_1 : cs6.val[P + 1]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hcs6_2 : cs6.val[P + 2]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.right })
    (hcs6_3 : cs6.val[P + 3]'(by somega) = { tag := bit_machine.STEP_COPY_FWD, arg := w3 })
    (hcs6_4 : cs6.val[P + 4]'(by somega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 })
    (hpr_setup : ∀ q, q < regs.cell_top.val → bitAt c2 q = bitAt cells q)
    (hnc : Simplicity.BitMachine.exec
      (.seq p1 (.seq .moveFrame (.seq (.copy B_bs) (.seq (.fwd B_bs) (.seq p2 (.seq .dropFrame .dropFrame)))))) s₅ ≠ .crashed)
    (hih_s : Simplicity.BitMachine.exec p1 s₅ ≠ .crashed →
      LoopRefinesOutcome profile tys ty_len nodes roots node_len witness_bits word_bits
        c2 rf1 wf4 cs6 { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 } rem1
        s₅ hst5 (P + 5) sSteps (by omega) (Simplicity.BitMachine.exec p1 s₅))
    (hih_t : ∀ (c_cf : Slice Std.U8) (rf_cf wf_cf : Slice bit_machine.Frame) (cs_s : Slice bit_machine.CallStep)
      (rg_cf : bit_machine.Regs) (rem_cf : Std.U32) (s₉ : Simplicity.BitMachine.RunState)
      (hst9 : RefinesState c_cf rf_cf wf_cf rg_cf s₉),
      c_cf.length = cells.length → rf_cf.length = rf.length → wf_cf.length = wf.length → (hcs_sl : cs_s.length = cs.length) →
      rg_cf.cell_top = e2 → rg_cf.read_len.val = regs.read_len.val + 2 → rg_cf.write_len.val = regs.write_len.val →
      rg_cf.stack_len.val = P + 3 →
      (∀ (hP2 : P + 2 < cs_s.length), cs_s.val[P + 2]'hP2 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      tSteps ≤ rem_cf.val → Simplicity.BitMachine.exec p2 s₉ ≠ .crashed →
      LoopRefinesOutcome profile tys ty_len nodes roots node_len witness_bits word_bits
        c_cf rf_cf wf_cf cs_s rg_cf rem_cf s₉ hst9 (P + 2) tSteps (by rw [hcs_sl]; omega) (Simplicity.BitMachine.exec p2 s₉)) :
    LoopRefinesOutcome profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (5 + sSteps + tSteps) (by omega)
      (Simplicity.BitMachine.exec
        (.seq p1 (.seq .moveFrame (.seq (.copy B_bs) (.seq (.fwd B_bs) (.seq p2 (.seq .dropFrame .dropFrame)))))) s₅) := by
  have hfr := hst.frames_eq; have hwp : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hres := hih_s (fun hc => hnc (by simp [Simplicity.BitMachine.exec, hc]))
  cases hp1_res : Simplicity.BitMachine.exec p1 s₅ with
  | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp1_res]))
  | aborted =>
    rw [hp1_res] at hres; rw [show Simplicity.BitMachine.exec (.seq _ _) s₅ = .aborted by simp [Simplicity.BitMachine.exec, hp1_res]]
    obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hres; exact ⟨c', rf', wf', cs', rg', err, hloop1.trans hl, he⟩
  | running s₆ =>
    rw [hp1_res] at hres; rw [exec_seq_running hp1_res] at hnc ⊢
    obtain ⟨c_s, rf_s, wf_s, cs_s, rg_s, rem_s, cw_s, hs⟩ := hres
    have hwf_s_len : wf_s.length = wf.length := by rw [hs.wflen, hwf4l]
    have hrf_s_len : rf_s.length = rf.length := by rw [hs.rflen, hrf1l]
    -- Step: MOVE_FRAME
    obtain ⟨s₇, hmv2, heq6, hnc⟩ := exec_prim_seq (prim_ne_aborted_moveFrame s₆) hnc; rw [heq6]
    have hP4_lt : P + 4 < cs_s.length := by have := hs.cslen; omega
    obtain ⟨iP4, _, hiP4v⟩ := u32_sub_ok (x := rg_s.stack_len) (y := 1#u32) (by have := hs.sl; change 1 ≤ rg_s.stack_len.val; omega)
    have hiP4 : iP4.val = P + 4 := by have := hs.sl; change iP4.val = rg_s.stack_len.val - 1 at hiP4v; omega
    obtain ⟨idxR2, lr2, iw2, hidxR2, hlr2, hiw2, hmv2_ok, hst7⟩ :=
      move_frame_refines_exec (hs.refines.with_stack_len iP4)
        (by rw [hrf_s_len, hs.rl]; dsimp only; omega)
        (by rw [hs.rl]; dsimp only; omega) hmv2
    dsimp only at hidxR2 hlr2 hiw2 hmv2_ok hst7
    have hlr2_eq : lr2.val = regs.read_len.val + 2 := by rw [hlr2, hs.rl]; dsimp only; omega
    have hiw2_eq : iw2.val = regs.write_len.val := by rw [hiw2, hs.wl]; dsimp only; omega
    obtain ⟨rf_m, hrf_m⟩ : ∃ x, rf_s.set idxR2 { wf_s.val[rg_s.write_len.val - 1]'(by have := hs.refines.write_len_eq; have := hs.refines.write_len_le; somega) with cursor := (wf_s.val[rg_s.write_len.val - 1]'(by have := hs.refines.write_len_eq; have := hs.refines.write_len_le; somega)).start, _pad := 0#u32 } = x := ⟨_, rfl⟩
    rw [hrf_m] at hmv2_ok hst7
    have hrf_ml : rf_m.length = rf.length := by rw [← hrf_m, Slice.set_length, hrf_s_len]
    have hrl2_lt : regs.read_len.val + 1 < rf.length := by
      have := hst7.read_len_le; dsimp only at this; rw [hrf_ml] at this; omega
    have hrf_m_new : rf_m.val[regs.read_len.val + 1]'(by rw [slice_val_length, hrf_ml]; omega) =
        { wf_s.val[rg_s.write_len.val - 1]'(by have := hs.refines.write_len_eq; have := hs.refines.write_len_le; somega) with cursor := (wf_s.val[rg_s.write_len.val - 1]'(by have := hs.refines.write_len_eq; have := hs.refines.write_len_le; somega)).start, _pad := 0#u32 } := by
      rw [slice_set_eq_get hrf_m _ (by rw [slice_val_length, hrf_s_len]; omega), if_pos (by rw [hidxR2, hs.rl]; dsimp only; omega)]
    have hrf_m_old : ∀ k (hk : k ≤ regs.read_len.val),
        rf_m.val[k]'(by rw [slice_val_length, hrf_ml]; omega) =
          rf_s.val[k]'(by rw [slice_val_length, hrf_s_len]; omega) := fun k hk => by
      rw [slice_set_eq_get hrf_m _ (by rw [slice_val_length, hrf_s_len]; omega), if_neg (by rw [hidxR2, hs.rl]; dsimp only; omega)]
    have hstep_mv : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        c_s rf_s wf_s cs_s { rg_s with stack_len := iP4 } (cs_s.val[P + 4]'hP4_lt) =
        ok (core.result.Result.Ok (), c_s, rf_m, wf_s, cs_s, { rg_s with read_len := lr2, write_len := iw2, stack_len := iP4 }) := by
      rw [hs.cs_eq (P + 4) (by omega), hcs6_4]; exact exec_step_tag_move hmv2_ok
    obtain ⟨rem_m, hrem_mv, hloop_m⟩ := exec_into_loop_step_ok (rem := rem_s) hs.sl hP4_lt (by have := hs.rem_ge; omega) iP4 hiP4 hstep_mv
    -- Step: COPY_FWD w3
    obtain ⟨s₈, hcp2, heq7, hnc⟩ := exec_prim_seq (prim_ne_aborted_copy B_bs s₇) hnc; rw [heq7]
    obtain ⟨s₉, hfwd2, heq8, hnc⟩ := exec_prim_seq (prim_ne_aborted_fwd B_bs s₈) hnc; rw [heq8]
    have hP3_lt : P + 3 < cs_s.length := by have := hs.cslen; omega
    obtain ⟨iP3, _, hiP3v⟩ := u32_sub_ok (x := iP4) (y := 1#u32) (by change 1 ≤ iP4.val; omega)
    have hiP3 : iP3.val = P + 3 := by change iP3.val = iP4.val - 1 at hiP3v; omega
    let rg_m := { rg_s with read_len := lr2, write_len := iw2, stack_len := iP4 }
    let rg_cf := { rg_m with stack_len := iP3 }
    obtain ⟨c_cf, idxW_cf, cw_cf, hidxW_cf, hcw_cf, hcl_cf, hcp2_ok, hst8, hpr_cf⟩ :=
      copy_refines_exec (hst7.with_stack_len iP3) w3 (by rw [hw3_eq]; exact hcp2)
    dsimp only at hidxW_cf hcw_cf hcp2_ok hst8 hpr_cf
    obtain ⟨wf_cf, hwf_cf⟩ : ∃ x, wf_s.set idxW_cf { wf_s.val[iw2.val - 1]'(by rw [slice_val_length, hwf_s_len]; have := hst.write_len_le; omega) with cursor := cw_cf, _pad := 0#u32 } = x := ⟨_, rfl⟩
    rw [hwf_cf] at hcp2_ok hst8
    have hwf_cfl : wf_cf.length = wf.length := by rw [← hwf_cf, Slice.set_length, hwf_s_len]
    have hwf_cf_new : wf_cf.val[regs.write_len.val - 1]'(by rw [slice_val_length, hwf_cfl]; have := hst.write_len_le; omega) =
        { wf_s.val[iw2.val - 1]'(by rw [slice_val_length, hwf_s_len]; have := hst.write_len_le; omega) with cursor := cw_cf, _pad := 0#u32 } := by
      rw [slice_set_eq_get hwf_cf _ (by rw [slice_val_length, hwf_s_len]; have := hst.write_len_le; omega), if_pos (by omega)]
    have hwf_cf_old : ∀ k (hk : k < regs.write_len.val - 1),
        wf_cf.val[k]'(by rw [slice_val_length, hwf_cfl]; have := hst.write_len_le; omega) =
          wf_s.val[k]'(by rw [slice_val_length, hwf_s_len]; have := hst.write_len_le; omega) := fun k hk => by
      rw [slice_set_eq_get hwf_cf _ (by rw [slice_val_length, hwf_s_len]; have := hst.write_len_le; omega), if_neg (by omega)]
    obtain ⟨idxR_cf, cr_cf, hidxR_cf, _, hfwd2_ok, hst9⟩ :=
      fwd_refines_exec hst8 w3 (by rw [hw3_eq]; exact hfwd2)
    dsimp only at hidxR_cf hfwd2_ok hst9
    obtain ⟨rf_cf, hrf_cf⟩ : ∃ x, rf_m.set idxR_cf { rf_m.val[lr2.val - 1]'(by rw [slice_val_length, hrf_ml]; omega) with cursor := cr_cf, _pad := 0#u32 } = x := ⟨_, rfl⟩
    rw [hrf_cf] at hfwd2_ok hst9
    have hrf_cfl : rf_cf.length = rf.length := by rw [← hrf_cf, Slice.set_length, hrf_ml]
    have hrf_cf_new : rf_cf.val[regs.read_len.val + 1]'(by rw [slice_val_length, hrf_cfl]; omega) =
        { rf_m.val[lr2.val - 1]'(by rw [slice_val_length, hrf_ml]; omega) with cursor := cr_cf, _pad := 0#u32 } := by
      rw [slice_set_eq_get hrf_cf _ (by rw [slice_val_length, hrf_ml]; omega), if_pos (by omega)]
    have hrf_cf_old : ∀ k (hk : k ≤ regs.read_len.val),
        rf_cf.val[k]'(by rw [slice_val_length, hrf_cfl]; omega) =
          rf_m.val[k]'(by rw [slice_val_length, hrf_ml]; omega) := fun k hk => by
      rw [slice_set_eq_get hrf_cf _ (by rw [slice_val_length, hrf_ml]; omega), if_neg (by omega)]
    have hstep_cf : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        c_s rf_m wf_s cs_s rg_cf (cs_s.val[P + 3]'hP3_lt) =
        ok (core.result.Result.Ok (), c_cf, rf_cf, wf_cf, cs_s, rg_cf) := by
      rw [hs.cs_eq (P + 3) (by omega), hcs6_3]; exact exec_step_tag_copy_fwd hcp2_ok hfwd2_ok
    obtain ⟨rem_cf, hrem_cfv, hloop_cf⟩ := exec_into_loop_step_ok (regs := rg_m) (rem := rem_m) hiP4 hP3_lt (by have := hs.rem_ge; omega) iP3 hiP3 hstep_cf
    -- Run child t (p2)
    have hres2 := hih_t c_cf rf_cf wf_cf cs_s rg_cf rem_cf s₉ hst9
      (by rw [hcl_cf, hs.clen, hcl2]) hrf_cfl hwf_cfl (by rw [hs.cslen, hcs6l])
      (by dsimp only [rg_cf, rg_m]; exact hs.ct) hlr2_eq hiw2_eq hiP3
      (fun _ => by rw [hs.cs_eq (P + 2) (by omega)]; exact hcs6_2)
      (by have := hs.rem_ge; omega) (fun hc => hnc (by simp [Simplicity.BitMachine.exec, hc]))
    cases hp2_res : Simplicity.BitMachine.exec p2 s₉ with
    | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp2_res]))
    | aborted =>
      rw [hp2_res] at hres2; rw [show Simplicity.BitMachine.exec (.seq _ _) s₉ = .aborted by simp [Simplicity.BitMachine.exec, hp2_res]]
      obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hres2
      exact ⟨c', rf', wf', cs', rg', err, hloop1.trans (hs.loop_eq.trans (hloop_m.trans (hloop_cf.trans hl))), he⟩
    | running s₁₀ =>
      rw [hp2_res] at hres2; rw [exec_seq_running hp2_res] at hnc ⊢
      obtain ⟨c_t, rf_t, wf_t, cs_t, rg_t, rem_t, cw_t, ht⟩ := hres2
      -- Two DROP_FRAME steps
      obtain ⟨s₁₁, hd1, heq9, hnc⟩ := exec_prim_seq (prim_ne_aborted_dropFrame s₁₀) hnc; rw [heq9]
      obtain ⟨s₁₂, hd2⟩ := exec_prim_end (prim_ne_aborted_dropFrame s₁₁) hnc; rw [hd2]
      have hwf_t_len : wf_t.length = wf.length := by rw [ht.wflen, hwf_cfl]
      have hrf_t_len : rf_t.length = rf.length := by rw [ht.rflen, hrf_cfl]
      have hwf_s_orig : ∀ j (hj : j < regs.write_len.val),
          wf_s.val[j]'(by rw [slice_val_length, hwf_s_len]; have := hst.write_len_le; omega) =
            wf.val[j]'(by have := hst.write_len_le; somega) := fun j hj => by
        rw [hs.wf_old j (by dsimp only; omega), hwf4_old j hj]
      have hwf_s_top : wf_s.val[rg_s.write_len.val - 1]'(by rw [slice_val_length, hwf_s_len, hs.wl]; dsimp only; omega) =
          { start := e1, cursor := cw_s, «end» := e2, _pad := 0#u32 } := by
        have h := hs.wf_top; have hiw : lw2.val - 1 = regs.write_len.val := by omega
        dsimp only at h; simp only [hiw, hwf4_new] at h; simpa only [hs.wl, hiw] using h
      have hrf_t_orig : ∀ j (hj : j < regs.read_len.val),
          rf_t.val[j]'(by rw [slice_val_length, hrf_t_len]; have := hst.read_len_le; omega) =
            rf.val[j]'(by have := hst.read_len_le; somega) := fun j hj => by
        rw [ht.rf_eq j (by dsimp only [rg_cf, rg_m]; omega), hrf_cf_old j (by omega), hrf_m_old j (by omega),
          hs.rf_eq j (by dsimp only; omega), hrf1_old j hj]
      have hrf_t_R : rf_t.val[regs.read_len.val]'(by rw [slice_val_length, hrf_t_len]; omega) =
          { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } := by
        rw [ht.rf_eq regs.read_len.val (by dsimp only [rg_cf, rg_m]; omega), hrf_cf_old _ (Nat.le_refl _),
          hrf_m_old _ (Nat.le_refl _), hs.rf_eq regs.read_len.val (by dsimp only; omega), hrf1_new]
      have hrf_t_R1 : rf_t.val[regs.read_len.val + 1]'(by rw [slice_val_length, hrf_t_len]; omega) =
          { start := e1, cursor := cr_cf, «end» := e2, _pad := 0#u32 } := by
        rw [ht.rf_eq (regs.read_len.val + 1) (by dsimp only [rg_cf, rg_m]; omega), hrf_cf_new]
        have hlr2' : lr2.val - 1 = regs.read_len.val + 1 := by omega
        simp only [hlr2', hrf_m_new, hwf_s_top]
      have hwf_s_orig_top : wf_s.val[iw2.val - 1]'(by rw [slice_val_length, hwf_s_len]; have := hst.write_len_le; omega) =
          wf.val[regs.write_len.val - 1]'(by have := hst.write_len_le; somega) := by
        have hiw2' : iw2.val - 1 = regs.write_len.val - 1 := by omega
        simpa only [hiw2'] using hwf_s_orig (regs.write_len.val - 1) (by omega)
      have hwf_cf_top : wf_cf.val[rg_cf.write_len.val - 1]'(by rw [slice_val_length, hwf_cfl]; dsimp only [rg_cf, rg_m]; have := hst.write_len_le; omega) =
          { wf.val[regs.write_len.val - 1]'(by have := hst.write_len_le; somega) with cursor := cw_cf, _pad := 0#u32 } := by
        dsimp only [rg_cf, rg_m]; simp only [hiw2_eq, hwf_cf_new]; rw [hwf_s_orig (regs.write_len.val - 1) (by omega)]
      have hwf_t_top : wf_t.val[regs.write_len.val - 1]'(by rw [slice_val_length, hwf_t_len]; have := hst.write_len_le; omega) =
          { wf.val[regs.write_len.val - 1]'(by have := hst.write_len_le; somega) with cursor := cw_t, _pad := 0#u32 } := by
        have h := ht.wf_top; rw [hwf_cf_top, frame_with_cursor_comp] at h
        dsimp only [rg_cf, rg_m] at h; simpa only [hiw2_eq] using h
      have hwf_t_old : ∀ j (hj : j < regs.write_len.val - 1),
          wf_t.val[j]'(by rw [slice_val_length, hwf_t_len]; have := hst.write_len_le; omega) =
            wf.val[j]'(by have := hst.write_len_le; somega) := fun j hj => by
        rw [ht.wf_old j (by dsimp only [rg_cf, rg_m]; omega), hwf_cf_old j hj, hwf_s_orig j (by omega)]
      have hwf_t_end : ∀ j (hj : j < regs.write_len.val),
          (wf_t.val[j]'(by rw [slice_val_length, hwf_t_len]; have := hst.write_len_le; omega)).«end».val ≤ regs.cell_top.val := fun j hj => by
        by_cases hl : j = regs.write_len.val - 1
        · subst hl; rw [hwf_t_top]; exact hst.write_end_le _ (by omega)
        · rw [hwf_t_old j (by omega)]; exact hst.write_end_le j hj
      have hP1_ltt : P + 1 < cs_t.length := by have := ht.cslen; have := hs.cslen; omega
      obtain ⟨iP1, _, hiP1v⟩ := u32_sub_ok (x := rg_t.stack_len) (y := 1#u32) (by have := ht.sl; change 1 ≤ rg_t.stack_len.val; omega)
      have hiP1 : iP1.val = P + 1 := by have := ht.sl; change iP1.val = rg_t.stack_len.val - 1 at hiP1v; omega
      have htop_d1 : rf_t.val[rg_t.read_len.val - 1]'(by have := ht.refines.read_len_le; somega) =
          { start := e1, cursor := cr_cf, «end» := e2, _pad := 0#u32 } := by
        simpa only [show rg_t.read_len.val - 1 = regs.read_len.val + 1 by rw [ht.rl]; dsimp only [rg_cf, rg_m]; omega] using hrf_t_R1
      obtain ⟨ir1, hir1, hd1_ok, hst11⟩ := drop_frame_refines_exec (ht.refines.with_stack_len iP1) hd1
        (by rw [htop_d1]; dsimp only; rw [ht.ct]; dsimp only [rg_cf, rg_m]; rw [hs.ct])
        (fun j hj => by
          dsimp only at hj ⊢; rw [htop_d1]; dsimp only
          by_cases hjR : j = regs.read_len.val
          · subst hjR; rw [hrf_t_R]
          · have hjl : j < regs.read_len.val := by rw [ht.rl] at hj; dsimp only [rg_cf, rg_m] at hj; omega
            rw [hrf_t_orig j hjl]; have := hst.read_end_le j hjl; omega)
        (fun j hj => by dsimp only at hj ⊢; rw [htop_d1]; dsimp only; have := hwf_t_end j (by rw [ht.wl] at hj; dsimp only [rg_cf, rg_m] at hj; omega); omega)
      have hstep_d1 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
          c_t rf_t wf_t cs_t { rg_t with stack_len := iP1 } (cs_t.val[P + 1]'hP1_ltt) =
          ok (core.result.Result.Ok (), c_t, rf_t, wf_t, cs_t, { rg_t with cell_top := e1, read_len := ir1, stack_len := iP1 }) := by
        rw [ht.cs_eq (P + 1) (by omega), hs.cs_eq (P + 1) (by omega), hcs6_1]
        simpa only [htop_d1] using exec_step_tag_drop hd1_ok
      obtain ⟨rem_d1, hrem_d1v, hloop_d1⟩ := exec_into_loop_step_ok (rem := rem_t) ht.sl hP1_ltt (by have := ht.rem_ge; have := hs.rem_ge; omega) iP1 hiP1 hstep_d1
      let rg_d1 := { rg_t with cell_top := e1, read_len := ir1, stack_len := iP1 }
      obtain ⟨iP0, _, hiP0v⟩ := u32_sub_ok (x := iP1) (y := 1#u32) (by change 1 ≤ iP1.val; omega)
      have hiP0 : iP0.val = P := by change iP0.val = iP1.val - 1 at hiP0v; omega
      have htop_d2 : rf_t.val[ir1.val - 1]'(by rw [slice_val_length, hrf_t_len, hir1, ht.rl]; dsimp only [rg_cf, rg_m]; omega) =
          { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } := by
        simpa only [show ir1.val - 1 = regs.read_len.val by rw [hir1, ht.rl]; dsimp only [rg_cf, rg_m]; omega] using hrf_t_R
      obtain ⟨ir2, hir2, hd2_ok, hst12⟩ := drop_frame_refines_exec (by simpa only [htop_d1] using hst11.with_stack_len iP0) hd2
        (by dsimp only; rw [htop_d2])
        (fun j hj => by
          dsimp only at hj ⊢; rw [htop_d2]
          have hjl : j < regs.read_len.val := by rw [hir1, ht.rl] at hj; dsimp only [rg_cf, rg_m] at hj; omega
          rw [hrf_t_orig j hjl]; exact hst.read_end_le j hjl)
        (fun j hj => by dsimp only at hj ⊢; rw [htop_d2]; exact hwf_t_end j (by rw [ht.wl] at hj; dsimp only [rg_cf, rg_m] at hj; omega))
      have hstep_d2 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
          c_t rf_t wf_t cs_t { rg_d1 with stack_len := iP0 } (cs_t.val[P]'(by somega)) =
          ok (core.result.Result.Ok (), c_t, rf_t, wf_t, cs_t, { rg_d1 with cell_top := regs.cell_top, read_len := ir2, stack_len := iP0 }) := by
        rw [ht.cs_eq P (by omega), hs.cs_eq P (by omega), hcs6_0]
        simpa only [htop_d2] using exec_step_tag_drop hd2_ok
      have hht_ge := ht.rem_ge; have hhs_ge := hs.rem_ge; have hht_le := ht.rem_le; have hhs_le := hs.rem_le
      obtain ⟨rem_d2, hrem_d2v, hloop_d2⟩ := exec_into_loop_step_ok (regs := rg_d1) (rem := rem_d1)
        (show rg_d1.stack_len.val = P + 1 from hiP1) (show P < cs_t.length by clear * - hP1_ltt; omega)
        (by clear * - hrem_d1v hrem_cfv hrem_mv hrem1v hfuel hht_ge hhs_ge; omega) iP0 hiP0 hstep_d2
      have hcw_cf_eq : cw_cf.val = (wf.val[regs.write_len.val - 1]'(by have := hst.write_len_le; somega)).cursor.val + w3.val := by
        have h := hcw_cf; rw [hwf_s_orig_top] at h; exact h
      have hcw_t_ge : cw_cf.val ≤ cw_t.val := by have h := ht.cw_ge; rw [hwf_cf_top] at h; exact h
      refine ⟨c_t, rf_t, wf_t, cs_t, { rg_d1 with cell_top := regs.cell_top, read_len := ir2, stack_len := iP0 }, rem_d2, cw_t,
        { loop_eq := hloop1.trans (hs.loop_eq.trans (hloop_m.trans (hloop_cf.trans (ht.loop_eq.trans (hloop_d1.trans hloop_d2)))))
          refines := by simpa only [htop_d2] using hst12
          clen := by rw [ht.clen, hcl_cf, hs.clen, hcl2]
          rflen := hrf_t_len, wflen := hwf_t_len, cslen := by rw [ht.cslen, hs.cslen, hcs6l]
          ct := rfl, rl := by rw [u32_eq_iff]; dsimp only; rw [hir2, hir1, ht.rl]; dsimp only [rg_cf, rg_m]; clear * - hlr2_eq; omega
          wl := by rw [u32_eq_iff]; dsimp only [rg_d1]; rw [ht.wl]; dsimp only [rg_cf, rg_m]; exact hiw2_eq
          sl := hiP0
          rem_ge := by clear * - hrem_d2v hrem_d1v hrem_cfv hrem_mv hrem1v hfuel hht_ge hhs_ge; omega
          rem_le := by clear * - hrem_d2v hrem_d1v hrem_cfv hrem_mv hrem1v hht_le hhs_le; omega
          rf_eq := hrf_t_orig, wf_old := hwf_t_old, wf_top := hwf_t_top, cw_ge := by clear * - hcw_cf_eq hcw_t_ge; omega
          cs_eq := fun k hk => by rw [ht.cs_eq k (by clear * - hk; omega), hs.cs_eq k (by clear * - hk; omega), hcs6_old k hk]
          pres := fun q hq1 hq2 => by
            rw [ht.pres q (by dsimp only [rg_cf, rg_m]; rw [hs.ct]; dsimp only; clear * - hq1 he1v he2v; omega) (by rw [hwf_cf_top]; dsimp only; clear * - hq2 hcw_cf_eq; omega),
              hpr_cf q (by rw [hwf_s_orig_top]; clear * - hq2 hcw_cf_eq hcw_t_ge; omega),
              hs.pres q (by dsimp only; clear * - hq1 he1v he2v; omega) (by
                have hiw : lw2.val - 1 = regs.write_len.val := by clear * - hlw2; omega
                dsimp only; simp only [hiw, hwf4_new]; clear * - hq1 he1v; omega),
              hpr_setup q hq1] }⟩

set_option maxHeartbeats 1800000 in
/-- Main compositional simulation of `bit_machine.run_loop` against `Simplicity.BitMachine.translate`
across all 16 combinators by strong induction on the topological node index. -/
private theorem exec_into_loop_goto_refines_translate
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    (hjets : JetCompatible profile js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote witness_bits word_bits) :
    ∀ (idxNat : Nat) (hi : idxNat < node_len.val) (idx : Std.U32), idx.val = idxNat →
      ∀ (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame)
        (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) (rem : Std.U32)
        (s : Simplicity.BitMachine.RunState) (P : Nat)
        (hst : RefinesState cells rf wf regs s),
      regs.stack_len.val = P + 1 →
      ∀ (hP_lt : P < cs.length),
      cs.val[P]'hP_lt = { tag := bit_machine.STEP_GOTO, arg := idx } →
      Simplicity.BitMachine.runStateCells s + Simplicity.StaticAnalysis.extraCells (denote ⟨idxNat, hi⟩) ≤
        min (8 * cells.length) U32.max →
      Simplicity.BitMachine.runStateFrames s + Simplicity.StaticAnalysis.extraFrames (denote ⟨idxNat, hi⟩) ≤
        min (min rf.length wf.length) U32.max →
      P + maxStack (denote ⟨idxNat, hi⟩) ≤ min cs.length U32.max →
      execSteps (denote ⟨idxNat, hi⟩) ≤ rem.val →
      Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨idxNat, hi⟩)) s ≠ .crashed →
      LoopRefinesOutcome profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs rem s hst P (execSteps (denote ⟨idxNat, hi⟩)) (by omega)
        (Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨idxNat, hi⟩)) s) := by
  intro idxNat; induction idxNat using Nat.strongRecOn with | ind idxNat ih =>
  intro hi idx hidx_eq cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  rcases hwf.entry_wf ⟨idxNat, hi⟩ with ⟨hsrc_ty, htgt_ty, _, _, hop_wf, _, _, _, _⟩
  set nd := nodes.val[idxNat]'(Nat.lt_of_lt_of_le hi hwf.len_le_nodes)
  have hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd) := by
    rw [node_at_ok (by omega) hwf.len_le_nodes]; congr 2; simp only [nd, hidx_eq]
  have hsrc_lt : nd.src_ty.val < ty_len.val := by rw [hsrc_ty]; exact (srcIdx ⟨idxNat, hi⟩).isLt
  have htgt_lt : nd.tgt_ty.val < ty_len.val := by rw [htgt_ty]; exact (tgtIdx ⟨idxNat, hi⟩).isLt
  have hsrc_den : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = tyDenote (srcIdx ⟨idxNat, hi⟩) := by congr 1; exact Fin.ext hsrc_ty
  have htgt_den : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = tyDenote (tgtIdx ⟨idxNat, hi⟩) := by congr 1; exact Fin.ext htgt_ty
  obtain ⟨iP, _, hiPv⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  have hiP : iP.val = P := by change iP.val = regs.stack_len.val - 1 at hiPv; omega
  have hstP := hst.with_stack_len iP
  have hstep_node : ∀ (c rf' wf' cs' rg'),
      bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
          c rf' wf' cs' rg' (cs.val[P]'hPlt) =
        bit_machine.exec_node profile tys ty_len nodes roots node_len witness_bits word_bits
          c rf' wf' cs' rg' idx := fun _ _ _ _ _ => by rw [htop_step]; unfold bit_machine.exec_step; simp
  generalize htm_eq : denote ⟨idxNat, hi⟩ = tm at hop_wf hcc hcf hcs hfuel hnc ⊢
  cases hop_wf with
  -- 1. IDEN
  | iden _ hop _ _ _ =>
    simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
      execSteps_castTerm, Simplicity.BitMachine.translate, execSteps] at hcc hcf hcs hfuel hnc ⊢
    obtain ⟨s', hcp_abs⟩ := exec_prim_end (prim_ne_aborted_copy _ s) hnc; rw [hcp_abs]
    obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty hsrc_lt
    have hweq : w.val = (tyDenote (srcIdx ⟨idxNat, hi⟩)).bitSize := by rw [hwv, hsrc_den]
    obtain ⟨c1, idxW, c, hidxW, hcv, hl1, hcp, hst1, hpr⟩ := copy_refines_exec hstP w (by rw [hweq]; exact hcp_abs)
    exact runPost_of_write_step hst hst1 hidxW hcv hl1 hpr hsl hPlt hfuel hiP
      (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch; simp [hw, hcp])
  -- 2. UNIT
  | unit _ hop _ _ _ =>
    simp only [translate_castTerm, execSteps_castTerm, Simplicity.BitMachine.translate,
      Simplicity.BitMachine.exec, execSteps] at hfuel ⊢
    have hst_ok : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
        ok (core.result.Result.Ok (), cells, rf, wf, cs, { regs with stack_len := iP }) := by
      rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; simp
    obtain ⟨rem1, _, hloop⟩ := exec_into_loop_step_ok hsl hPlt hfuel iP hiP hst_ok
    exact ⟨cells, rf, wf, cs, _, rem1, _,
      { loop_eq := hloop, refines := hstP, clen := rfl, rflen := rfl, wflen := rfl, cslen := rfl,
        ct := rfl, rl := rfl, wl := rfl, sl := hiP, rem_ge := by omega, rem_le := by omega,
        rf_eq := fun _ _ => rfl, wf_old := fun _ _ => rfl,
        wf_top := (frame_with_cursor_self _ hst.active_write.pad_zero).symm,
        cw_ge := Nat.le_refl _, cs_eq := fun _ _ => rfl, pres := fun _ _ _ => rfl }⟩
  -- 3 & 4. INJL / INJR
  | injl hlt C _ htgt_c hop _ _ | injr hlt B _ htgt_c hop _ _ =>
    all_goals
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcc hcf hcs hfuel hnc ⊢
      have hmpos := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)
      rw [exec_seq_assoc] at hnc ⊢
      obtain ⟨s₁, hwr, heq1, hnc⟩ := exec_prim_seq (prim_ne_aborted_write _ s) hnc; rw [heq1]
      obtain ⟨s₂, hsk, heq2, hnc⟩ := exec_prim_seq (prim_ne_aborted_skip _ s₁) hnc; rw [heq2]
      obtain ⟨pl, pr, hsp, hpl, hpr⟩ := sum_pads_wf hwf.wf_ty htgt_lt (by rw [htgt_den, ← htgt_c])
      obtain ⟨c1, idx1, cur1, hidx1, hcur1, hl1, hwb, hst1, hpr1⟩ := write_bit_refines_exec hstP _ hwr
      first
      | (have hsk' : Simplicity.BitMachine.exec (.skip pl.val) s₁ = .running s₂ := by rw [hpl]; exact hsk
         obtain ⟨idx2, cur2, hidx2, hcur2, hsk_ok, hst2⟩ := skip_refines_exec hst1 pl hsk')
      | (have hsk' : Simplicity.BitMachine.exec (.skip pr.val) s₁ = .running s₂ := by rw [hpr]; exact hsk
         obtain ⟨idx2, cur2, hidx2, hcur2, hsk_ok, hst2⟩ := skip_refines_exec hst1 pr hsk')
      obtain ⟨l1, i0, hl1s, hi0, hp1⟩ := push_ok (cs := cs) (regs := { regs with stack_len := iP })
        bit_machine.STEP_GOTO nd.left (by dsimp only; omega) (by dsimp only; omega)
      have h10 : (1#u8 : Std.U8) ≠ 0#u8 := by decide
      simp only [Bool.false_eq_true, ↓reduceIte] at hwb
      obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step_ok (cells := cells) (rf := rf) (wf := wf) (rem := rem) hsl hPlt (by omega) iP hiP
        (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]
            bm_dispatch; unfold bit_machine.exec_inj; simp [hsp, hwb, h10, hsk_ok, hp1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      have hst2' := hst2.with_stack_len l1
      have hres := ih nd.left.val hlt (Nat.lt_trans hlt hi) nd.left rfl c1 rf _ (cs.set i0 { tag := bit_machine.STEP_GOTO, arg := nd.left })
        { regs with stack_len := l1 } rem1 s₂ P hst2' (by dsimp only at hl1s ⊢; omega) (by rw [Slice.set_length]; omega)
        (by rw [slice_set_get, if_pos (by dsimp only at hi0; omega)])
        (by rw [← hst2'.cell_top_eq, hst.cell_top_eq, hl1]; exact hcc)
        (by rw [← hst2'.frames_eq, hst.frames_eq, Slice.set_length, Slice.set_length]; exact hcf)
        (by rw [Slice.set_length]; exact hcs) (by omega) hnc
      cases hchild : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)) s₂ with
      | crashed => exact False.elim (hnc hchild)
      | aborted =>
        rw [hchild] at hres; obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hres
        exact ⟨c', rf', wf', cs', rg', e, hloop1.trans hl, he⟩
      | running s₃ =>
        rw [hchild] at hres; obtain ⟨c3, rf3, wf3, cs3, rg3, rem3, cw3, h3⟩ := hres
        dsimp only at hidx1 hidx2 hcur1 hcur2 hpr1
        rw [slice_set_get, if_pos hidx1] at hcur2; dsimp only at hcur2
        have hcw3_ge := h3.cw_ge; rw [slice_set_get, if_pos hidx2] at hcw3_ge; dsimp only at hcw3_ge
        refine ⟨c3, rf3, wf3, cs3, rg3, rem3, cw3,
          { loop_eq := hloop1.trans h3.loop_eq, refines := h3.refines, clen := by rw [h3.clen, hl1],
            rflen := h3.rflen, wflen := by rw [h3.wflen, Slice.set_length, Slice.set_length],
            cslen := by rw [h3.cslen, Slice.set_length], ct := h3.ct, rl := h3.rl, wl := h3.wl, sl := h3.sl,
            rem_ge := by have := h3.rem_ge; omega, rem_le := by have := h3.rem_le; omega,
            rf_eq := h3.rf_eq,
            wf_old := fun k hk => by rw [h3.wf_old k hk, slice_set_get, if_neg (by omega), slice_set_get, if_neg (by omega)],
            wf_top := by have h := h3.wf_top; simp only [slice_set_get, hidx2, hidx1, ↓reduceIte] at h; exact h,
            cw_ge := by omega,
            cs_eq := fun k hk => by rw [h3.cs_eq k hk, slice_set_get, if_neg (by dsimp only at hi0; omega)],
            pres := fun q hq1 hq2 => by
              rw [h3.pres q hq1 (by rw [slice_set_get, if_pos hidx2]; dsimp only; omega)]
              exact hpr1 q (by omega) }⟩
  -- 5. TAKE
  | take hlt _ _ _ hop _ _ =>
    simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
      execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
      Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcc hcf hcs hfuel hnc ⊢
    have hmpos := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)
    obtain ⟨l1, i0, hl1, hi0, hp1⟩ := push_ok (cs := cs) (regs := { regs with stack_len := iP })
      bit_machine.STEP_GOTO nd.left (by dsimp only; omega) (by dsimp only; omega)
    have hstep : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
        ok (core.result.Result.Ok (), cells, rf, wf, cs.set i0 { tag := bit_machine.STEP_GOTO, arg := nd.left }, { regs with stack_len := l1 }) := by
      rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch; simp [hp1]
    obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step_ok (rem := rem) hsl hPlt (by omega) iP hiP hstep
    have hres := ih nd.left.val hlt (Nat.lt_trans hlt hi) nd.left rfl cells rf wf (cs.set i0 { tag := bit_machine.STEP_GOTO, arg := nd.left })
      { regs with stack_len := l1 } rem1 s P (hst.with_stack_len l1) (by dsimp only at hl1 ⊢; omega) (by rw [Slice.set_length]; omega)
      (by rw [slice_set_get, if_pos (by dsimp only at hi0; omega)]) hcc hcf (by rw [Slice.set_length]; exact hcs) (by omega) hnc
    cases hout : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)) s with
    | crashed => exact False.elim (hnc hout)
    | aborted =>
      rw [hout] at hres; obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hres
      exact ⟨c', rf', wf', cs', rg', e, hloop1.trans hl, he⟩
    | running s' =>
      rw [hout] at hres; obtain ⟨c', rf', wf', cs', rg', rem', cw', h2⟩ := hres
      exact ⟨c', rf', wf', cs', rg', rem', cw',
        { loop_eq := hloop1.trans h2.loop_eq, refines := h2.refines, clen := h2.clen, rflen := h2.rflen,
          wflen := h2.wflen, cslen := by rw [h2.cslen, Slice.set_length], ct := h2.ct, rl := h2.rl, wl := h2.wl,
          sl := h2.sl, rem_ge := by have := h2.rem_ge; omega, rem_le := by have := h2.rem_le; omega,
          rf_eq := h2.rf_eq, wf_old := h2.wf_old, wf_top := h2.wf_top, cw_ge := h2.cw_ge,
          cs_eq := fun k hk => by rw [h2.cs_eq k hk, slice_set_get, if_neg (by dsimp only at hi0; omega)], pres := h2.pres }⟩
  -- 6. DROP
  | drop hlt A hsrc_c _ hop _ _ =>
    simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
      execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
      Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcc hcf hcs hfuel hnc ⊢
    have hmpos := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)
    obtain ⟨aIdx, _, ha_lt, _, hsp, hA_eq, _⟩ := ty_split_prod_wf hwf.wf_ty hsrc_lt (by rw [hsrc_den, ← hsrc_c])
    obtain ⟨wA, hwA, hwAv⟩ := ty_width_wf hwf.wf_ty ha_lt
    have hwA_eq : wA.val = A.bitSize := by rw [hwAv, hA_eq]
    obtain ⟨s₁, hfwd_abs, _, _⟩ := exec_prim_seq (prim_ne_aborted_fwd A.bitSize s)
      (by rwa [Simplicity.BitMachine.bump, exec_seq_assoc] at hnc)
    obtain ⟨idxR, cr1, hidxR, hcr1, hfwd, hst1⟩ := fwd_refines_exec hstP wA (by rw [hwA_eq]; exact hfwd_abs)
    obtain ⟨l1, i0, hl1, hi0, hp1⟩ := push_ok (cs := cs) (regs := { regs with stack_len := iP })
      bit_machine.STEP_BACK wA (by dsimp only; omega) (by dsimp only; omega)
    obtain ⟨l2, i1, hl2, hi1, hp2⟩ := push_ok (cs := cs.set i0 { tag := bit_machine.STEP_BACK, arg := wA }) (regs := { regs with stack_len := l1 })
      bit_machine.STEP_GOTO nd.left (by dsimp only at hl1 ⊢; rw [Slice.set_length]; omega) (by dsimp only at hl1 ⊢; omega)
    obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step_ok (cells := cells) (rf := rf) (wf := wf) (rem := rem) hsl hPlt (by omega) iP hiP
      (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]
          bm_dispatch; unfold bit_machine.exec_drop; simp [hsp, hwA, hfwd, hp1, hp2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    rw [← hwA_eq] at hnc ⊢
    let rf1 := rf.set idxR { rf.val[regs.read_len.val - 1]'(by have := hst.read_len_eq; have := hst.read_len_le; somega) with cursor := cr1, _pad := 0#u32 }
    let cs2 := (cs.set i0 { tag := bit_machine.STEP_BACK, arg := wA }).set i1 { tag := bit_machine.STEP_GOTO, arg := nd.left }
    refine exec_bump_tail (childSteps := execSteps (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩))
      hst (hst1.with_stack_len l2) hidxR hcr1 (by omega)
      (by rw [Slice.set_length, Slice.set_length]) (by rw [Slice.set_length, Slice.set_length]; omega)
      (fun k hk => by rw [slice_set_get, if_neg (by dsimp only at hl1 hi1; omega), slice_set_get, if_neg (by dsimp only at hi0; omega)])
      (by rw [slice_set_get, if_neg (by dsimp only at hl1 hi1; omega), slice_set_get, if_pos (by dsimp only at hi0; omega)])
      hrem1v (Nat.le_refl _) hfuel hloop1 (by rw [hwA_eq]; exact hfwd_abs) hnc fun hnc_c =>
      ih nd.left.val hlt (Nat.lt_trans hlt hi) nd.left rfl cells rf1 wf cs2
        { regs with stack_len := l2 } rem1 s₁ (P + 1) (hst1.with_stack_len l2)
        (by dsimp only at hl1 hl2 ⊢; omega) (by dsimp only [cs2]; rw [Slice.set_length, Slice.set_length]; omega)
        (by dsimp only [cs2]; rw [slice_set_get, if_pos (by dsimp only at hl1 hi1; omega)])
        (by rw [← (hst1.with_stack_len l2).cell_top_eq, hst.cell_top_eq]; exact hcc)
        (by rw [← (hst1.with_stack_len l2).frames_eq, hst.frames_eq, Slice.set_length]; exact hcf)
        (by dsimp only [cs2]; rw [Slice.set_length, Slice.set_length]; omega) (by omega) hnc_c
  -- 7. COMP
  | comp hs_lt ht_lt _ _ _ hop _ =>
    simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
      execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
      Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcc hcf hcs hfuel hnc ⊢
    have hsi := Nat.lt_trans hs_lt hi; have hti := Nat.lt_trans ht_lt hi
    have hmpos_s := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
    set B := tyDenote (tgtIdx ⟨nd.left.val, hsi⟩)
    have hna_s := node_at_ok (nodes := nodes) (node_len := node_len) (idx := nd.left) hsi hwf.len_le_nodes
    have hes := hwf.entry_wf ⟨nd.left.val, hsi⟩; dsimp only at hes
    have hB_lt : (nodes.val[nd.left.val]'(by have := hwf.len_le_nodes; somega)).tgt_ty.val < ty_len.val := by
      rw [hes.2.1]; exact (tgtIdx ⟨nd.left.val, hsi⟩).isLt
    obtain ⟨wB, hwB, hwBv⟩ := ty_width_wf hwf.wf_ty hB_lt
    have hwBeq : wB.val = B.bitSize := by rw [hwBv]; exact congrArg Simplicity.Ty.bitSize (congrArg tyDenote (Fin.ext hes.2.1))
    obtain ⟨idxW, e, lw, hidxW, hev, hlw, hnf, hst1⟩ :=
      new_frame_refines_exec hstP wB (by rw [hwBeq]; dsimp only [B]; omega) (by omega)
    dsimp only at hidxW hev hlw
    have hlw_le : lw.val ≤ wf.length := by have := hst1.write_len_le; dsimp only at this; rw [Slice.set_length] at this; exact this
    obtain ⟨wf1, hwf1⟩ : ∃ x, wf.set idxW { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } = x := ⟨_, rfl⟩
    rw [hwf1] at hnf hst1
    have hwf1l : wf1.length = wf.length := by rw [← hwf1]; exact Slice.set_length _ _ _
    have hwf1_top : wf1.val[lw.val - 1]'(by rw [slice_val_length, hwf1l]; omega) =
        { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } := by
      rw [slice_set_eq_get hwf1 _ (by somega), if_pos (by omega)]
    have hwf1_old : ∀ k (hk : k < regs.write_len.val),
        wf1.val[k]'(by rw [slice_val_length, hwf1l]; have := hst.write_len_le; omega) =
          wf.val[k]'(by have := hst.write_len_le; somega) := fun k hk => by
      rw [slice_set_eq_get hwf1 _ (by have := hst.write_len_le; somega), if_neg (by omega)]
    let rg1 := { regs with cell_top := e, write_len := lw, stack_len := iP }
    obtain ⟨l1, cs1, hcs1l, hl1, hp1, hcs1_o, hcs1_n⟩ := push_step (cs := cs) (regs := rg1) bit_machine.STEP_DROP_FRAME 0#u32 (by dsimp only [rg1]; omega) (by dsimp only [rg1]; omega)
    obtain ⟨l2, cs2, hcs2l, hl2, hp2, hcs2_o, hcs2_n⟩ := push_step (cs := cs1) (regs := { rg1 with stack_len := l1 }) bit_machine.STEP_GOTO nd.right (by dsimp only [rg1] at hl1 ⊢; omega) (by dsimp only [rg1] at hl1 ⊢; omega)
    obtain ⟨l3, cs3, hcs3l, hl3, hp3, hcs3_o, hcs3_n⟩ := push_step (cs := cs2) (regs := { rg1 with stack_len := l2 }) bit_machine.STEP_MOVE_FRAME 0#u32 (by dsimp only [rg1] at hl1 hl2 ⊢; omega) (by dsimp only [rg1] at hl1 hl2 ⊢; omega)
    obtain ⟨l4, cs4, hcs4l, hl4, hp4, hcs4_o, hcs4_n⟩ := push_step (cs := cs3) (regs := { rg1 with stack_len := l3 }) bit_machine.STEP_GOTO nd.left (by dsimp only [rg1] at hl1 hl2 hl3 ⊢; omega) (by dsimp only [rg1] at hl1 hl2 hl3 ⊢; omega)
    dsimp only [rg1] at hl1 hl2 hl3 hl4 hcs1_o hcs1_n hcs2_o hcs2_n hcs3_o hcs3_n hcs4_o hcs4_n
    have hcs4l' : cs4.length = cs.length := by omega
    have hstep1 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
        ok (core.result.Result.Ok (), cells, rf, wf1, cs4, { rg1 with stack_len := l4 }) := by
      rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]
      bm_dispatch; unfold bit_machine.exec_comp; simp [hna_s, hwB, hnf, hp1, hp2, hp3, hp4, rg1]
    obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step_ok (rem := rem) hsl hPlt (by omega) iP hiP hstep1
    repeat rw [exec_seq_assoc] at hnc ⊢
    obtain ⟨s₁, hnf_abs, heq1, hnc⟩ := exec_prim_seq (prim_ne_aborted_newFrame B.bitSize s) hnc; rw [heq1]
    have hs1eq : s₁ = ⟨s.inactiveReadFrames, s.activeReadFrame, Simplicity.BitMachine.newWriteFrame B.bitSize,
        s.activeWriteFrame :: s.inactiveWriteFrames⟩ := by simp [Simplicity.BitMachine.exec] at hnf_abs; exact hnf_abs.symm
    have hst1' : RefinesState cells rf wf1 { rg1 with stack_len := l4 } s₁ := by
      rw [hs1eq, ← hwBeq]; exact hst1.with_stack_len l4
    have hcs4_at : (∀ k (hk : k < P), cs4.val[k]'(by somega) = cs.val[k]'(by somega)) ∧
        cs4.val[P]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
        cs4.val[P + 1]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.right } ∧
        cs4.val[P + 2]'(by somega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } ∧
        cs4.val[P + 3]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.left } :=
      ⟨fun k hk => by rw [hcs4_o k (by omega) (by omega), hcs3_o k (by omega) (by omega), hcs2_o k (by omega) (by omega), hcs1_o k (by omega) (by omega)],
       by rw [hcs4_o P (by omega) (by omega), hcs3_o P (by omega) (by omega), hcs2_o P (by omega) (by omega)]; simpa only [hiP] using hcs1_n,
       by rw [hcs4_o (P + 1) (by omega) (by omega), hcs3_o (P + 1) (by omega) (by omega)]; simpa only [hl1, hiP] using hcs2_n,
       by rw [hcs4_o (P + 2) (by omega) (by omega)]; simpa only [hl2, hl1, hiP] using hcs3_n,
       by simpa only [hl3, hl2, hl1, hiP] using hcs4_n⟩
    have hres := ih nd.left.val hs_lt hsi nd.left rfl cells rf wf1 cs4 { rg1 with stack_len := l4 } rem1 s₁ (P + 3) hst1'
      (by dsimp only [rg1]; omega) (by omega) hcs4_at.2.2.2.2
      (by rw [← hst1'.cell_top_eq]; dsimp only [rg1, B]; rw [hev, hwBeq, hst.cell_top_eq]; dsimp only [B]; omega)
      (by rw [← hst1'.frames_eq, hwf1l]; dsimp only [rg1]; rw [hlw]; have := hst.frames_eq; omega)
      (by rw [hcs4l']; omega) (by omega) (fun hc => hnc (by simp [Simplicity.BitMachine.exec, hc]))
    cases hp1_res : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, hsi⟩)) s₁ with
    | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp1_res]))
    | aborted =>
      rw [hp1_res] at hres; rw [show Simplicity.BitMachine.exec (.seq _ _) s₁ = .aborted by simp [Simplicity.BitMachine.exec, hp1_res]]
      obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hres; exact ⟨c', rf', wf', cs', rg', err, hloop1.trans hl, he⟩
    | running s₂ =>
      rw [hp1_res] at hres; rw [exec_seq_running hp1_res] at hnc ⊢
      obtain ⟨c2, rf2, wf2, cs2', rg2, rem2, cw_s, h2⟩ := hres
      obtain ⟨s₃, hmv_abs, heq2, hnc⟩ := exec_prim_seq (prim_ne_aborted_moveFrame s₂) hnc; rw [heq2]
      have hP2_lt : P + 2 < cs2'.length := by have := h2.cslen; omega
      obtain ⟨iP2, _, hiP2v⟩ := u32_sub_ok (x := rg2.stack_len) (y := 1#u32) (by have := h2.sl; change 1 ≤ rg2.stack_len.val; omega)
      have hiP2 : iP2.val = P + 2 := by have := h2.sl; change iP2.val = rg2.stack_len.val - 1 at hiP2v; omega
      have hfr := hst.frames_eq; have hwp : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
      obtain ⟨idxR, lr, iw, hidxR, hlr, hiw, hmv_ok, hst3⟩ :=
        move_frame_refines_exec (h2.refines.with_stack_len iP2)
          (by rw [h2.rflen, h2.rl]; dsimp only [rg1]; omega) (by rw [h2.rl]; dsimp only [rg1]; omega) hmv_abs
      dsimp only at hidxR hlr hiw hmv_ok hst3
      obtain ⟨rf3, hrf3⟩ : ∃ x, rf2.set idxR { wf2.val[rg2.write_len.val - 1]'(by have := h2.refines.write_len_eq; have := h2.refines.write_len_le; somega) with cursor := (wf2.val[rg2.write_len.val - 1]'(by have := h2.refines.write_len_eq; have := h2.refines.write_len_le; somega)).start, _pad := 0#u32 } = x := ⟨_, rfl⟩
      rw [hrf3] at hmv_ok hst3
      have hrf3l : rf3.length = rf.length := by rw [← hrf3, Slice.set_length, h2.rflen]
      have hrf3_new : rf3.val[regs.read_len.val]'(by rw [slice_val_length, hrf3l]; omega) =
          { wf2.val[rg2.write_len.val - 1]'(by have := h2.refines.write_len_eq; have := h2.refines.write_len_le; somega) with cursor := (wf2.val[rg2.write_len.val - 1]'(by have := h2.refines.write_len_eq; have := h2.refines.write_len_le; somega)).start, _pad := 0#u32 } := by
        rw [slice_set_eq_get hrf3 _ (by rw [slice_val_length, h2.rflen]; omega), if_pos (by rw [hidxR, h2.rl])]
      have hrf3_old : ∀ k (hk : k < regs.read_len.val),
          rf3.val[k]'(by rw [slice_val_length, hrf3l]; have := hst.read_len_le; omega) =
            rf.val[k]'(by have := hst.read_len_le; somega) := fun k hk => by
        rw [slice_set_eq_get hrf3 _ (by rw [slice_val_length, h2.rflen]; have := hst.read_len_le; omega), if_neg (by rw [hidxR, h2.rl]; dsimp only [rg1]; omega), h2.rf_eq k hk]
      have hstep2 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
          c2 rf2 wf2 cs2' { rg2 with stack_len := iP2 } (cs2'.val[P + 2]'hP2_lt) =
          ok (core.result.Result.Ok (), c2, rf3, wf2, cs2', { rg2 with read_len := lr, write_len := iw, stack_len := iP2 }) := by
        rw [h2.cs_eq (P + 2) (by omega), hcs4_at.2.2.2.1]; exact exec_step_tag_move hmv_ok
      obtain ⟨rem3, hrem3v, hloop3⟩ := exec_into_loop_step_ok (rem := rem2) h2.sl hP2_lt (by have := h2.rem_ge; omega) iP2 hiP2 hstep2
      let rg3 := { rg2 with read_len := lr, write_len := iw, stack_len := iP2 }
      have hwf2_len : wf2.length = wf.length := by rw [h2.wflen, hwf1l]
      have hres2 := ih nd.right.val ht_lt hti nd.right rfl c2 rf3 wf2 cs2' rg3 rem3 s₃ (P + 1) hst3
        hiP2 (by have := h2.cslen; omega) (by rw [h2.cs_eq (P + 1) (by omega)]; exact hcs4_at.2.2.1)
        (by rw [← hst3.cell_top_eq]; dsimp only [rg3]; rw [h2.ct]; dsimp only [rg1, B]; rw [hev, hwBeq, hst.cell_top_eq, h2.clen]; dsimp only [B]; omega)
        (by rw [← hst3.frames_eq, hrf3l, hwf2_len]; dsimp only [rg3]; rw [hlr, hiw, h2.rl, h2.wl]; dsimp only [rg1]; rw [hlw]; omega)
        (by rw [h2.cslen, hcs4l']; omega) (by have := h2.rem_ge; omega) (fun hc => hnc (by simp [Simplicity.BitMachine.exec, hc]))
      cases hp2_res : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.right.val, hti⟩)) s₃ with
      | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp2_res]))
      | aborted =>
        rw [hp2_res] at hres2; rw [show Simplicity.BitMachine.exec (.seq _ _) s₃ = .aborted by simp [Simplicity.BitMachine.exec, hp2_res]]
        obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hres2
        exact ⟨c', rf', wf', cs', rg', err, hloop1.trans (h2.loop_eq.trans (hloop3.trans hl)), he⟩
      | running s₄ =>
        rw [hp2_res] at hres2; rw [exec_seq_running hp2_res] at hnc ⊢
        obtain ⟨c4, rf4, wf4, cs4', rg4, rem4, cw_t, h4⟩ := hres2
        obtain ⟨s₅, hdrop_abs⟩ := exec_prim_end (prim_ne_aborted_dropFrame s₄) hnc; rw [hdrop_abs]
        have hrf4_len : rf4.length = rf.length := by rw [h4.rflen, hrf3l]
        have hwf2_top : wf2.val[rg2.write_len.val - 1]'(by rw [slice_val_length, hwf2_len, h2.wl]; dsimp only [rg1]; omega) =
            { start := regs.cell_top, cursor := cw_s, «end» := e, _pad := 0#u32 } := by
          have h := h2.wf_top; rw [hwf1_top] at h; simpa only [h2.wl] using h
        have hrf4_top : rf4.val[rg4.read_len.val - 1]'(by have := h4.refines.read_len_le; somega) =
            { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } := by
          have h := h4.rf_eq regs.read_len.val (by dsimp only [rg3]; rw [hlr, h2.rl]; dsimp only [rg1]; omega)
          rw [hrf3_new, hwf2_top] at h
          have hidx : rg4.read_len.val - 1 = regs.read_len.val := by rw [h4.rl]; dsimp only [rg3]; rw [hlr, h2.rl]; dsimp only [rg1]; omega
          simpa only [hidx] using h
        have hwf2_orig : ∀ j (hj : j < regs.write_len.val),
            wf2.val[j]'(by rw [slice_val_length, hwf2_len]; have := hst.write_len_le; omega) =
              wf.val[j]'(by have := hst.write_len_le; somega) := fun j hj => by
          rw [h2.wf_old j (by dsimp only [rg1]; omega), hwf1_old j hj]
        have hwl3_eq : rg3.write_len.val = regs.write_len.val := by dsimp only [rg3]; rw [hiw, h2.wl]; dsimp only [rg1]; omega
        have hP_lt4 : P < cs4'.length := by have := h4.cslen; have := h2.cslen; omega
        obtain ⟨iP0, _, hiP0v⟩ := u32_sub_ok (x := rg4.stack_len) (y := 1#u32) (by have := h4.sl; change 1 ≤ rg4.stack_len.val; omega)
        have hiP0 : iP0.val = P := by have := h4.sl; change iP0.val = rg4.stack_len.val - 1 at hiP0v; omega
        obtain ⟨ir, hir, hdrop_ok, hst5⟩ := drop_frame_refines_exec (h4.refines.with_stack_len iP0) hdrop_abs
          (by rw [hrf4_top]; dsimp only; rw [h4.ct]; dsimp only [rg3]; rw [h2.ct])
          (fun j hj => by
            dsimp only at hj ⊢; rw [hrf4_top]
            have hjo : j < regs.read_len.val := by rw [h4.rl] at hj; dsimp only [rg3] at hj; rw [hlr, h2.rl] at hj; dsimp only [rg1] at hj; omega
            rw [h4.rf_eq j (by dsimp only [rg3]; rw [hlr, h2.rl]; dsimp only [rg1]; omega), hrf3_old j hjo]
            exact hst.read_end_le j hjo)
          (fun j hj => by
            dsimp only at hj ⊢; rw [hrf4_top]
            have hjo : j < regs.write_len.val := by rw [h4.wl] at hj; omega
            by_cases hl : j = regs.write_len.val - 1
            · subst hl; have h := h4.wf_top; simp only [hwl3_eq] at h
              rw [hwf2_orig _ (by omega)] at h; rw [h]; exact hst.write_end_le _ (by omega)
            · rw [h4.wf_old j (by omega), hwf2_orig j hjo]; exact hst.write_end_le j hjo)
        have hstep3 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
            c4 rf4 wf4 cs4' { rg4 with stack_len := iP0 } (cs4'.val[P]'hP_lt4) =
            ok (core.result.Result.Ok (), c4, rf4, wf4, cs4', { rg4 with cell_top := regs.cell_top, read_len := ir, stack_len := iP0 }) := by
          rw [h4.cs_eq P (by omega), h2.cs_eq P (by omega), hcs4_at.2.1]
          simpa only [hrf4_top] using exec_step_tag_drop hdrop_ok
        obtain ⟨rem5, hrem5v, hloop5⟩ := exec_into_loop_step_ok (rem := rem4) h4.sl hP_lt4 (by have := h4.rem_ge; have := h2.rem_ge; omega) iP0 hiP0 hstep3
        have hw0_eq : wf2.val[rg3.write_len.val - 1]'(by rw [slice_val_length, hwf2_len]; have := hst.write_len_le; omega) =
            wf.val[regs.write_len.val - 1]'(by have := hst.write_len_le; somega) := by
          simpa only [hwl3_eq] using hwf2_orig (regs.write_len.val - 1) (by omega)
        refine ⟨c4, rf4, wf4, cs4', { rg4 with cell_top := regs.cell_top, read_len := ir, stack_len := iP0 }, rem5, cw_t,
          { loop_eq := hloop1.trans (h2.loop_eq.trans (hloop3.trans (h4.loop_eq.trans hloop5)))
            refines := by simpa only [hrf4_top] using hst5
            clen := by rw [h4.clen, h2.clen], rflen := hrf4_len
            wflen := by rw [h4.wflen, hwf2_len], cslen := by rw [h4.cslen, h2.cslen, hcs4l']
            ct := rfl, rl := by rw [u32_eq_iff]; dsimp only; rw [hir, h4.rl]; dsimp only [rg3]; rw [hlr, h2.rl]; dsimp only [rg1]; omega
            wl := by rw [u32_eq_iff]; dsimp only; rw [h4.wl]; omega
            sl := hiP0, rem_ge := by have := h4.rem_ge; have := h2.rem_ge; omega, rem_le := by have := h4.rem_le; have := h2.rem_le; omega
            rf_eq := fun k hk => by
              rw [h4.rf_eq k (by dsimp only [rg3]; rw [hlr, h2.rl]; dsimp only [rg1]; omega), hrf3_old k hk]
            wf_old := fun k hk => by rw [h4.wf_old k (by omega), hwf2_orig k (by omega)]
            wf_top := by have h := h4.wf_top; rw [hw0_eq] at h; simpa only [hwl3_eq] using h
            cw_ge := by have h := h4.cw_ge; rwa [hw0_eq] at h
            cs_eq := fun k hk => by rw [h4.cs_eq k (by omega), h2.cs_eq k (by omega), hcs4_at.1 k hk]
            pres := fun q hq1 hq2 => by
              rw [h4.pres q (by dsimp only [rg3]; rw [h2.ct]; dsimp only [rg1]; omega) (by rwa [hw0_eq]),
                h2.pres q (by dsimp only [rg1]; omega) (by dsimp only [rg1]; rw [hwf1_top]; dsimp only; omega)] }⟩
  -- 8. CASE
  | case hs_lt ht_lt A B C hsrc_c _ _ _ _ hop _ =>
    simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
      execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
      Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcc hcf hcs hfuel hnc ⊢
    have hsi := Nat.lt_trans hs_lt hi; have hti := Nat.lt_trans ht_lt hi
    have hmpos_s := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
    refine exec_case_unified hwf.wf_ty hst nd hsrc_lt (by rw [hsrc_den, ← hsrc_c]) hsl hPlt (by omega) iP hiP
      (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch)
      _ _ hnc
      (fun _ => Or.inr ⟨_, execSteps (denote ⟨nd.left.val, hsi⟩), rfl,
        by rw [hop]; exact u32_ne_of_val_ne (by rw [op_case_val, op_assertr_val]; omega), by omega, by omega,
        fun rf1 cs2 l2 rem1 s₁ hst1 hrf1l hcs2l hs1c hs1f hl2 hrem1 hgoto hnc_c =>
          ih nd.left.val hs_lt hsi nd.left rfl cells rf1 wf cs2 _ rem1 s₁ (P + 1) hst1 hl2 (by omega) (hgoto (by omega))
            (by rw [hs1c]; omega) (by rw [hs1f, hrf1l]; omega) (by rw [hcs2l]; omega) hrem1 hnc_c⟩)
      (fun _ => Or.inr ⟨_, execSteps (denote ⟨nd.right.val, hti⟩), rfl,
        by rw [hop]; exact u32_ne_of_val_ne (by rw [op_case_val, op_assertl_val]; omega), by omega, by omega,
        fun rf1 cs2 l2 rem1 s₁ hst1 hrf1l hcs2l hs1c hs1f hl2 hrem1 hgoto hnc_c =>
          ih nd.right.val ht_lt hti nd.right rfl cells rf1 wf cs2 _ rem1 s₁ (P + 1) hst1 hl2 (by omega) (hgoto (by omega))
            (by rw [hs1c]; omega) (by rw [hs1f, hrf1l]; omega) (by rw [hcs2l]; omega) hrem1 hnc_c⟩)
  -- 9. ASSERTL
  | assertl hs_lt A B C _ hsrc_c _ _ hop _ _ =>
    simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
      execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
      Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcc hcf hcs hfuel hnc ⊢
    have hsi := Nat.lt_trans hs_lt hi; have hmpos := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
    refine exec_case_unified hwf.wf_ty hst nd hsrc_lt (by rw [hsrc_den, ← hsrc_c]) hsl hPlt (by omega) iP hiP
      (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch)
      _ _ hnc
      (fun _ => Or.inr ⟨_, execSteps (denote ⟨nd.left.val, hsi⟩), rfl,
        by rw [hop]; exact u32_ne_of_val_ne (by rw [op_assertl_val, op_assertr_val]; omega), by omega, by omega,
        fun rf1 cs2 l2 rem1 s₁ hst1 hrf1l hcs2l hs1c hs1f hl2 hrem1 hgoto hnc_c =>
          ih nd.left.val hs_lt hsi nd.left rfl cells rf1 wf cs2 _ rem1 s₁ (P + 1) hst1 hl2 (by omega) (hgoto (by omega))
            (by rw [hs1c]; exact hcc) (by rw [hs1f, hrf1l]; exact hcf) (by rw [hcs2l]; omega) hrem1 hnc_c⟩)
      (fun _ => Or.inl ⟨rfl, hop, by omega⟩)
  -- 10. ASSERTR
  | assertr ht_lt A B C _ hsrc_c _ _ hop _ _ =>
    simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
      execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
      Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcc hcf hcs hfuel hnc ⊢
    have hti := Nat.lt_trans ht_lt hi; have hmpos := maxStack_pos (denote ⟨nd.right.val, hti⟩)
    refine exec_case_unified hwf.wf_ty hst nd hsrc_lt (by rw [hsrc_den, ← hsrc_c]) hsl hPlt (by omega) iP hiP
      (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch)
      _ _ hnc
      (fun _ => Or.inl ⟨rfl, hop, by omega⟩)
      (fun _ => Or.inr ⟨_, execSteps (denote ⟨nd.right.val, hti⟩), rfl,
        by rw [hop]; exact u32_ne_of_val_ne (by rw [op_assertr_val, op_assertl_val]; omega), by omega, by omega,
        fun rf1 cs2 l2 rem1 s₁ hst1 hrf1l hcs2l hs1c hs1f hl2 hrem1 hgoto hnc_c =>
          ih nd.right.val ht_lt hti nd.right rfl cells rf1 wf cs2 _ rem1 s₁ (P + 1) hst1 hl2 (by omega) (hgoto (by omega))
            (by rw [hs1c]; exact hcc) (by rw [hs1f, hrf1l]; exact hcf) (by rw [hcs2l]; omega) hrem1 hnc_c⟩)
  -- 11. PAIR
  | pair hs_lt ht_lt _ _ _ hop _ =>
    simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
      execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
      Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcc hcf hcs hfuel hnc ⊢
    have hsi := Nat.lt_trans hs_lt hi; have hti := Nat.lt_trans ht_lt hi
    have hmpos_s := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
    obtain ⟨l1, i0, hl1, hi0, hp1⟩ := push_ok (cs := cs) (regs := { regs with stack_len := iP })
      bit_machine.STEP_GOTO nd.right (by dsimp only; omega) (by dsimp only; omega)
    obtain ⟨l2, i1, hl2, hi1, hp2⟩ := push_ok (cs := cs.set i0 { tag := bit_machine.STEP_GOTO, arg := nd.right }) (regs := { regs with stack_len := l1 })
      bit_machine.STEP_GOTO nd.left (by dsimp only at hl1 ⊢; rw [Slice.set_length]; omega) (by dsimp only at hl1 ⊢; omega)
    let cs2 := (cs.set i0 { tag := bit_machine.STEP_GOTO, arg := nd.right }).set i1 { tag := bit_machine.STEP_GOTO, arg := nd.left }
    have hcs2l : cs2.length = cs.length := by simp only [cs2, Slice.set_length]
    have hstep : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
        ok (core.result.Result.Ok (), cells, rf, wf, cs2, { regs with stack_len := l2 }) := by
      rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch; simp [hp1, hp2, cs2]
    obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step_ok (rem := rem) hsl hPlt (by omega) iP hiP hstep
    have hres := ih nd.left.val hs_lt hsi nd.left rfl cells rf wf cs2 { regs with stack_len := l2 } rem1 s (P + 1)
      (hst.with_stack_len l2) (by dsimp only at hl1 hl2 ⊢; omega) (by rw [hcs2l]; omega)
      (by rw [slice_set_get, if_pos (by dsimp only at hl1 hi1; omega)]) (by omega) (by omega) (by rw [hcs2l]; omega) (by omega)
      (fun hc => hnc (by simp [Simplicity.BitMachine.exec, hc]))
    cases hp1_res : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, hsi⟩)) s with
    | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp1_res]))
    | aborted =>
      rw [hp1_res] at hres; rw [show Simplicity.BitMachine.exec (.seq _ _) s = .aborted by simp [Simplicity.BitMachine.exec, hp1_res]]
      obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hres; exact ⟨c', rf', wf', cs', rg', err, hloop1.trans hl, he⟩
    | running s₁ =>
      rw [hp1_res] at hres; rw [exec_seq_running hp1_res] at hnc ⊢
      obtain ⟨c1, rf1, wf1, cs_s, rg_s, rem_s, cw1, h1⟩ := hres
      have hres2 := ih nd.right.val ht_lt hti nd.right rfl c1 rf1 wf1 cs_s rg_s rem_s s₁ P h1.refines h1.sl
        (by have := h1.cslen; omega)
        (by rw [h1.cs_eq P (by omega), slice_set_get, if_neg (by dsimp only at hl1 hi1; omega), slice_set_get, if_pos (by dsimp only at hi0; omega)])
        (by rw [← h1.refines.cell_top_eq, h1.ct, hst.cell_top_eq, h1.clen]; omega)
        (by rw [← h1.refines.frames_eq, h1.rl, h1.wl, hst.frames_eq, h1.rflen, h1.wflen]; omega)
        (by rw [h1.cslen, hcs2l]; omega) (by have := h1.rem_ge; omega) hnc
      cases hp2_res : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.right.val, hti⟩)) s₁ with
      | crashed => exact False.elim (hnc hp2_res)
      | aborted =>
        rw [hp2_res] at hres2; obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hres2
        exact ⟨c', rf', wf', cs', rg', err, hloop1.trans (h1.loop_eq.trans hl), he⟩
      | running s₂ =>
        rw [hp2_res] at hres2; obtain ⟨c2, rf2, wf2, cs_t, rg_t, rem_t, cw2, h2⟩ := hres2
        have h1wl : rg_s.write_len = regs.write_len := h1.wl
        have h1cw : (wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega)).cursor.val ≤ cw1.val := h1.cw_ge
        have htop1 : wf1.val[rg_s.write_len.val - 1]'(by rw [slice_val_length, h1.wflen, h1wl]; have := hst.write_len_eq; have := hst.write_len_le; omega) =
            { wf.val[regs.write_len.val - 1]'(by have := hst.write_len_eq; have := hst.write_len_le; somega) with cursor := cw1, _pad := 0#u32 } := by
          simpa only [h1wl] using h1.wf_top
        have hcw2_ge : cw1.val ≤ cw2.val := by have h := h2.cw_ge; rw [htop1] at h; exact h
        refine ⟨c2, rf2, wf2, cs_t, rg_t, rem_t, cw2,
          { loop_eq := hloop1.trans (h1.loop_eq.trans h2.loop_eq), refines := h2.refines
            clen := by rw [h2.clen, h1.clen], rflen := by rw [h2.rflen, h1.rflen]
            wflen := by rw [h2.wflen, h1.wflen], cslen := by rw [h2.cslen, h1.cslen, hcs2l]
            ct := by rw [h2.ct, h1.ct], rl := by rw [h2.rl, h1.rl], wl := by rw [h2.wl, h1.wl], sl := h2.sl
            rem_ge := by have := h2.rem_ge; have := h1.rem_ge; omega, rem_le := by have := h2.rem_le; have := h1.rem_le; omega
            rf_eq := fun k hk => by rw [h2.rf_eq k (by rw [h1.rl]; exact hk), h1.rf_eq k hk]
            wf_old := fun k hk => by rw [h2.wf_old k (by rw [h1wl]; exact hk), h1.wf_old k hk]
            wf_top := by have h := h2.wf_top; rw [htop1, frame_with_cursor_comp] at h; simpa only [h1wl] using h
            cw_ge := by omega
            cs_eq := fun k hk => by
              rw [h2.cs_eq k hk, h1.cs_eq k (by omega),
                slice_set_get, if_neg (by dsimp only at hl1 hi1; omega), slice_set_get, if_neg (by dsimp only at hi0; omega)]
            pres := fun q hq1 hq2 => by
              rw [h2.pres q (by rw [h1.ct]; exact hq1) (by rw [htop1]; dsimp only; omega),
                h1.pres q hq1 (by dsimp only; omega)] }⟩
  -- 12. DISCONNECT
  | disconnect hs_lt ht_lt B C D hsSrc hsTgt _ _ _ hop _ =>
    simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells] at hcc
    simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames] at hcf
    simp only [maxStack_castTerm, maxStack] at hcs
    simp only [execSteps_castTerm, execSteps] at hfuel
    simp only [translate_castTerm, execSteps_castTerm, Simplicity.BitMachine.translate, execSteps, cmr_castTerm] at hnc ⊢
    set A := tyDenote (srcIdx ⟨idxNat, hi⟩)
    rw [show (Simplicity.Ty.prod (.word 8) A).bitSize + (Simplicity.Ty.prod B C).bitSize =
        256 + A.bitSize + (B.bitSize + C.bitSize) by
      simp only [Simplicity.Ty.bitSize, Simplicity.Ty.word_bitSize]] at hcc
    have hsi := Nat.lt_trans hs_lt hi; have hti := Nat.lt_trans ht_lt hi
    have hmpos_s := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
    set cmrCells := Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv 8).invFun (Simplicity.Merkle.cmr js.toJetRoot (denote ⟨nd.right.val, hti⟩)).toBitVec)
    rw [exec_disconnect_peel] at hnc ⊢
    -- Peel 5 abstract setup steps
    obtain ⟨s₁, he1, heq1, hnc⟩ := exec_prim_seq (prim_ne_aborted_newFrame _ s) hnc; rw [heq1]
    obtain ⟨s₂, he2, heq2, hnc⟩ := exec_prim_seq (prim_ne_aborted_writeCells _ s₁) hnc; rw [heq2]
    obtain ⟨s₃, he3, heq3, hnc⟩ := exec_prim_seq (prim_ne_aborted_copy _ s₂) hnc; rw [heq3]
    obtain ⟨s₄, he4, heq4, hnc⟩ := exec_prim_seq (prim_ne_aborted_moveFrame s₃) hnc; rw [heq4]
    obtain ⟨s₅, he5, heq5, hnc⟩ := exec_prim_seq (prim_ne_aborted_newFrame _ s₄) hnc; rw [heq5]
    -- Concrete setup (`exec_disconnect`)
    have hna_s := node_at_ok (nodes := nodes) (node_len := node_len) (idx := nd.left) hsi hwf.len_le_nodes
    have hes := hwf.entry_wf ⟨nd.left.val, hsi⟩; have het := hwf.entry_wf ⟨nd.right.val, hti⟩; dsimp only at hes het
    set ns := nodes.val[nd.left.val]'(Nat.lt_of_lt_of_le hsi hwf.len_le_nodes)
    have ht_cast : (UScalar.cast .Usize nd.right).val = nd.right.val := U32.cast_Usize_val_eq _
    have ht_rlt : nd.right.val < roots.length := Nat.lt_of_lt_of_le hti hwf.len_le_roots
    have hns_src_lt : ns.src_ty.val < ty_len.val := by rw [hes.1]; exact (srcIdx ⟨nd.left.val, hsi⟩).isLt
    have hns_tgt_lt : ns.tgt_ty.val < ty_len.val := by rw [hes.2.1]; exact (tgtIdx ⟨nd.left.val, hsi⟩).isLt
    obtain ⟨w_in, hw_in, hwinv⟩ := ty_width_wf hwf.wf_ty hns_src_lt
    obtain ⟨w1, hw1, hw1v⟩ := ty_width_wf hwf.wf_ty hsrc_lt
    have hns_tgt_eq : tyDenote ⟨ns.tgt_ty.val, hns_tgt_lt⟩ = .prod B C := by
      rw [← hsTgt]; congr 1; exact Fin.ext hes.2.1
    obtain ⟨bIdx, _, hb_lt, _, hsp_bc, hB_eq, _⟩ := ty_split_prod_wf hwf.wf_ty hns_tgt_lt hns_tgt_eq
    obtain ⟨w2, hw2, hw2v⟩ := ty_width_wf hwf.wf_ty hns_tgt_lt
    obtain ⟨w3, hw3, hw3v⟩ := ty_width_wf hwf.wf_ty hb_lt
    have hwin_eq : w_in.val = 256 + A.bitSize := by
      rw [hwinv, show tyDenote ⟨ns.src_ty.val, hns_src_lt⟩ = .prod (.word 8) A by rw [← hsSrc]; congr 1; exact Fin.ext hes.1]
      simp [Simplicity.Ty.bitSize, Simplicity.Ty.word_bitSize]
    have hw1_eq : w1.val = A.bitSize := by rw [hw1v, hsrc_den]
    have hw2_eq : w2.val = B.bitSize + C.bitSize := by rw [hw2v, hns_tgt_eq]; rfl
    have hw3_eq : w3.val = B.bitSize := by rw [hw3v, hB_eq]
    obtain ⟨c2, rf1, wf4, cs6, e1, e2, lr1, lw2, l6, rem1, hrf1l, hwf4l, hcs6l', hcl2,
      he1v, he2v, hlr1, hlw2, hl6, hrem1v, ⟨hloop1, hst5⟩,
      hrf1_new, hrf1_old, hwf4_new, hwf4_old, hcs6_old, hcs6_0, hcs6_1, hcs6_2, hcs6_3, hcs6_4, hcs6_5, hpr_setup⟩ :=
      exec_disconnect_setup (rem := rem) hst hsl hPlt iP hiP nd ns bIdx _ w_in w1 w2 w3 A.bitSize B.bitSize C.bitSize cmrCells
        hti ht_rlt hna_s hw_in hw1 hsp_bc hw2 hw3 hwin_eq hw1_eq hw2_eq hw3_eq
        (Simplicity.BitMachine.encode_word_length 8 _)
        (hash256_bytes_match_encode _ _ het.2.2.2.2.2.1)
        (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch)
        he1 he2 he3 he4 he5 (by omega) (by omega) (by omega) (by omega)
    exact exec_disconnect_tail hst hcl2 hrf1l hwf4l hcs6l' he1v he2v hlr1 hlw2 hl6 hrem1v hw3_eq
      (by omega) (by omega) hfuel hloop1 hst5 hrf1_new hrf1_old hwf4_new hwf4_old
      hcs6_old hcs6_0 hcs6_1 hcs6_2 hcs6_3 hcs6_4 hpr_setup hnc
      (fun hnc1 => ih nd.left.val hs_lt hsi nd.left rfl c2 rf1 wf4 cs6
        { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 } rem1 s₅ (P + 5) hst5
        (by dsimp only; omega) (by omega) hcs6_5
        (by rw [← hst5.cell_top_eq]; dsimp only; rw [he2v, he1v, hst.cell_top_eq, hcl2]; omega)
        (by rw [← hst5.frames_eq, hrf1l, hwf4l]; dsimp only; rw [hlr1, hlw2]; have := hst.frames_eq; omega)
        (by rw [hcs6l']; omega) (by omega) hnc1)
      (fun c_cf rf_cf wf_cf cs_s rg_cf rem_cf s₉ hst9 hclc hrfc hwfc hcsc hct hrl hwl hsl_c hcs2 hrem_c hnc2 =>
        ih nd.right.val ht_lt hti nd.right rfl c_cf rf_cf wf_cf cs_s rg_cf rem_cf s₉ (P + 2) hst9
          hsl_c (by omega) (hcs2 (by omega))
          (by rw [← hst9.cell_top_eq, hct, he2v, he1v, hst.cell_top_eq, hclc]; omega)
          (by rw [← hst9.frames_eq, hrfc, hwfc, hrl, hwl]; have := hst.frames_eq; omega)
          (by rw [hcsc]; omega) hrem_c hnc2)
  -- 13. WITNESS
  | witness b hop _ =>
    simp only [Simplicity.BitMachine.translate, execSteps] at hfuel hnc ⊢
    obtain ⟨hnd_r, hwb_len, hwb_u32, hwb_match⟩ :=
      hpay.witness_wf ⟨idxNat, hi⟩ (Nat.lt_of_lt_of_le hi hwf.len_le_nodes) b hop htm_eq
    obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty htgt_lt
    have hweq : w.val = (tyDenote (tgtIdx ⟨idxNat, hi⟩)).bitSize := by rw [hwv, htgt_den]
    have hnr : nd.right = w := (u32_eq_iff _ _).mpr (by change nd.right.val = _ at hnd_r; omega)
    obtain ⟨s', hwr_abs⟩ := exec_prim_end (prim_ne_aborted_writeCells _ s) hnc; rw [hwr_abs]
    obtain ⟨c1, idxW, c, hidxW, hcv, hl1, hwb, hst1, hpr⟩ :=
      write_buf_refines_exec hstP witness_bits nd.left w (Simplicity.BitMachine.encode b)
        (by rw [Simplicity.BitMachine.encode_length, hweq]) (by rw [← hnr]; exact hwb_len)
        (by rw [← hnr]; exact hwb_u32) hwb_match hwr_abs
    exact runPost_of_write_step hst hst1 hidxW hcv hl1 hpr hsl hPlt hfuel hiP
      (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]
          bm_dispatch; simp [hw, hnr, hwb])
  -- 14. FAIL
  | fail _ _ hop _ _ _ =>
    simp only [Simplicity.BitMachine.translate, Simplicity.BitMachine.exec, execSteps] at hfuel ⊢
    have hstep : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
        ok (core.result.Result.Err bit_machine.ExecError.FailNode, cells, rf, wf, cs, { regs with stack_len := iP }) := by
      rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch
    exact ⟨cells, rf, wf, cs, { regs with stack_len := iP }, bit_machine.ExecError.FailNode,
      exec_into_loop_step_err hsl hPlt hfuel iP hiP hstep, Or.inr (Or.inl rfl)⟩
  -- 15. WORD
  | word wval _ hsrc_c htgt_c hop _ =>
    simp only [translate_castTerm, execSteps_castTerm, Simplicity.BitMachine.translate, execSteps] at hfuel hnc ⊢
    obtain ⟨hwb_len, hwb_u32, hwb_match⟩ :=
      hpay.word_wf ⟨idxNat, hi⟩ (Nat.lt_of_lt_of_le hi hwf.len_le_nodes) nd.aux0.val wval hsrc_c htgt_c hop htm_eq
    obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty htgt_lt
    have hweq : w.val = 2 ^ nd.aux0.val := by rw [hwv, htgt_den, ← htgt_c, Simplicity.Ty.word_bitSize]
    obtain ⟨s', hwr_abs⟩ := exec_prim_end (prim_ne_aborted_writeCells _ s) hnc; rw [hwr_abs]
    obtain ⟨c1, idxW, c, hidxW, hcv, hl1, hwb, hst1, hpr⟩ :=
      write_buf_refines_exec hstP word_bits nd.left w
        (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv nd.aux0.val).invFun wval))
        (by rw [Simplicity.BitMachine.encode_word_length, hweq]) (by change nd.left.val + 2 ^ nd.aux0.val ≤ _ at hwb_len; omega)
        (by change nd.left.val + 2 ^ nd.aux0.val ≤ _ at hwb_u32; omega) hwb_match hwr_abs
    exact runPost_of_write_step hst hst1 hidxW hcv hl1 hpr hsl hPlt hfuel hiP
      (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]
          bm_dispatch; simp [hw, hwb])
  -- 16. JET
  | jet j hop _ _ haux =>
    simp only [execSteps] at hfuel ⊢
    have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
    have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
    let r := rf.val[regs.read_len.val - 1]'(by have := hst.read_len_le; somega)
    let w := wf.val[regs.write_len.val - 1]'(by have := hst.write_len_le; somega)
    have hr_m : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
    have hw_m : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
    have htop_r : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok hr_pos hst.read_len_le
    have htop_w : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok hw_pos hst.write_len_le
    simp only [Simplicity.BitMachine.translate, Simplicity.BitMachine.exec] at hnc ⊢
    split at hnc; swap; · exact False.elim (hnc rfl)
    rename_i hcond; rw [if_pos hcond]; rcases hcond with ⟨hrn, hwe⟩
    cases hdec : Simplicity.BitMachine.decode _ (s.activeReadFrame.nextData.take _) with
    | none => simp only [hdec] at hnc; exact False.elim (hnc rfl)
    | some a =>
      simp only [hdec] at hnc ⊢
      obtain ⟨n, hn, hnv⟩ := hjets.in_bits j
      obtain ⟨n1, hn1, hn1v⟩ := hjets.out_bits j
      obtain ⟨wIn, hwIn, hwInv⟩ := ty_width_wf hwf.wf_ty hsrc_lt
      obtain ⟨wOut, hwOut, hwOutv⟩ := ty_width_wf hwf.wf_ty htgt_lt
      have hwIneq : wIn = n := (u32_eq_iff _ _).mpr (by rw [hwInv, hsrc_den, hnv])
      have hwOuteq : wOut = n1 := (u32_eq_iff _ _).mpr (by rw [hwOutv, htgt_den, hn1v])
      obtain ⟨r6, hr6, hr6s⟩ := advance_spec r n; rw [if_pos (by have := hr_m.end_eq; omega)] at hr6s; obtain ⟨_, rfl, _⟩ := hr6s
      obtain ⟨r7, hr7, hr7s⟩ := advance_spec w n1; rw [if_pos (by have := hw_m.end_eq; omega)] at hr7s; obtain ⟨c, rfl, hcv⟩ := hr7s
      have hrb : r.cursor.val + (tyDenote (srcIdx ⟨idxNat, hi⟩)).bitSize ≤ min (8 * cells.length) U32.max := by
        have hre : r.«end».val ≤ regs.cell_top.val := hst.read_end_le _ (by omega)
        have := hst.cell_top_le; have := u32_val_le_max r.«end»; have := hr_m.end_eq; omega
      have hwb : w.cursor.val + (tyDenote (tgtIdx ⟨idxNat, hi⟩)).bitSize ≤ min (8 * cells.length) U32.max := by
        have hwe' : w.«end».val ≤ regs.cell_top.val := hst.write_end_le _ (by omega)
        have := hst.cell_top_le; have := u32_val_le_max w.«end»; have := hw_m.end_eq; omega
      obtain ⟨resJ, c1, hrunJ, hpostJ⟩ := hjets.exec j cells r.cursor w.cursor a hrb hwb ((hr_m.cells_next.take _).of_decode hdec)
      cases hsem : js.sem j env a with
      | none =>
        simp only [hsem] at hpostJ ⊢; rcases hpostJ with ⟨rfl, hc1⟩; rw [hc1] at hrunJ
        have hjet : bit_machine.exec_jet profile tys ty_len nd cells rf wf { regs with stack_len := iP } =
            ok (core.result.Result.Err bit_machine.ExecError.JetFailed, cells, wf) := by
          unfold bit_machine.exec_jet; rw [haux]
          simp [hn, hn1, hwIn, hwOut, hwIneq, hwOuteq, htop_r, htop_w, hr6, hr7, hrunJ, bit_machine.jet_error]
        have hstep : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
            cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
            ok (core.result.Result.Err bit_machine.ExecError.JetFailed, cells, rf, wf, cs, { regs with stack_len := iP }) := by
          rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch; simp [hjet]
        exact ⟨cells, rf, wf, cs, { regs with stack_len := iP }, bit_machine.ExecError.JetFailed,
          exec_into_loop_step_err hsl hPlt hfuel iP hiP hstep, Or.inr (Or.inr rfl)⟩
      | some b =>
        simp only [hsem] at hpostJ ⊢
        obtain ⟨⟨nRet, rfl, _⟩, hcl1, hcm1, hpr1⟩ := hpostJ
        have hencl : (Simplicity.BitMachine.encode b).length = (tyDenote (tgtIdx ⟨idxNat, hi⟩)).bitSize :=
          Simplicity.BitMachine.encode_length b
        rw [if_pos hencl]
        obtain ⟨idxW, hidxW, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
        have hjet : bit_machine.exec_jet profile tys ty_len nd cells rf wf { regs with stack_len := iP } =
            ok (core.result.Result.Ok (), c1, wf.set idxW { w with cursor := c, _pad := 0#u32 }) := by
          unfold bit_machine.exec_jet; rw [haux]
          simp [hn, hn1, hwIn, hwOut, hwIneq, hwOuteq, htop_r, htop_w, hr6, hr7, hrunJ, with_cursor_eq, hset]
        have hst1 := hstP.advance_write (Simplicity.BitMachine.encode b) (by omega) hcl1 c idxW hidxW
          (by change c.val = w.cursor.val + (Simplicity.BitMachine.encode b).length; omega) hcm1
          (fun q hq => hpr1 q (by change ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + (Simplicity.BitMachine.encode b).length) at hq; omega))
        exact runPost_of_write_step hst (by simpa only [hencl] using hst1) hidxW (by omega) hcl1
          (fun q hq => hpr1 q (by change ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + _) at hq; omega))
          hsl hPlt hfuel hiP
          (by rw [hstep_node]; unfold bit_machine.exec_node; rw [hna, bind_tc_ok]; dsimp only; rw [hop]; bm_dispatch; dsimp only [w] at hjet; simp [hjet])

/-! ### 8. Headline end-to-end refinement, bounds composition, and non-vacuity -/

theorem exec_into_refines_eval
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    (hjets : JetCompatible profile js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits)
    (root_idx : Std.U32) (hroot : root_idx.val < node_len.val)
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (a : (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).Sem)
    (hcells_in : CellsMatch cells 0 (Simplicity.BitMachine.encode a))
    (hcap_cells :
      Simplicity.StaticAnalysis.totalCells (denote ⟨root_idx.val, hroot⟩) ≤
        min (8 * cells.length) U32.max)
    (hcap_frames :
      Simplicity.StaticAnalysis.totalFrames (denote ⟨root_idx.val, hroot⟩) ≤
        min (min read_frames.length write_frames.length) U32.max)
    (hcap_stack :
      maxStack (denote ⟨root_idx.val, hroot⟩) ≤ min call_stack.length U32.max)
    (hfuel : execSteps (denote ⟨root_idx.val, hroot⟩) ≤ max_steps.val) :
    ∃ res cells' rf' wf' cs',
      bit_machine.run profile tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.cursor.val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.«end».val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = cells.length ∧
            rf'.length = read_frames.length ∧
            wf'.length = write_frames.length ∧
            cs'.length = call_stack.length ∧
            CellsMatch cells' (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize
              (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize →
              bitAt cells' q = bitAt cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed := by
  let root : Fin node_len.val := ⟨root_idx.val, hroot⟩
  let A := tyDenote (srcIdx root); let B := tyDenote (tgtIdx root)
  change A.bitSize + B.bitSize + Simplicity.StaticAnalysis.extraCells (denote root) ≤ min (8 * cells.length) U32.max at hcap_cells
  change 2 + Simplicity.StaticAnalysis.extraFrames (denote root) ≤ min (min read_frames.length write_frames.length) U32.max at hcap_frames
  have hmstack_pos : 1 ≤ maxStack (denote ⟨root_idx.val, hroot⟩) := maxStack_pos _
  have hna := node_at_ok (nodes := nodes) (node_len := node_len) (idx := root_idx) hroot hwf.len_le_nodes
  set nd := nodes.val[root_idx.val]'(Nat.lt_of_lt_of_le hroot hwf.len_le_nodes)
  have he := hwf.entry_wf root; dsimp only at he
  have hsrc_lt : nd.src_ty.val < ty_len.val := by rw [he.1]; exact (srcIdx root).isLt
  have htgt_lt : nd.tgt_ty.val < ty_len.val := by rw [he.2.1]; exact (tgtIdx root).isLt
  obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty hsrc_lt
  obtain ⟨w1, hw1, hw1v⟩ := ty_width_wf hwf.wf_ty htgt_lt
  have hweq : w.val = A.bitSize := by rw [hwv]; exact congrArg Simplicity.Ty.bitSize (congrArg tyDenote (Fin.ext he.1))
  have hw1eq : w1.val = B.bitSize := by rw [hw1v]; exact congrArg Simplicity.Ty.bitSize (congrArg tyDenote (Fin.ext he.2.1))
  obtain ⟨o, ho, hos⟩ := u32_checked_add_spec w w1; rw [if_pos (by omega)] at hos; obtain ⟨w2, rfl, hw2v⟩ := hos
  set fR0 : bit_machine.Frame := { start := 0#u32, cursor := 0#u32, «end» := w, _pad := 0#u32 }
  set fW0 : bit_machine.Frame := { start := w, cursor := w, «end» := w2, _pad := 0#u32 }
  set csStep0 : bit_machine.CallStep := { tag := bit_machine.STEP_GOTO, arg := root_idx }
  set sR := read_frames.set 0#usize fR0; set sW := write_frames.set 0#usize fW0; set sCS := call_stack.set 0#usize csStep0
  set regs0 : bit_machine.Regs := { cell_top := w2, read_len := 1#u32, write_len := 1#u32, stack_len := 1#u32 }
  have hsR_0 : sR.val[0]'(by dsimp only [sR]; somega) = fR0 := by simp [sR, Slice.set_val_eq]
  have hsW_0 : sW.val[0]'(by dsimp only [sW]; somega) = fW0 := by simp [sW, Slice.set_val_eq]
  have hsCS_0 : sCS.val[0]'(by dsimp only [sCS]; somega) = csStep0 := by simp [sCS, Slice.set_val_eq]
  set s0 := Simplicity.BitMachine.fillContext Simplicity.BitMachine.emptyCtx (Simplicity.BitMachine.localBegin B a)
  have hs0_cells : Simplicity.BitMachine.runStateCells s0 = A.bitSize + B.bitSize := by
    simp only [s0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx, Simplicity.BitMachine.localBegin,
      Simplicity.BitMachine.newWriteFrame, Simplicity.BitMachine.runStateCells, Simplicity.BitMachine.natSum,
      Simplicity.BitMachine.readSize, Simplicity.BitMachine.writeSize, Simplicity.BitMachine.setFrame,
      List.map_nil, List.append_nil, List.length_nil, Simplicity.BitMachine.encode_length]
    dsimp only [A, B, root]; omega
  have hst0 : RefinesState cells sR sW regs0 s0 :=
    { read_len_eq := rfl, write_len_eq := rfl
      read_len_le := by dsimp only [sR]; rw [Slice.set_length]; change 1 ≤ read_frames.length; omega
      write_len_le := by dsimp only [sW]; rw [Slice.set_length]; change 1 ≤ write_frames.length; omega
      cell_top_eq := by change w2.val = _; rw [hs0_cells]; omega
      cell_top_le := by change w2.val ≤ 8 * cells.length; omega
      active_read := by
        have hlen_a : (Simplicity.BitMachine.encode a).length = A.bitSize := Simplicity.BitMachine.encode_length a
        simpa only [regs0, s0, fR0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx,
          Simplicity.BitMachine.localBegin, Simplicity.BitMachine.setFrame,
          show (1#u32).val - 1 = 0 from rfl, hsR_0, List.append_nil] using
          (⟨rfl, by change 0 + (Simplicity.BitMachine.encode a).length = w.val; omega,
            rfl, by simpa only [fR0, List.reverse_nil, List.nil_append, show (0#u32).val = 0 from rfl] using hcells_in⟩ : ReadFrameMatches cells fR0 ⟨[], Simplicity.BitMachine.encode a⟩)
      inactive_reads := fun _ h => by change _ < 0 at h; omega
      active_write := by
        simpa only [regs0, s0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx,
          Simplicity.BitMachine.localBegin, Simplicity.BitMachine.newWriteFrame,
          show (1#u32).val - 1 = 0 from rfl, hsW_0, List.nil_append, Nat.add_zero] using
          (⟨rfl, by change w.val + B.bitSize = w2.val; omega, rfl, fun _ h => by simp at h⟩ : WriteFrameMatches cells fW0 ⟨[], B.bitSize⟩)
      inactive_writes := fun _ h => by change _ < 0 at h; omega
      read_end_le := fun j hj => by change j < 1 at hj; obtain rfl : j = 0 := (by omega); rw [hsR_0]; change w.val ≤ w2.val; omega
      write_end_le := fun j hj => by change j < 1 at hj; obtain rfl : j = 0 := (by omega); rw [hsW_0]
      read_disjoint := fun i j hi hj _ => by change i < 1 at hi; change j < 1 at hj; omega
      write_disjoint := fun i j hi hj _ => by change i < 1 at hi; change j < 1 at hj; omega
      rw_disjoint := fun i j hi hj => by
        change i < 1 at hi; change j < 1 at hj; obtain rfl : i = 0 := (by omega); obtain rfl : j = 0 := (by omega)
        left; rw [hsR_0, hsW_0] }
  have htc := Simplicity.BitMachine.translate_correct js env (denote root) a Simplicity.BitMachine.emptyCtx
  have hno_crash : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote root)) s0 ≠ .crashed := by
    change Simplicity.BitMachine.exec _ (Simplicity.BitMachine.fillContext _ _) ≠ _; rw [htc]; cases Simplicity.eval js env (denote root) a <;> simp
  have hloop_res := exec_into_loop_goto_refines_translate hjets hwf hpay root_idx.val hroot root_idx rfl
    cells sR sW sCS regs0 max_steps s0 0 hst0 rfl (by dsimp only [sCS]; rw [Slice.set_length]; omega) hsCS_0
    (by rw [hs0_cells]; omega)
    (by dsimp only [sR, sW]; simp only [s0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx, Simplicity.BitMachine.localBegin,
          Simplicity.BitMachine.runStateFrames, List.length_nil, Slice.set_length]; omega)
    (by dsimp only [sCS]; rw [Slice.set_length, Nat.zero_add]; exact hcap_stack) hfuel hno_crash
  have hrun_eq : bit_machine.run profile tys ty_len nodes roots node_len root_idx witness_bits word_bits
      cells read_frames write_frames call_stack max_steps =
      (do let (c1, rf1, wf1, cs1, rg, res) ←
            bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits
              cells sR sW sCS regs0 max_steps
          match res with
          | core.result.Result.Ok _ =>
            if rg.read_len != 1#u32 then ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, c1, rf1, wf1, cs1)
            else if rg.write_len != 1#u32 then ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, c1, rf1, wf1, cs1)
            else
              let r3 ← bit_machine.top wf1 rg.write_len
              match r3 with
              | core.result.Result.Ok out =>
                if out.cursor != out.«end» then ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, c1, rf1, wf1, cs1)
                else ok (r3, c1, rf1, wf1, cs1)
              | core.result.Result.Err _ => ok (r3, c1, rf1, wf1, cs1)
          | core.result.Result.Err e => ok (core.result.Result.Err e, c1, rf1, wf1, cs1)) := by
    unfold bit_machine.run; dsimp only [sR, sW, sCS, fR0, fW0, csStep0, regs0]
    have h1 : ¬ (ty_len > Slice.len tys) := by show ¬ ((Slice.len tys).val < _); rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.wf_ty.len_le_tys
    have h2 : ¬ (node_len > Slice.len nodes) := by show ¬ ((Slice.len nodes).val < _); rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.len_le_nodes
    have h3 : ¬ (node_len > Slice.len roots) := by show ¬ ((Slice.len roots).val < _); rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.len_le_roots
    have h4 : ¬ (UScalar.cast .Usize root_idx ≥ node_len) := by show ¬ (node_len.val ≤ _); rw [U32.cast_Usize_val_eq]; omega
    have h5 : ¬ (Slice.len read_frames < 2#usize) := by show ¬ ((Slice.len read_frames).val < (2#usize).val); rw [Slice.len_val]; change ¬ (read_frames.length < 2); omega
    have h6 : ¬ (Slice.len write_frames < 2#usize) := by show ¬ ((Slice.len write_frames).val < (2#usize).val); rw [Slice.len_val]; change ¬ (write_frames.length < 2); omega
    have h7 : Slice.len call_stack ≠ 0#usize := fun h => by have := congrArg UScalar.val h; rw [Slice.len_val] at this; change call_stack.length = 0 at this; omega
    simp only [slice_len_ok, bind_tc_ok, h1, h2, h3, ↓reduceIte, lift, h4, hna, hw, hw1, ho, bits_fit_refines,
      show decide (w2.val ≤ 8 * (Slice.len cells).val) = true by rw [Slice.len_val]; exact decide_eq_true (by omega),
      h5, h6, core.slice.Slice.is_empty, h7, decide_false, Bool.false_eq_true,
      slice_update_ok read_frames 0#usize _ (by change 0 < read_frames.length; omega),
      slice_update_ok write_frames 0#usize _ (by change 0 < write_frames.length; omega),
      slice_update_ok call_stack 0#usize _ (by change 0 < call_stack.length; omega)]; rfl
  cases heval : Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
  | none =>
    rw [show Simplicity.BitMachine.exec _ s0 = .aborted by change Simplicity.BitMachine.exec _ (Simplicity.BitMachine.fillContext _ _) = _; rw [htc, heval]] at hloop_res
    obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hloop_res
    exact ⟨core.result.Result.Err e, c', rf', wf', cs', by rw [hrun_eq, hl, bind_tc_ok]; rfl,
      he.imp (fun h => by rw [h]) (fun h => h.imp (fun h => by rw [h]) (fun h => by rw [h]))⟩
  | some b =>
    rw [show Simplicity.BitMachine.exec _ s0 = .running (Simplicity.BitMachine.fillContext Simplicity.BitMachine.emptyCtx (Simplicity.BitMachine.localEnd a b)) by
      change Simplicity.BitMachine.exec _ (Simplicity.BitMachine.fillContext _ _) = _; rw [htc, heval]] at hloop_res
    obtain ⟨c', rf', wf', cs', rg', rem', cw', hp⟩ := hloop_res
    have hloop_ok := hp.loop_eq.trans (exec_into_loop_done_empty hp.sl)
    have htop := top_ok (frames := wf') (len := rg'.write_len) (by rw [hp.wl]; exact Nat.le_refl 1)
      (by rw [hp.wl, hp.wflen]; dsimp only [sW]; rw [Slice.set_length]; change 1 ≤ write_frames.length; omega)
    set outFrame := wf'.val[rg'.write_len.val - 1]'(by rw [hp.wl, slice_val_length, hp.wflen]; dsimp only [sW]; rw [Slice.set_length]; change 0 < write_frames.length; omega)
    have hout : outFrame = { start := w, cursor := cw', «end» := w2, _pad := 0#u32 } := by
      dsimp only [outFrame]; have h := hp.wf_top
      simp only [show regs0.write_len.val - 1 = 0 from rfl, hsW_0] at h
      simpa only [hp.wl, show regs0.write_len.val - 1 = 0 from rfl] using h
    have haw := hp.refines.active_write
    simp only [Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx, Simplicity.BitMachine.localEnd,
      Simplicity.BitMachine.fullWriteFrame] at haw
    have hce : outFrame.cursor = outFrame.«end» := (u32_eq_iff _ _).mpr (by have := haw.end_eq; dsimp only at this; change outFrame.cursor.val + (0 + 0) = _ at this; omega)
    have hcm : CellsMatch c' A.bitSize (Simplicity.BitMachine.encode b) := by
      have h := haw.cells_match; dsimp only at h
      change CellsMatch c' outFrame.start.val ((Simplicity.BitMachine.encode b).reverse ++ []).reverse at h
      rw [List.append_nil, List.reverse_reverse, show outFrame.start.val = A.bitSize by rw [hout]; exact hweq] at h; exact h
    refine ⟨core.result.Result.Ok outFrame, c', rf', wf', cs', ?_, outFrame, rfl,
      by rw [hout]; exact hweq, by rw [hce, hout]; change w2.val = A.bitSize + B.bitSize; omega,
      by rw [hout]; change w2.val = A.bitSize + B.bitSize; omega, by rw [hout], hp.clen,
      hp.rflen.trans (Slice.set_length _ _ _), hp.wflen.trans (Slice.set_length _ _ _),
      hp.cslen.trans (Slice.set_length _ _ _), hcm,
      fun q hq => hp.pres q (by change q < A.bitSize at hq; change q < w2.val; omega)
        (by have hwcur : (sW.val[regs0.write_len.val - 1]'(by dsimp only [regs0, sW]; rw [slice_val_length, Slice.set_length]; change 0 < write_frames.length; omega)).cursor.val = A.bitSize := by
              simp only [show regs0.write_len.val - 1 = 0 from rfl, hsW_0]; exact hweq
            change q < A.bitSize at hq; omega)⟩
    rw [hrun_eq, hloop_ok, bind_tc_ok]; dsimp only [uncurry]; rw [htop]
    simp only [hp.rl, hp.wl, regs0, hce, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]

private theorem execSteps_mul20_le_costBound {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J) {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    20 * execSteps t ≤ Simplicity.StaticAnalysis.costBound jc t + 20 := by
  have hw8 : (Simplicity.Ty.word 8).bitSize = 256 := by decide
  induction t <;> simp only [execSteps, Simplicity.StaticAnalysis.costBound,
    Simplicity.StaticAnalysis.costOverhead, Simplicity.Ty.bitSize, hw8] at * <;> omega

theorem execSteps_le_costBound_div_20_add_one {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J) {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    execSteps t ≤ Simplicity.StaticAnalysis.costBound jc t / 20 + 1 := by
  have := execSteps_mul20_le_costBound jc t; omega

theorem exec_into_with_computed_bounds
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    (hjets : JetCompatible profile js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits)
    (root_idx : Std.U32) (hroot : root_idx.val < node_len.val)
    (jet_costs : Slice Std.U32)
    (hjc : JetCostsWf jetId jc jet_costs)
    (bounds bounds' : Slice analysis.NodeBounds)
    (hbounds : node_len.val ≤ bounds.length)
    (hcomp : analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds =
      ok (core.result.Result.Ok (), bounds'))
    (bRoot : analysis.NodeBounds)
    (hbRoot_get : bounds'.val[root_idx.val]? = some bRoot)
    (tc tf : Std.U32)
    (htc : analysis.total_cells tys ty_len
      (nodes.val[root_idx.val]'(Nat.lt_of_lt_of_le hroot hwf.len_le_nodes)) bRoot =
      ok (core.result.Result.Ok tc))
    (htf : analysis.total_frames bRoot = ok (core.result.Result.Ok tf))
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (a : (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).Sem)
    (hcells_in : CellsMatch cells 0 (Simplicity.BitMachine.encode a))
    (hsz_cells : tc.val ≤ 8 * cells.length)
    (hsz_frames : tf.val ≤ min read_frames.length write_frames.length)
    (hsz_stack : bRoot.max_stack.val ≤ call_stack.length)
    (hfuel : execSteps (denote ⟨root_idx.val, hroot⟩) ≤ max_steps.val) :
    ∃ res cells' rf' wf' cs',
      bit_machine.run profile tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.cursor.val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.«end».val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = cells.length ∧
            rf'.length = read_frames.length ∧
            wf'.length = write_frames.length ∧
            cs'.length = call_stack.length ∧
            CellsMatch cells' (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize
              (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize →
              bitAt cells' q = bitAt cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed := by
  obtain ⟨_, _, hrun0, hlen0, hpost0⟩ := compute_bounds_into_refines hwf hjc bounds hbounds
  rw [hcomp] at hrun0; injection hrun0 with hp; injection hp with hr hb; subst hr hb
  have hb_ref := hpost0 ⟨root_idx.val, hroot⟩
  have hlt : root_idx.val < bounds'.val.length := by simp only [Slice.length] at hlen0 hbounds; omega
  rw [List.getElem?_eq_getElem hlt] at hbRoot_get; injection hbRoot_get with hb2; subst hb2
  obtain ⟨_, hrtc, hstc⟩ := total_cells_refines hwf ⟨root_idx.val, hroot⟩ hb_ref
  rw [htc] at hrtc; injection hrtc with h; subst h
  obtain ⟨_, hrtf, hstf⟩ := total_frames_refines hb_ref
  rw [htf] at hrtf; injection hrtf with h; subst h
  have hms : (bounds'.val[root_idx.val]'hlt).max_stack.val = maxStack (denote ⟨root_idx.val, hroot⟩) := hb_ref.max_stack
  have := u32_val_le_max (bounds'.val[root_idx.val]'hlt).max_stack
  exact exec_into_refines_eval hjets hwf hpay root_idx hroot cells read_frames write_frames call_stack
    max_steps a hcells_in (by omega) (by omega) (by omega) hfuel

theorem exec_into_with_computed_bounds_of_cost
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    (hjets : JetCompatible profile js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits)
    (root_idx : Std.U32) (hroot : root_idx.val < node_len.val)
    (jet_costs : Slice Std.U32)
    (hjc : JetCostsWf jetId jc jet_costs)
    (bounds bounds' : Slice analysis.NodeBounds)
    (hbounds : node_len.val ≤ bounds.length)
    (hcomp : analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds =
      ok (core.result.Result.Ok (), bounds'))
    (bRoot : analysis.NodeBounds)
    (hbRoot_get : bounds'.val[root_idx.val]? = some bRoot)
    (tc tf : Std.U32)
    (htc : analysis.total_cells tys ty_len
      (nodes.val[root_idx.val]'(Nat.lt_of_lt_of_le hroot hwf.len_le_nodes)) bRoot =
      ok (core.result.Result.Ok tc))
    (htf : analysis.total_frames bRoot = ok (core.result.Result.Ok tf))
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (a : (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).Sem)
    (hcells_in : CellsMatch cells 0 (Simplicity.BitMachine.encode a))
    (hsz_cells : tc.val ≤ 8 * cells.length)
    (hsz_frames : tf.val ≤ min read_frames.length write_frames.length)
    (hsz_stack : bRoot.max_stack.val ≤ call_stack.length)
    (hcost_unsat : bRoot.cost.val < U32.max)
    (hfuel_cost : bRoot.cost.val / 20 + 1 ≤ max_steps.val) :
    ∃ res cells' rf' wf' cs',
      bit_machine.run profile tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.cursor.val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.«end».val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = cells.length ∧
            rf'.length = read_frames.length ∧
            wf'.length = write_frames.length ∧
            cs'.length = call_stack.length ∧
            CellsMatch cells' (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize
              (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize →
              bitAt cells' q = bitAt cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed := by
  obtain ⟨_, _, hrun0, hlen0, hpost0⟩ := compute_bounds_into_refines hwf hjc bounds hbounds
  rw [hcomp] at hrun0; injection hrun0 with hp; injection hp with hr hb; subst hr hb
  have hb_ref := hpost0 ⟨root_idx.val, hroot⟩
  have hlt : root_idx.val < bounds'.val.length := by simp only [Slice.length] at hlen0 hbounds; omega
  rw [List.getElem?_eq_getElem hlt] at hbRoot_get; injection hbRoot_get with hb2; subst hb2
  have hc := hb_ref.cost; simp only [Nat.min_def] at hc
  have := execSteps_le_costBound_div_20_add_one jc (denote ⟨root_idx.val, hroot⟩)
  exact exec_into_with_computed_bounds hjets hwf hpay root_idx hroot jet_costs hjc bounds bounds'
    hbounds hcomp _ (List.getElem?_eq_getElem hlt) tc tf htc htf
    cells read_frames write_frames call_stack max_steps a hcells_in
    hsz_cells hsz_frames hsz_stack (by split at hc <;> omega)

end LoopRefinement

theorem exec_into_refines_eval_nonvacuous :
    ∃ (tys : Slice types.TyEntry) (ty_len : Std.Usize)
      (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
      (witness_bits word_bits cells : Slice Std.U8)
      (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
      (cells' : Slice Std.U8) (rf' wf' : Slice bit_machine.Frame) (cs' : Slice bit_machine.CallStep),
      bit_machine.exec_into tys ty_len nodes roots node_len 0#u32 witness_bits word_bits
        cells rf wf cs 1#u32 =
        ok (core.result.Result.Ok
          { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 },
          cells', rf', wf', cs') := by
  have h2 := usize_small_le_max (n := 2) (by decide)
  let dTy : types.TyEntry := { tag := 0#u32, left := 0#u32, right := 0#u32, bit_width := 0#u32 }
  let dB32 : Array Std.U8 32#usize := ⟨List.replicate 32 0#u8, by simp⟩
  let dNd : node.Node := { op := 0#u32, left := 0#u32, right := 0#u32, src_ty := 0#u32, tgt_ty := 0#u32, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
  let dRt : node.NodeRoots := { cmr := dB32, imr := dB32, ihr := dB32, amr := dB32 }
  let dFr : bit_machine.Frame := { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 }
  let dSt : bit_machine.CallStep := { tag := 0#u32, arg := 0#u32 }
  let tys0 : Slice types.TyEntry := ⟨[dTy], by show 1 ≤ Usize.max; omega⟩
  let tmrs0 : Slice (Array Std.U8 32#usize) := ⟨[dB32], by show 1 ≤ Usize.max; omega⟩
  let nodes0 : Slice node.Node := ⟨[dNd], by show 1 ≤ Usize.max; omega⟩
  let roots0 : Slice node.NodeRoots := ⟨[dRt], by show 1 ≤ Usize.max; omega⟩
  let emp : Slice Std.U8 := ⟨[], Nat.zero_le _⟩
  let rf0 : Slice bit_machine.Frame := ⟨[dFr, dFr], by show 2 ≤ Usize.max; omega⟩
  let cs0 : Slice bit_machine.CallStep := ⟨[dSt], by show 1 ≤ Usize.max; omega⟩
  obtain ⟨resTy, tys1, tmrs1, tyLen1, _, _, _, hspecTy⟩ :=
    ty_push_unit_refines tys0 tmrs0 0#usize Fin.elim0 (WfTyArena.empty tys0 tmrs0)
  cases resTy with
  | Err _ => exact False.elim (hspecTy.2.1 ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_le _⟩)
  | Ok _ =>
    obtain ⟨htyLen1, _, _, _, _, _, hwfTy1⟩ := hspecTy
    have hty1 : tyLen1.val = 1 := by simpa using htyLen1
    obtain ⟨tyDen1, hwfTy1', hall⟩ : ∃ td : Fin tyLen1.val → Simplicity.Ty, WfTyArena tys1 tmrs1 tyLen1.val td ∧ ∀ i, td i = .unit :=
      ⟨_, hwfTy1, fun _ => by simp [extendDenote]⟩
    obtain ⟨resNd, nodes1, roots1, nodeLen1, _, hspecNd⟩ :=
      node_push_iden_refines (J := fun _ _ => PEmpty) (jr := (Simplicity.JetSem.empty (Env := Unit)).toJetRoot)
        (jetId := fun j => nomatch j) tyLen1 0#usize (WfNodeArena.empty _ _ hwfTy1' nodes0 roots0) 0#u32
    cases resNd with
    | Err _ => exact False.elim (hspecNd.1 ⟨by change 0 < tyLen1.val; omega, Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_le _⟩)
    | Ok _ =>
      obtain ⟨ha0, hnl1, src1, tgt1, den1, _, ⟨h0lt, hnd0⟩, _, _, _, _, hden0, hwfNd1⟩ := hspecNd
      have hnl1v : nodeLen1.val = 1 := by simpa using hnl1
      have hroot0 : (0#u32).val < nodeLen1.val := by change 0 < nodeLen1.val; omega
      let r0 : Fin nodeLen1.val := ⟨(0#u32).val, hroot0⟩
      have hpay : PayloadsWf tyDen1 nodes1 nodeLen1.val src1 tgt1 den1 emp emp := by
        refine ⟨fun i hi _ hop _ => ?_, fun i hi _ _ _ _ hop _ => ?_⟩
        · have heq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0lt := by congr 1; change i.val = 0; omega
          rw [heq, hnd0] at hop; have := congrArg UScalar.val hop; rw [op_iden_val, op_witness_val] at this; omega
        · have heq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0lt := by congr 1; change i.val = 0; omega
          rw [heq, hnd0] at hop; have := congrArg UScalar.val hop; rw [op_iden_val, op_word_val] at this; omega
      have hA : tyDen1 (src1 r0) = .unit := hall _; have hB : tyDen1 (tgt1 r0) = .unit := hall _
      have hden_eq : den1 r0 = castTerm hA.symm hB.symm .iden := eq_of_heq <|
        (show HEq (den1 r0) (.iden : Simplicity.Term (fun _ _ => PEmpty) _ _) from hden0).trans
          ((show ∀ {T : Simplicity.Ty} (h : T = .unit), HEq (.iden : Simplicity.Term (fun _ _ => PEmpty) T T)
              (.iden : Simplicity.Term (fun _ _ => PEmpty) .unit .unit) from fun h => by subst h; rfl) (hall _)
            |>.trans (castTerm_heq hA.symm hB.symm .iden).symm)
      let aIn : (tyDen1 (src1 r0)).Sem := hA.symm ▸ ()
      obtain ⟨res, c', rf', wf', cs', hexec, hm⟩ := exec_into_refines_eval (CoreJetCompatible.empty ()) hwfNd1 hpay
        0#u32 hroot0 emp rf0 rf0 cs0 1#u32 aIn
        (fun _ hk => by have : (Simplicity.BitMachine.encode aIn).length = 0 := (Simplicity.BitMachine.encode_length aIn).trans (by rw [hA]; rfl); omega)
        (by rw [hden_eq, totalCells_castTerm]; simp [Simplicity.StaticAnalysis.totalCells, Simplicity.StaticAnalysis.extraCells, Simplicity.Ty.bitSize])
        (by rw [hden_eq, totalFrames_castTerm]; simp [Simplicity.StaticAnalysis.totalFrames, Simplicity.StaticAnalysis.ioExtraFrames, Simplicity.StaticAnalysis.extraFrames, rf0, Slice.length, u32_max_eq])
        (by rw [hden_eq, maxStack_castTerm]; simp [maxStack, cs0, Slice.length, u32_max_eq])
        (by rw [hden_eq, execSteps_castTerm]; simp [execSteps])
      have hev : ∃ b, Simplicity.eval (Simplicity.JetSem.empty (Env := Unit)) () (den1 r0) aIn = some b := by
        rw [hden_eq]; exact ⟨_, (show ∀ {A B : Simplicity.Ty} (hA : .unit = A) (hB : .unit = B) (x : A.Sem),
          Simplicity.eval (Simplicity.JetSem.empty (Env := Unit)) () (castTerm hA hB .iden) x = some (hB ▸ (hA ▸ x)) from
          fun hA hB x => by subst hA; subst hB; rfl) hA.symm hB.symm aIn⟩
      obtain ⟨_, hbe⟩ := hev; rw [hbe] at hm
      obtain ⟨out, rfl, hs, hc, he, hp, _⟩ := hm
      have hout : out = { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 } := by
        cases out; dsimp only at hs hc he hp
        have h1 : _ = 0#u32 := (u32_eq_iff _ _).mpr (by rw [hs, hall]; rfl)
        have h2 : _ = 0#u32 := (u32_eq_iff _ _).mpr (by rw [hc, hall, hall]; rfl)
        have h3 : _ = 0#u32 := (u32_eq_iff _ _).mpr (by rw [he, hall, hall]; rfl)
        subst h1 h2 h3 hp; rfl
      rw [hout] at hexec
      exact ⟨tys1, tyLen1, nodes1, roots1, nodeLen1, emp, emp, emp, rf0, rf0, cs0, c', rf', wf', cs', hexec⟩

theorem exec_into_refines_eval_coreJet_nonvacuous :
    ∃ (tys : Slice types.TyEntry) (ty_len : Std.Usize)
      (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
      (witness_bits word_bits cells_ok cells_fail : Slice Std.U8)
      (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
      (cells1 cells2 : Slice Std.U8) (rf1 rf2 wf1 wf2 : Slice bit_machine.Frame)
      (cs1 cs2 : Slice bit_machine.CallStep) (e : bit_machine.ExecError),
      bit_machine.exec_into tys ty_len nodes roots node_len 0#u32 witness_bits word_bits
        cells_ok rf wf cs 8#u32 =
        ok (core.result.Result.Ok
          { start := 1#u32, cursor := 1#u32, «end» := 1#u32, _pad := 0#u32 },
          cells1, rf1, wf1, cs1) ∧
      bit_machine.exec_into tys ty_len nodes roots node_len 0#u32 witness_bits word_bits
        cells_fail rf wf cs 8#u32 =
        ok (core.result.Result.Err e, cells2, rf2, wf2, cs2) ∧
      (e = bit_machine.ExecError.AssertFailed ∨ e = bit_machine.ExecError.FailNode ∨
        e = bit_machine.ExecError.JetFailed) := by
  have h2 := usize_small_le_max (n := 2) (by decide)
  let dTy : types.TyEntry := { tag := 0#u32, left := 0#u32, right := 0#u32, bit_width := 0#u32 }
  let dB32 : Array Std.U8 32#usize := ⟨List.replicate 32 0#u8, by simp⟩
  let dNd : node.Node := { op := 0#u32, left := 0#u32, right := 0#u32, src_ty := 0#u32, tgt_ty := 0#u32, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
  let dRt : node.NodeRoots := { cmr := dB32, imr := dB32, ihr := dB32, amr := dB32 }
  let dFr : bit_machine.Frame := { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 }
  let dSt : bit_machine.CallStep := { tag := 0#u32, arg := 0#u32 }
  let dBd : analysis.NodeBounds := { cost := 0#u32, extra_cells := 0#u32, extra_frames := 0#u32, max_stack := 0#u32 }
  let tys0 : Slice types.TyEntry := ⟨[dTy, dTy], by show 2 ≤ Usize.max; omega⟩
  let tmrs0 : Slice (Array Std.U8 32#usize) := ⟨[dB32, dB32], by show 2 ≤ Usize.max; omega⟩
  let nodes0 : Slice node.Node := ⟨[dNd], by show 1 ≤ Usize.max; omega⟩
  let roots0 : Slice node.NodeRoots := ⟨[dRt], by show 1 ≤ Usize.max; omega⟩
  let bounds0 : Slice analysis.NodeBounds := ⟨[dBd], by show 1 ≤ Usize.max; omega⟩
  let emp : Slice Std.U8 := ⟨[], Nat.zero_le _⟩
  let cellsOk : Slice Std.U8 := ⟨[0x80#u8], by show 1 ≤ Usize.max; omega⟩
  let cellsFail : Slice Std.U8 := ⟨[0x00#u8], by show 1 ≤ Usize.max; omega⟩
  let rf0 : Slice bit_machine.Frame := ⟨[dFr, dFr], by show 2 ≤ Usize.max; omega⟩
  let cs0 : Slice bit_machine.CallStep := ⟨[dSt], by show 1 ≤ Usize.max; omega⟩
  obtain ⟨resTy1, tys1, tmrs1, tyLen1, _, ht1l, htm1l, hs1⟩ :=
    ty_push_unit_refines tys0 tmrs0 0#usize Fin.elim0 (WfTyArena.empty tys0 tmrs0)
  cases resTy1 with
  | Err _ => exact False.elim (hs1.2.1 ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_le _⟩)
  | Ok _ =>
    obtain ⟨hty1, _, _, _, _, _, hwf1⟩ := hs1; have hty1v : tyLen1.val = 1 := by simpa using hty1
    obtain ⟨td1, hwf1', htd1⟩ : ∃ td : Fin tyLen1.val → Simplicity.Ty, WfTyArena tys1 tmrs1 tyLen1.val td ∧ ∀ i, td i = .unit :=
      ⟨_, hwf1, fun _ => by simp [extendDenote]⟩
    obtain ⟨resTy2, tys2, tmrs2, tyLen2, _, _, _, hs2⟩ := ty_push_sum_refines tys1 tmrs1 tyLen1 td1 hwf1' 0#u32 0#u32
    cases resTy2 with
    | Err _ =>
      exact False.elim (hs2.1 ⟨by change 0 < tyLen1.val; omega, by change 0 < tyLen1.val; omega,
        by rw [htd1]; show (Simplicity.Ty.sum .unit .unit).bitSize ≤ types.MAX_CELLS.val; unfold types.MAX_CELLS; decide,
        by rw [ht1l]; show tyLen1.val < 2; omega, by rw [htm1l]; show tyLen1.val < 2; omega, by rw [u32_max_eq]; omega⟩)
    | Ok bit =>
      obtain ⟨_, _, hty2, hbit, _, _, _, _, _, htag, hwf2⟩ := hs2
      obtain rfl : bit = 1#u32 := UScalar.eq_of_val_eq (hbit.trans hty1v)
      have hty2v : tyLen2.val = 2 := by omega
      obtain ⟨td2, hwf2', htd2_0, htd2_1⟩ :
          ∃ td : Fin tyLen2.val → Simplicity.Ty, WfTyArena tys2 tmrs2 tyLen2.val td ∧
            (∀ h : (0#u32).val < tyLen2.val, td ⟨(0#u32).val, h⟩ = .unit) ∧
            (∀ h : (1#u32).val < tyLen2.val, td ⟨(1#u32).val, h⟩ = .word 0) :=
        ⟨_, hwf2, fun _ => by simp [extendDenote, hty1v, htd1],
          fun _ => by simp [extendDenote, hty1v, htd1, Simplicity.Ty.word, Simplicity.Ty.two]⟩
      obtain ⟨resNd, nodes1, roots1, nodeLen1, _, hsn⟩ :=
        node_push_core_jet_refines tyLen2 0#usize (WfNodeArena.empty Simplicity.CoreJet.jetRoot coreJetId hwf2' nodes0 roots0) 1#u32 0#u32 0#u32
      cases resNd with
      | Err _ =>
        have hu : (0#u32).val < tyLen2.val := by change 0 < tyLen2.val; omega
        obtain ⟨h, ht, hl, hr⟩ := htag hwf2'.len_le_tys
        have hu' := wfTy_tag_of_unit hwf2' _ (htd2_0 hu)
        exact False.elim (hsn.1 ⟨⟨by decide, .Word 0#u32, .Unit, verify_shapes.1, verify_shapes.2,
          ⟨h, ht, by simp only [hl, hr]; exact ⟨hu, hu, hu', hu'⟩⟩, ⟨hu, htd2_0 hu⟩⟩,
          Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_le _⟩)
      | Ok _ =>
        obtain ⟨hsrc1, htgt0, j, hj, _, hnl1, src1, tgt1, den1, _, ⟨h0lt, hnd0⟩, _, _, hsi, hti, hden0, hwfNd1⟩ := hsn
        have hnl1v : nodeLen1.val = 1 := by simpa using hnl1
        have hroot0 : (0#u32).val < nodeLen1.val := by change 0 < nodeLen1.val; omega
        let r0 : Fin nodeLen1.val := ⟨(0#u32).val, hroot0⟩
        have hsrc_r0 : td2 (src1 r0) = .word 0 := (congrArg td2 hsi).trans (htd2_1 hsrc1)
        have htgt_r0 : td2 (tgt1 r0) = .unit := (congrArg td2 hti).trans (htd2_0 htgt0)
        have hden_eq : den1 r0 = castTerm hsrc_r0.symm htgt_r0.symm (.jet Simplicity.CoreJet.verify) := by
          have hv : ∀ {A B} (j : Simplicity.CoreJet A B), j.id = 0 →
              HEq (.jet j : Simplicity.Term Simplicity.CoreJet A B) (.jet Simplicity.CoreJet.verify : Simplicity.Term Simplicity.CoreJet _ _) := by
            intro A B j; cases j with
            | scalar op => exact fun h => ((Simplicity.CoreJet.scalarId_bounds op).1.ne' h).elim
            | window op => cases op <;> simp [Simplicity.CoreJet.windowId]
            | _ => simp
          exact eq_of_heq (hden0.trans ((hv j hj).trans (castTerm_heq _ _ _).symm))
        have hpay : PayloadsWf td2 nodes1 nodeLen1.val src1 tgt1 den1 emp emp := by
          refine ⟨fun i hi _ hop _ => ?_, fun i hi _ _ _ _ hop _ => ?_⟩
          · have heq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0lt := by congr 1; change i.val = 0; omega
            rw [heq, hnd0] at hop; have := congrArg UScalar.val hop; rw [op_jet_val, op_witness_val] at this; omega
          · have heq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0lt := by congr 1; change i.val = 0; omega
            rw [heq, hnd0] at hop; have := congrArg UScalar.val hop; rw [op_jet_val, op_word_val] at this; omega
        have hfit : ∀ i : Fin nodeLen1.val, BoundsFitU32 (den1 i) := fun i => by
          obtain rfl : i = r0 := Fin.ext (by change i.val = 0; omega); rw [hden_eq]
          exact ⟨by rw [extraCells_castTerm]; simp [Simplicity.StaticAnalysis.extraCells],
            by rw [extraFrames_castTerm]; simp [Simplicity.StaticAnalysis.extraFrames],
            by rw [maxStack_castTerm]; simp [maxStack, u32_max_eq]⟩
        obtain ⟨bounds', hcomp, hbl', hbp⟩ := compute_bounds_into_ok_of_fit hwfNd1 coreJetCosts_wf bounds0 (by change nodeLen1.val ≤ 1; omega) hfit
        have hblt : (0#u32).val < bounds'.val.length := by have : bounds0.length = 1 := rfl; change _ < bounds'.length; omega
        set bRoot := bounds'.val[(0#u32).val]'hblt; have hbref := hbp r0
        obtain ⟨res_tc, htc_r, htc_s⟩ := total_cells_refines hwfNd1 r0 hbref
        have htcv : Simplicity.StaticAnalysis.totalCells (den1 r0) = 1 := by
          rw [hden_eq, totalCells_castTerm]; simp [Simplicity.StaticAnalysis.totalCells, Simplicity.StaticAnalysis.extraCells, Simplicity.Ty.word, Simplicity.Ty.two, Simplicity.Ty.bitSize]
        cases res_tc with
        | Err _ => exfalso; have := htc_s.2; rw [htcv, u32_max_eq] at this; omega
        | Ok tc =>
          obtain ⟨htc_v, _⟩ := htc_s
          obtain ⟨res_tf, htf_r, htf_s⟩ := total_frames_refines hbref
          have htfv : Simplicity.StaticAnalysis.totalFrames (den1 r0) = 2 := by
            rw [hden_eq, totalFrames_castTerm]; simp [Simplicity.StaticAnalysis.totalFrames, Simplicity.StaticAnalysis.ioExtraFrames, Simplicity.StaticAnalysis.extraFrames]
          cases res_tf with
          | Err _ => exfalso; have := htf_s.2; rw [htfv, u32_max_eq] at this; omega
          | Ok tf =>
            obtain ⟨htf_v, _⟩ := htf_s
            have hcv : bRoot.cost.val = 144 := by
              have hc := hbref.cost; rw [hden_eq, costBound_castTerm] at hc
              have hcb : Simplicity.StaticAnalysis.costBound Simplicity.CoreJet.jetCost (.jet Simplicity.CoreJet.verify) = 144 := by decide
              rw [hcb, u32_max_eq] at hc; exact hc
            have hmsv : bRoot.max_stack.val = 1 := by have hm := hbref.max_stack; rw [hden_eq, maxStack_castTerm] at hm; exact hm
            have hev_cast : ∀ {A B : Simplicity.Ty} (hA : Simplicity.Ty.word 0 = A) (hB : Simplicity.Ty.unit = B) (x : (Simplicity.Ty.word 0).Sem),
                Simplicity.eval Simplicity.CoreJet.jetSem () (castTerm hA hB (.jet Simplicity.CoreJet.verify)) (cast (congrArg Simplicity.Ty.Sem hA) x) =
                (Simplicity.CoreJet.verify.eval x).map (fun y => cast (congrArg Simplicity.Ty.Sem hB) y) := by
              intro A B hA hB x; subst hA; subst hB; simp [castTerm, Simplicity.CoreJet.jetSem, cast_eq]; rfl
            have hcm_bit : ∀ (buf : Slice Std.U8) (b : Bool) (v : (Simplicity.Ty.word 0).Sem),
                Simplicity.BitMachine.encode v = [some b] → bitAt buf 0 = b →
                ∀ {A : Simplicity.Ty} (hA : Simplicity.Ty.word 0 = A),
                  CellsMatch buf 0 (Simplicity.BitMachine.encode (A := A) (cast (congrArg Simplicity.Ty.Sem hA) v)) := by
              intro buf b v he hb A hA; subst hA; simp only [cast_eq, he]; exact CellsMatch.singleton buf 0 b hb
            obtain ⟨res1, c1, rf1, wf1, cs1, hex1, hm1⟩ := exec_into_with_computed_bounds_of_cost CoreJetCompatible.coreJet hwfNd1 hpay
              0#u32 hroot0 (Array.to_slice jets.catalog.CORE_JET_COSTS) coreJetCosts_wf bounds0 bounds' (by change nodeLen1.val ≤ 1; omega)
              hcomp bRoot (List.getElem?_eq_getElem hblt) tc tf htc_r htf_r cellsOk rf0 rf0 cs0 8#u32
              (cast (congrArg Simplicity.Ty.Sem hsrc_r0.symm) (Sum.inr () : (Simplicity.Ty.word 0).Sem))
              (hcm_bit cellsOk true (Sum.inr ()) rfl (by simp only [bitAt, dif_pos (show 0 / 8 < cellsOk.length from Nat.zero_lt_succ _)]; show (0x80#u8).bv.getLsbD 7 = true; decide) hsrc_r0.symm)
              (by change tc.val ≤ 8 * 1; omega) (by change tf.val ≤ min 2 2; omega)
              (by change bRoot.max_stack.val ≤ 1; omega) (by rw [hcv, u32_max_eq]; omega) (by rw [hcv]; decide)
            rw [hden_eq, hev_cast] at hm1; dsimp only [Simplicity.CoreJet.eval, Option.map] at hm1
            obtain ⟨out, rfl, hs, hc, he, hp, _⟩ := hm1
            have hout : out = { start := 1#u32, cursor := 1#u32, «end» := 1#u32, _pad := 0#u32 } := by
              cases out; dsimp only at hs hc he hp
              have h1 : _ = 1#u32 := (u32_eq_iff _ _).mpr (by rw [hs, hsrc_r0]; decide)
              have h2 : _ = 1#u32 := (u32_eq_iff _ _).mpr (by rw [hc, hsrc_r0, htgt_r0]; decide)
              have h3 : _ = 1#u32 := (u32_eq_iff _ _).mpr (by rw [he, hsrc_r0, htgt_r0]; decide)
              subst h1 h2 h3 hp; rfl
            rw [hout] at hex1
            obtain ⟨res2, c2, rf2, wf2, cs2, hex2, hm2⟩ := exec_into_with_computed_bounds_of_cost CoreJetCompatible.coreJet hwfNd1 hpay
              0#u32 hroot0 (Array.to_slice jets.catalog.CORE_JET_COSTS) coreJetCosts_wf bounds0 bounds' (by change nodeLen1.val ≤ 1; omega)
              hcomp bRoot (List.getElem?_eq_getElem hblt) tc tf htc_r htf_r cellsFail rf0 rf0 cs0 8#u32
              (cast (congrArg Simplicity.Ty.Sem hsrc_r0.symm) (Sum.inl () : (Simplicity.Ty.word 0).Sem))
              (hcm_bit cellsFail false (Sum.inl ()) rfl (by simp only [bitAt, dif_pos (show 0 / 8 < cellsFail.length from Nat.zero_lt_succ _)]; show (0x00#u8).bv.getLsbD 7 = false; decide) hsrc_r0.symm)
              (by change tc.val ≤ 8 * 1; omega) (by change tf.val ≤ min 2 2; omega)
              (by change bRoot.max_stack.val ≤ 1; omega) (by rw [hcv, u32_max_eq]; omega) (by rw [hcv]; decide)
            rw [hden_eq, hev_cast] at hm2; dsimp only [Simplicity.CoreJet.eval, Option.map] at hm2
            rcases hm2 with rfl | rfl | rfl <;>
              exact ⟨tys2, tyLen2, nodes1, roots1, nodeLen1, emp, emp, cellsOk, cellsFail, rf0, rf0, cs0,
                c1, c2, rf1, rf2, wf1, wf2, cs1, cs2, _, hex1, hex2, by simp⟩

end SimplicityCore.Verification.BitMachine
