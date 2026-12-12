/- Decoded word spans fit both the input bytes and the machine's 32-bit offsets. -/
import SimplicityCore.Verification.CodecWord

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Jets
open Simplicity.Codec
open simplicity_core

namespace SimplicityCore.Verification.Codec

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Wire := Slice codec.WireNode

def record (n : codec.WireNode) : WireNode := ⟨n.tag.val,n.left.val,n.right.val⟩

def WordSpan (program : Bytes) (n : codec.WireNode) : Prop :=
  n.tag = codec.WORD → n.right.val < 32 ∧
    n.left.val + 2^n.right.val ≤ 8 * program.length ∧ n.left.val + 2^n.right.val ≤ U32.max

theorem bind_success {α β : Type} {m : RustM α} {k : α → RustM β} {y : β}
    (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases m with
  | ok x => exact ⟨x,rfl,h⟩
  | fail | div => cases h

def WordSpans (program : Bytes) (wire : Slice codec.WireNode) (count : Nat) :=
  ∀ i (hi : i < wire.length), i < count → WordSpan program (wire.val[i]'hi)

variable {d : Bytes} {r r' : codec.BitReader} {n : Std.U32}

theorem fail_error {e : codec.CodecError} (he : codec.BitReader.fail r e = ok r') :
    r'.error ≠ .None := by
  unfold codec.BitReader.fail at he
  split at he
  · cases he; intro h; cases h
  · rename_i h; cases he; rw [h]; intro h; cases h

theorem reserve_sound {b : Bool}
    (he : codec.BitReader.reserve r n d = ok (b,r')) (hr : r'.error = .None) :
    b = true ∧ r' = r ∧ r.pos.val + n.val ≤ 8 * d.length ∧
    (⟨r.pos.bv + (UScalar.cast .U64 n).bv⟩ : Std.U64).val = r.pos.val + n.val := by
  let z : Std.U64 := ⟨r.pos.bv + (UScalar.cast .U64 n).bv⟩
  simp only [codec.BitReader.reserve,lift,u64_wrap_add,bind_tc_ok,slice_len_ok] at he
  obtain ⟨rr,hx,hy⟩ := bind_success he
  split at hy <;> cases hy
  case h_2.refl => rename_i hbad; rw [hr] at hbad; cases hbad
  split at hx
  · exact (fail_error hx hr).elim
  rename_i hle
  obtain ⟨f,hf,hf'⟩ := bind_success hx
  cases f
  · exact (fail_error hf' hr).elim
  cases hf'
  have hv : z.val = r.pos.val + n.val := by
    change ¬ z.val < r.pos.val at hle
    have hm : z.val = (r.pos.val + n.val) % 2^64 := by
      change (r.pos.bv + (UScalar.cast .U64 n).bv).toNat = _
      rw [BitVec.toNat_add,UScalar.bv_toNat,UScalar.bv_toNat,U32.cast_U64_val_eq]
    rw [hm] at hle ⊢
    have : r.pos.val < 2^64 := r.pos.hBounds
    have : n.val < 2^32 := n.hBounds
    omega
  have hfit := fits_iff.mp hf
  rw [Slice.len_val] at hfit
  exact ⟨rfl,rfl,hv ▸ hfit,hv⟩

theorem decode_record_span {mode network i hidden used node hidden' used'}
    (he : codec.decode_record r d mode (.Core network) i hidden used =
      ok (.Ok node,r',hidden',used')) : WordSpan d node := by
  intro htag
  obtain ⟨⟨tag,r1⟩,ht,_⟩ := WP.spec_imp_exists (read_tag_total r d)
  simp only [codec.decode_record,codec.decode_jet,ht,bind_tc_ok,Std.uncurry,
    show 0#u32 ≤ tag from Nat.zero_le _,↓reduceIte] at he
  split at he
  · rename_i h
    obtain ⟨_,_,he⟩ := bind_success he
    obtain ⟨⟨_,_⟩,_,he⟩ := bind_success he
    dsimp only [Std.uncurry] at he
    split at he <;> cases he
    change tag = codec.WORD at htag
    rw [htag] at h
    exact absurd h (by unfold codec.WORD; decide)
  split at he
  case h_3 =>
    simp only [if_neg (show (16#u32) ≠ codec.FAIL by unfold codec.FAIL; decide)] at he
    obtain ⟨⟨r2,right,width⟩,hw,he⟩ := bind_success he
    obtain ⟨⟨b,r3⟩,hres,he⟩ := bind_success he
    obtain ⟨⟨r4,left⟩,hpos,he⟩ := bind_success he
    dsimp only [Std.uncurry] at he
    split at he <;> cases he
    have herr : r'.error = .None := by assumption
    cases b
    · cases hpos
      exact (Bool.false_ne_true (reserve_sound hres herr).1).elim
    simp only [↓reduceIte,bind_tc_ok,u64_wrap_add,lift] at hpos
    obtain ⟨rr,hend,hpos⟩ := bind_success hpos
    cases hpos
    split at hend
    · exact (fail_error hend herr).elim
    rename_i hoff
    cases hend
    obtain ⟨_,rfl,hfit,hval⟩ := reserve_sound hres herr
    obtain ⟨⟨x,rr⟩,_,hw⟩ := bind_success hw
    obtain ⟨z,_,hw⟩ := bind_success hw
    obtain ⟨v,hv,hw⟩ := bind_success hw
    simp only [lift,bind_tc_ok] at hw
    obtain ⟨_,hwidth,hw⟩ := bind_success hw
    cases hw
    split at hv
    · exact (fail_error hv herr).elim
    rename_i hz
    have hr : right.val < 32 := Nat.lt_of_not_ge hz
    rw [and31 hr,pow32 hr,ok.injEq] at hwidth
    rw [gt_iff_lt,UScalar.lt_equiv,U32.cast_U64_val_eq,u32_max_val,hval] at hoff
    rw [← hwidth,val32 (Nat.pow_lt_pow_right (by decide) hr)] at hfit hoff
    have hc : (UScalar.cast .U32 r3.pos).val = r3.pos.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt ((Nat.le_add_right _ _).trans
        (Nat.le_of_not_lt hoff)) (by decide))
    dsimp only
    rw [hc,u32_max_eq]
    exact ⟨hr,hfit,by omega⟩
  all_goals
    repeat' first
      | solve | cases he; exact absurd htag (by simp only [global_simps]; decide)
      | solve | cases he
      | solve | cases he; unfold codec.WORD at htag; exact absurd htag (by assumption)
      | dsimp only [Std.uncurry] at he
      | split at he
      | obtain ⟨_,_,he⟩ := bind_success he

end SimplicityCore.Verification.Codec
