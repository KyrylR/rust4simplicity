/- Binary type keys, independent of cached widths and roots. -/
import SimplicityCore.Verification.Infer
import SimplicityCore.Verification.CodecValue

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Types
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section
structure Key where
  tag : Std.U32
  left : Std.U32
  right : Std.U32

def key (e : types.TyEntry) : Key := ⟨e.tag,e.left,e.right⟩

def CanonicalKeys (tys : Slice types.TyEntry) (len : Nat) :=
  ∀ i j : Fin len, ∀ (hi : i.val < tys.length) (hj : j.val < tys.length),
    let a := tys.val[i.val]'hi
    let b := tys.val[j.val]'hj
    a.tag = b.tag → (a.tag = types.TY_UNIT ∨ key a = key b) → i = j

/-- Structural keys suffice for semantic uniqueness. This uses no
collision-freedom assumption on the stored type Merkle roots. -/
theorem tyDenote_injective {tys : Slice types.TyEntry} {tmrs : Slice Digest}
    {len : Nat} {tyDenote : Fin len → Simplicity.Ty}
    (wf : WfTyArena tys tmrs len tyDenote) (uniq : CanonicalKeys tys len) :
    Function.Injective tyDenote := by
  suffices ∀ t i j, tyDenote i = t → tyDenote j = t → i = j from
    fun i j h => this _ i j h rfl
  intro t
  induction t with
  | unit =>
    intro i j hi hj
    have h (k : Fin len) (hk : tyDenote k = .unit) :
        (tys.val[k.val]'(k.isLt.trans_le wf.len_le_tys)).tag = types.TY_UNIT := by
      rcases (wf.entry_wf k).2.2.2 with ⟨h,_⟩|⟨_,_,_,h⟩|⟨_,_,_,h⟩
      · exact h
      all_goals rw [hk] at h; contradiction
    exact uniq i j _ _ ((h i hi).trans (h j hj).symm) (.inl (h i hi))
  | sum _ _ il ir | prod _ _ il ir =>
    intro i j hi hj
    have a := (wf.entry_wf i).2.2.2
    have b := (wf.entry_wf j).2.2.2
    rw [hi] at a
    rw [hj] at b
    simp only [Simplicity.Ty.sum.injEq,Simplicity.Ty.prod.injEq,reduceCtorEq,and_false,
      exists_false,or_false,false_or] at a b
    obtain ⟨_,_,hta,hl,hr⟩ := a
    obtain ⟨_,_,htb,hl',hr'⟩ := b
    have l := congrArg Fin.val (il _ _ hl.symm hl'.symm)
    have r := congrArg Fin.val (ir _ _ hr.symm hr'.symm)
    have ht := hta.trans htb.symm
    exact uniq i j _ _ ht (.inr (by
      simp only [key,Key.mk.injEq]; exact ⟨ht,UScalar.eq_of_val_eq l,UScalar.eq_of_val_eq r⟩))

end

section
/- The Patricia tree branches at the highest differing key bit.
Positions 0–31 are the right index, 32–63 the left, and 64 the tag. -/
namespace Key

def Binary (x : Key) := x.tag = types.TY_SUM ∨ x.tag = types.TY_PROD

def bit (x : Key) (k : Nat) : Bool :=
  if k = 64 then x.tag.val.testBit 0 else
  if k ≥ 32 then x.left.val.testBit (k%32) else x.right.val.testBit k

def Split (x y : Key) (k : Nat) : Prop :=
  k ≤ 64 ∧ x.bit k ≠ y.bit k ∧ ∀ j, k < j → j ≤ 64 → x.bit j = y.bit j

variable {x y : Key} {a b : Std.U32}

private theorem xor_high (h : a ≠ b) :
    let k := (a ^^^ b).val.log2
    k < 32 ∧ a.val.testBit k ≠ b.val.testBit k ∧
      ∀ j, k < j → a.val.testBit j = b.val.testBit j := by
  have hz : (a ^^^ b).val ≠ 0 := by
    rw [UScalar.val_xor]
    intro he
    apply h
    apply UScalar.eq_of_val_eq
    have hh := congrArg (fun x => x ^^^ b.val) he
    simpa [Nat.xor_assoc] using hh
  refine ⟨(Nat.log2_lt hz).2 (a ^^^ b).hBounds,?_,?_⟩
  · have hh := Nat.testBit_log2 hz
    rw [UScalar.val_xor,Nat.testBit_xor] at hh
    rw [UScalar.val_xor]
    exact fun he => by simp [he] at hh
  · intro j hj
    have hh := Nat.testBit_eq_false_of_lt ((Nat.log2_lt hz).mp hj)
    rw [UScalar.val_xor,Nat.testBit_xor] at hh
    cases h : a.val.testBit j <;> cases h' : b.val.testBit j <;> simp_all

theorem tag_split (hx : x.Binary) (hy : y.Binary) (he : x.tag ≠ y.tag) : Split x y 64 := by
  refine ⟨le_rfl,?_,by intros; omega⟩
  rcases hx with ha|ha <;> rcases hy with hb|hb <;>
    simp only [bit,ha,hb,types.TY_SUM,types.TY_PROD,↓reduceIte] at he ⊢ <;> first | contradiction | decide

theorem left_split (ht : x.tag = y.tag) (he : x.left ≠ y.left) :
    Split x y (32+(x.left ^^^ y.left).val.log2) := by
  obtain ⟨hk,hd,hi⟩ := xor_high he
  let k := (x.left ^^^ y.left).val.log2
  refine ⟨by omega,?_,fun j hj hm => ?_⟩
  · change x.bit (32+k) ≠ y.bit (32+k)
    simpa only [bit,if_neg (show 32+k ≠ 64 by unfold k; omega),if_pos (Nat.le_add_right 32 k),
      show (32+k)%32 = k by unfold k; omega] using hd
  · unfold bit; split
    · rw [ht]
    · rw [if_pos (by omega),if_pos (by omega)]; exact hi _ (by omega)

theorem right_split (ht : x.tag = y.tag) (hl : x.left = y.left) (he : x.right ≠ y.right) :
    Split x y (x.right ^^^ y.right).val.log2 := by
  obtain ⟨hk,hd,hi⟩ := xor_high he
  refine ⟨by omega,?_,fun j hj _ => ?_⟩
  · unfold bit; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]; exact hd
  · unfold bit; rw [hl,ht]; split_ifs <;> first | rfl | exact hi _ hj

private theorem low (n : Std.U32) : (n &&& 1#u32 = 0#u32) ↔ n.val.testBit 0 = false := by
  rw [u32_eq_iff,UScalar.val_and,Nat.testBit_eq_decide_div_mod_eq]
  change (n.val &&& 1 = 0) ↔ decide (n.val / 1 % 2 = 1) = false
  rw [Nat.and_one_is_mod,Nat.div_one,decide_eq_false_iff_not]; omega

theorem lookup_bit (x : Key) (k : Std.U32) :
    ∃ v, infer.key_bit x.tag x.left x.right k = ok v ∧ (v = 0#u32 ↔ x.bit k.val = false) := by
  have he : k = 64#u32 ↔ k.val = 64 := u32_eq_iff _ _
  have hb : k ≥ 32#u32 ↔ k.val ≥ 32 := Iff.rfl
  have hm : (k &&& 31#u32).val = k.val % 32 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  simp only [infer.key_bit,bit,he,hb,lift,bind_tc_ok,
    u32_shr_ok _ (k &&& 31#u32) (by omega)]
  split
  · exact ⟨_,rfl,low _⟩
  split
  all_goals
    refine ⟨_,rfl,?_⟩
    rw [low]
    change ((_ : Std.U32).bv >>> (k &&& 31#u32).val).toNat.testBit 0 = false ↔ _
    rw [BitVec.toNat_ushiftRight,UScalar.bv_toNat,Nat.testBit_shiftRight,hm,Nat.add_zero]
  · rw [Nat.mod_eq_of_lt (by omega)]

end Key

end

end SimplicityCore.Verification.Infer
