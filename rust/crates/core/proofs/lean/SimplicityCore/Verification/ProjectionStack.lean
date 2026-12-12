import SimplicityCore.Verification.Prune
import SimplicityCore.Verification.CodecOrder

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open simplicity_core

namespace SimplicityCore.Verification.Projection

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

abbrev Stack := Slice Std.U32
abbrev Arena := Slice types.TyEntry

def Frame (k : Nat) (s t : Stack) := ∀ i, i < k → s.val[i]? = t.val[i]?

variable {s t : Stack} {k : Nat}

theorem Frame.set {j : Std.Usize} {x : Std.U32} (h : Frame k s t) (hj : k ≤ j.val) :
    Frame k s (t.set j x) := by
  intro i hi
  rw [Slice.set_val_eq,List.getElem?_set_ne (show j.val ≠ i by omega),h i hi]

private theorem cast64 (platform : UScalarTy.Usize.numBits = 64) (z : Std.U64) :
    (UScalar.cast .Usize z).val = z.val := by
  rw [UScalar.cast_val_eq,platform]; exact Nat.mod_eq_of_lt z.hBounds

private theorem bitmap {base : Std.U32} {stop : Std.U64} (platform : UScalarTy.Usize.numBits = 64)
    (limit : base.val ≤ stop.val) (bound : stop.val < 2^34)
    (v z : Std.U64) (h : z.val = v.val >>> 5) :
    base.val ≤ (UScalar.cast .Usize (⟨stop.bv+z.bv⟩ : Std.U64)).val := by
  rw [cast64 platform]
  change base.val ≤ (stop.bv+z.bv).toNat
  rw [BitVec.toNat_add,UScalar.bv_toNat,UScalar.bv_toNat,h,Nat.shiftRight_eq_div_pow]
  have hv : v.val < 2^64 := v.hBounds
  change base.val ≤ (stop.val + v.val / 2^5) % 2^64
  omega

private theorem rows {base u : Std.U32} {old : Arena}
    (space : base.val + 2*old.length < 2^32)
    (h : (UScalar.cast .Usize u).val < old.length) :
    let a : Std.U32 := ⟨base.bv + (u.bv * (2#u32).bv)⟩
    base.val ≤ (UScalar.cast .Usize a).val ∧
      base.val ≤ (UScalar.cast .Usize (⟨a.bv + (1#u32).bv⟩ : Std.U32)).val := by
  rw [U32.cast_Usize_val_eq] at h
  dsimp only
  rw [U32.cast_Usize_val_eq,U32.cast_Usize_val_eq]
  change base.val ≤ (base.bv + (u.bv * 2#32)).toNat ∧
    base.val ≤ ((base.bv + (u.bv * 2#32)) + 1#32).toNat
  simp only [BitVec.toNat_add,BitVec.toNat_mul,UScalar.bv_toNat,BitVec.toNat_ofNat]
  omega

private theorem clear (base : Std.U32) (stack : Stack) (left : Std.U64)
    (platform : UScalarTy.Usize.numBits = 64) :
    prune.empty_shape_loop0 stack base left ⦃ fun s => Frame base.val stack s ⦄ := by
  unfold prune.empty_shape_loop0
  apply loop.spec_decr_nat (measure := fun (_,n) => n.val)
    (inv := fun (o,_) => Frame base.val stack o)
  · rintro ⟨o,n⟩ p
    unfold prune.empty_shape_loop0.body
    dsimp only
    wire_steps
    subst_vars
    refine ⟨Frame.set p ?_,by omega⟩
    rw [cast64 platform]
    have h : (UScalar.cast .U64 base).val < n.val := by assumption
    rw [U32.cast_U64_val_eq] at h
    omega
  · exact fun _ _ => rfl

private theorem visit (old new : Arena) (stack : Stack) (base : Std.U32)
    (columns stop : Std.U64) (dense : Bool) (a b parent : Std.U32) (steps : Std.U64)
    (platform : UScalarTy.Usize.numBits = 64)
    (space : base.val + 2*old.length < 2^32)
    (limit : base.val ≤ stop.val) (bound : stop.val < 2^34) :
    prune.empty_shape_loop1 old new stack base columns stop dense a b parent steps
      ⦃ fun (r,s) => r = .Ok () → Frame base.val stack s ⦄ := by
  unfold prune.empty_shape_loop1
  apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,n) => n.val)
    (inv := fun (o,_,_,_,_,_) => Frame base.val stack o)
  · rintro ⟨o,d,u,v,r,n⟩ p
    unfold prune.empty_shape_loop1.body
    dsimp only
    wire_steps
    all_goals
      have pr := rows (base := base) (u := u) space (by assumption)
      try have pm := bitmap platform limit bound _ _ (by assumption)
      subst_vars
      repeat' first | assumption | exact pr.1 | exact pr.2 | apply Frame.set | apply And.intro | (intro) | omega
  · exact fun _ _ => rfl

theorem empty_frame {old new : Arena} {start target base : Std.U32}
    (platform : UScalarTy.Usize.numBits = 64)
    (space : base.val + 2*old.length < 2^32)
    (run : prune.empty_shape old start new target s base = ok (.Ok (),t)) :
    Frame base.val s t := by
  have leaf : prune.LEAF = ok 2147483648#u32 := by unfold prune.LEAF; rfl
  simp only [prune.empty_shape,leaf,bind_tc_ok,lift,slice_len_ok,u64_wrap_mul,u64_wrap_add,
    inc32,u64_shr_ok _ 5#u32 (by decide)] at run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  obtain ⟨⟨d,l⟩,_,run⟩ := bind_success run
  obtain ⟨u,ec,run⟩ := bind_success run
  obtain ⟨w,ec',hc⟩ := WP.spec_imp_exists (clear base s l platform)
  rw [ec,ok.injEq] at ec'
  subst w
  let x := UScalar.cast .U64 (u32 (start.val+1))
  let z : Std.U64 := ⟨(UScalar.cast .U64 base).bv + ((2#u64).bv*x.bv)⟩
  have lim : base.val ≤ z.val ∧ z.val < 2^34 := by
    have h : x.val < 2^32 := by unfold x; rw [U32.cast_U64_val_eq]; exact UScalar.hBounds _
    have hb : base.val < 2^32 := base.hBounds
    change base.val ≤ ((UScalar.cast .U64 base).bv + (2#64*x.bv)).toNat ∧
      ((UScalar.cast .U64 base).bv + (2#64*x.bv)).toNat < 2^34
    simp only [BitVec.toNat_add,BitVec.toNat_mul,UScalar.bv_toNat,U32.cast_U64_val_eq]
    change base.val ≤ (base.val + (2*x.val)%2^64)%2^64 ∧
      (base.val + (2*x.val)%2^64)%2^64 < 2^34
    omega
  suffices ∀ cols fuel, prune.empty_shape_loop1 old new u base cols z d start target prune.NONE fuel =
      ok (.Ok (),t) → Frame base.val s t from this _ _ run
  intro cols fuel hv
  obtain ⟨w,er,h⟩ := WP.spec_imp_exists (visit old new u base cols z d start target prune.NONE fuel
    platform space lim.1 lim.2)
  rw [hv,ok.injEq] at er
  subst w
  exact fun i hi => (hc i hi).trans (h rfl i hi)

end SimplicityCore.Verification.Projection
