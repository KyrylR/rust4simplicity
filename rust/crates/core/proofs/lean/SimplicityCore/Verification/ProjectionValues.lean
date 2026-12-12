import SimplicityCore.Spec.Prune
import SimplicityCore.Verification.ProjectionStack
import SimplicityCore.Verification.CodecValue

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open simplicity_core

namespace SimplicityCore.Verification.Projection

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

open Simplicity (Ty)
open Simplicity.Prune Simplicity.Codec
open SimplicityCore.Verification.Types

/-- Inference can replace any subtree by the unit type. -/
inductive Narrows : Ty → Ty → Prop where
  | erase : Narrows A .unit
  | prod : Narrows A C → Narrows B D → Narrows (.prod A B) (.prod C D)
  | sum : Narrows A C → Narrows B D → Narrows (.sum A B) (.sum C D)

theorem Narrows.empty {A B} (h : Narrows A B) (z : A.bitSize = 0) :
    ProjectValue A B [] [] := by
  induction h with
  | erase =>
    rename_i A
    have nonempty (t : Ty) : Nonempty t.Sem := by
      induction t with
      | unit => exact ⟨()⟩
      | sum _ _ i _ => exact ⟨.inl (Classical.choice i)⟩
      | prod _ _ i j => exact ⟨(Classical.choice i,Classical.choice j)⟩
    let v := Classical.choice (nonempty A)
    have hv := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ((compactEncode_length v).trans z.le))
    exact hv ▸ ProjectValue.erase v
  | sum => rw [Ty.bitSize] at z; omega
  | prod _ _ i j =>
    rw [Ty.bitSize] at z
    exact .prod (i (by omega)) (j (by omega))

/-- The two layouts remember only the type information used by projection. -/
structure Row (arr : Arena) (a : Std.U32) (A : Ty) (t : types.TyEntry) (tag : Std.U32) : Prop where
  inside : a.val < arr.length
  get : arr.val[a.val] = t
  kind : t.tag = tag
  width : t.bit_width.val = A.bitSize

inductive Layout (arr : Arena) : Std.U32 → Ty → Prop where
  | unit : Row arr a .unit t types.TY_UNIT → Layout arr a .unit
  | prod : Row arr a (.prod A B) t types.TY_PROD →
      t.left.val < a.val → t.right.val < a.val →
      Layout arr t.left A → Layout arr t.right B → Layout arr a (.prod A B)
  | sum : Row arr a (.sum A B) t types.TY_SUM →
      t.left.val < a.val → t.right.val < a.val →
      Layout arr t.left A → Layout arr t.right B → Layout arr a (.sum A B)

theorem layout {arr : Arena} {len : Nat} {τ : Fin len → Ty} {ms}
    (wf : WfTyArena arr ms len τ) {a : Std.U32} (ha : a.val < len) :
    Layout arr a (τ ⟨a.val,ha⟩) := by
  induction a using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf with
  | h a ih =>
    have hi := ha.trans_le wf.len_le_tys
    let t := arr.val[a.val]'hi
    obtain ⟨hw,_,_,cases⟩ := wf.entry_wf ⟨_,ha⟩
    change t.bit_width.val = (τ ⟨_,ha⟩).bitSize at hw
    rcases cases with ⟨tag,e⟩ | ⟨l,r,tag,e⟩ | ⟨l,r,tag,e⟩
    · rw [e] at hw ⊢; exact .unit (t := t) ⟨hi,rfl,tag,hw⟩
    · rw [e] at hw ⊢
      exact .sum (t := t) ⟨hi,rfl,tag,hw⟩ l r (ih _ l (l.trans ha)) (ih _ r (r.trans ha))
    · rw [e] at hw ⊢
      exact .prod (t := t) ⟨hi,rfl,tag,hw⟩ l r (ih _ l (l.trans ha)) (ih _ r (r.trans ha))

variable {old new : Arena} {a b : Std.U32} {A B C D : Ty}
  {s t : Stack} {k : Nat} {ts : List (Ty × Ty)} {xs ys : List Bool}

inductive Pending (old new : Arena) (s : Stack) : Nat → List (Ty × Ty) → Prop where
  | nil : Pending old new s 0 []
  | push {k : Nat} {ts : List (Ty × Ty)} {a b : Std.U32} {A B : Ty} : Pending old new s k ts → s.val[k]? = some a → s.val[k+1]? = some b →
      Layout old a A → Layout new b B → Narrows A B → k + 2*a.val ≤ 2*old.length →
      Pending old new s (k+2) ((A,B)::ts)

theorem Pending.frame (p : Pending old new s k ts) (g : Frame k s t) :
    Pending old new t k ts := by
  induction p with
  | nil => exact .nil
  | push _ h j l r n w ih =>
    exact .push (ih (fun i hi => g i (by omega))) ((g _ (by omega)).symm.trans h)
      ((g _ (by omega)).symm.trans j) l r n w

inductive Values : List (Ty × Ty) → List Bool → List Bool → Prop where
  | nil : Values [] [] []
  | cons {A B u v ts xs ys} : ProjectValue A B u v → Values ts xs ys → Values ((A,B)::ts) (u++xs) (v++ys)

theorem Values.prod (h : Values ((A,C)::(B,D)::ts) xs ys) :
    Values ((.prod A B,.prod C D)::ts) xs ys := by
  cases h with
  | cons a ha => cases ha with
    | cons b hb => simpa only [List.append_assoc] using Values.cons (.prod a b) hb

theorem Values.eraseProd (h : Values ((A,.unit)::(B,.unit)::ts) xs ys) :
    Values ((.prod A B,.unit)::ts) xs ys := by
  cases h with
  | cons a ha => cases ha with
    | cons b hb =>
      cases a with
      | erase u => cases b with
        | erase v =>
          simpa only [compactEncode,Simplicity.Merkle.compactBits,List.append_assoc,List.nil_append]
            using Values.cons (.erase (A := .prod A B) (u,v)) hb

theorem Values.sum (x : Bool)
    (h : Values (((if x then B else A),(if x then D else C))::ts) xs ys) :
    Values ((.sum A B,.sum C D)::ts) (x::xs) (x::ys) := by
  cases x <;> simp only [Bool.false_eq_true,↓reduceIte] at h <;> cases h with
  | cons p q => first | exact .cons (.left p) q | exact .cons (.right p) q

theorem Values.eraseSum (x : Bool) (h : Values (((if x then B else A),.unit)::ts) xs ys) :
    Values ((.sum A B,.unit)::ts) (x::xs) ys := by
  cases x <;> simp only [Bool.false_eq_true,↓reduceIte] at h <;> cases h with
  | cons p q =>
    cases p with
    | erase v => first
      | exact .cons (.erase (A := .sum A B) (.inl v)) q
      | exact .cons (.erase (A := .sum A B) (.inr v)) q


def ResultOf (d : Bytes) (p : Nat) (out : Bytes) (q : Nat) (ts : List (Ty × Ty))
    (r : codec.BitReader) (w : codec.BitWriter) (out' : Bytes) :=
  ∃ xs ys, Values ts xs ys ∧ Reads d p xs ∧ Writes out q ys out' ∧
    r = reader (p+xs.length) ∧ w = writer (q+ys.length)

variable {d out out' e : Bytes} {p q : Nat} {r : codec.BitReader} {w : codec.BitWriter}

theorem ResultOf.map {us} (f : ∀ {xs ys}, Values ts xs ys → Values us xs ys)
    (h : ResultOf d p out q ts r w out') : ResultOf d p out q us r w out' := by
  obtain ⟨x,y,v,z⟩ := h; exact ⟨x,y,f v,z⟩

theorem ResultOf.tag {us} {x : Bool} {bs : List Bool}
    (f : ∀ {xs ys}, Values ts xs ys → Values us (x::xs) (bs++ys))
    (hx : Reads d p [x]) (he : Writes out q bs e)
    (h : ResultOf d (p+1) e (q+bs.length) ts r w out') : ResultOf d p out q us r w out' := by
  obtain ⟨u,v,g,hu,hv,hr,hw⟩ := h
  refine ⟨_,_,f g,hx.append hu,he.append hv,?_,?_⟩
  · rw [hr,List.length_cons]; congr 1; omega
  · rw [hw,List.length_append,Nat.add_assoc]

private theorem exhausted (platform : UScalarTy.Usize.numBits = 64)
    (h : Room d p 0) (hr : ¬ Room d p 1)
    (h₁ : ¬ UScalar.cast .Usize (⟨(u64 p).bv.ushiftRight (3#u32).val⟩ : Std.U64) ≥ Slice.len d)
    (h₃ : u64 p ≠ core.num.U64.MAX) : False := by
  unfold Room at *
  have hp := val64 (n := p) (by omega)
  have hx : (⟨(u64 p).bv.ushiftRight (3#u32).val⟩ : Std.U64).val = p / 8 := by
    change ((u64 p).bv >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,UScalar.bv_toNat,hp]
  rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,UScalar.cast_val_eq,hx,platform] at h₁
  apply h₃; apply UScalar.eq_of_val_eq
  change (u64 p).val = 18446744073709551615
  omega

theorem read_one (platform : UScalarTy.Usize.numBits = 64) (h : Room d p 0) :
    (∃ b, Reads d p [b] ∧ codec.BitReader.read (reader p) d 1#u32 =
      ok (.Ok (u32 b.toNat),reader (p+1))) ∨
    ∃ e r, codec.BitReader.read (reader p) d 1#u32 = ok (.Err e,r) := by
  by_cases hr : Room d p 1
  · left
    let b := SimplicityCore.Verification.Jets.bitAt d p
    have r : Reads d p [b] := by
      refine ⟨hr,fun j hj => ?_⟩
      obtain rfl : j = 0 := by simp at hj; omega
      rfl
    refine ⟨b,r,?_⟩
    generalize b = x at r ⊢
    cases x
    · exact read_field (n := 1) (v := 0) (by decide) (by decide) r
    · exact read_field (n := 1) (v := 1) (by decide) (by decide) r
  right
  simp only [codec.BitReader.read,reader,bind_tc_ok,
    if_neg (show ¬ (1#u32 > 32#u32) by decide),codec.BitReader.read_loop]
  rw [loop.eq_1]
  simp only [codec.BitReader.read_loop.body.eq_def d (u64 p) 1#u32 0#u32,
    if_pos (show 1#u32 > 0#u32 by decide),show (1#u32 - 1#u32) = ok 0#u32 from rfl,
    bind_tc_ok,u64_shr_ok _ 3#u32 (by decide),lift,slice_len_ok,codec.BitReader.fail]
  split_ifs with h₁ _ h₃ <;> try exact ⟨_,_,rfl⟩
  exact (exhausted platform h hr h₁ h₃).elim

theorem write_one (platform : UScalarTy.Usize.numBits = 64) (h : Room out q 0) (b : Bool) :
    (∃ e, Writes out q [b] e ∧ codec.BitWriter.write (writer q) out (u32 b.toNat) 1#u32 =
      ok (.Ok (),writer (q+1),e)) ∨
    ∃ err w e, codec.BitWriter.write (writer q) out (u32 b.toNat) 1#u32 = ok (.Err err,w,e) := by
  by_cases hw : Room out q 1
  · obtain ⟨e,he,g⟩ := emit_bit b out q hw
    left
    refine ⟨e,g,?_⟩
    dsimp only at he
    rw [codec.BitWriter.write,if_neg (show ¬ (1#u32 > 32#u32) by decide),he]; rfl
  right
  simp only [codec.BitWriter.write,codec.BitWriter.put,writer,Bool.false_eq_true,↓reduceIte,
    if_neg (show ¬ (1#u32 > 32#u32) by decide),codec.BitWriter.put_loop]
  rw [loop.eq_1]
  simp only [codec.BitWriter.put_loop.body.eq_def _ (u64 q) out 1#u32,
    if_pos (show 1#u32 > 0#u32 by decide),show (1#u32 - 1#u32) = ok 0#u32 from rfl,
    bind_tc_ok,u64_shr_ok _ 3#u32 (by decide),lift,slice_len_ok]
  split_ifs with h₁ _ h₃ <;> try exact ⟨_,_,_,rfl⟩
  exact (exhausted platform h hw h₁ h₃).elim

end SimplicityCore.Verification.Projection
