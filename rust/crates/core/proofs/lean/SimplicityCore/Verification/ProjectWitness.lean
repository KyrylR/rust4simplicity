import SimplicityCore.Spec.Prune
import SimplicityCore.Verification.Prune
import SimplicityCore.Verification.CodecEncode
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

/-! ### Stack frames -/

section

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

end

/-! ### Value projection and bit streams -/

open Simplicity (Ty)
open Simplicity.Prune Simplicity.Codec
open SimplicityCore.Verification.Types

section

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

end

/-! ### Witness projection -/

variable {old new : Arena} {a b : Std.U32} {A B C D : Ty} {k p q : Nat}
  {ts : List (Ty × Ty)} {s s' : Stack} {d out out' : Bytes} {r : codec.BitReader}
  {w : codec.BitWriter} {steps : Std.U64}

private theorem fetch {t : types.TyEntry} {tag : Std.U32} (h : Row old a A t tag) :
    ¬ UScalar.cast .Usize a ≥ Slice.len old ∧
    Slice.index_usize old (UScalar.cast .Usize a) = ok t := by
  rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq,
    slice_index_eq old (U32.cast_Usize_val_eq a) h.inside,h.get]
  exact ⟨not_le.mpr h.inside,rfl⟩

private theorem Layout.info (h : Layout old a A) :
    ∃ t tag, Row old a A t tag := by
  cases h with
  | unit h | prod h _ _ _ _ | sum h _ _ _ _ => exact ⟨_,_,h⟩

private theorem pop {i : Nat} (h : s.val[i]? = some a) (hi : i < 2^32) :
    ¬ UScalar.cast .Usize (u32 i) ≥ Slice.len s ∧
    Slice.index_usize s (UScalar.cast .Usize (u32 i)) = ok a := by
  have hl : i < s.length := (List.getElem?_eq_some_iff.mp h).choose
  rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq,val32 hi,
    slice_index_eq s ((U32.cast_Usize_val_eq _).trans (val32 hi)) hl]
  rw [List.getElem?_eq_getElem hl,Option.some.injEq] at h
  exact ⟨not_le.mpr hl,congrArg ok h⟩

private def Good (old new : Arena) (d : Bytes) (steps : Std.U64) :=
  ∀ {a b : Std.U32} {A B : Ty} {k p q ts s out r w out' s'},
    Layout old a A → Layout new b B → Narrows A B →
    k + 2*a.val ≤ 2*old.length → Pending old new s k ts →
    Room d p 0 → Room out q 0 →
    prune.project_loop old new false (reader p) d (writer q) out s steps (u32 k) a b =
      ok (.Ok (),r,w,out',s') → ResultOf d p out q ((A,B)::ts) r w out'

private theorem zero (platform : UScalarTy.Usize.numBits = 64) (space : 4*old.length < 2^32)
    (next : Std.U64) (ih : Good old new d next) (lt : steps > 0#u64) (es : steps - 1#u64 = ok next)
    (la : Layout old a A) (lb : Layout new b B) (n : Narrows A B) (z : A.bitSize = 0)
    (hk : k + 2*a.val ≤ 2*old.length) (hp : Pending old new s k ts)
    (hr : Room d p 0) (hw : Room out q 0)
    (run : prune.project_loop old new false (reader p) d (writer q) out s steps (u32 k) a b =
      ok (.Ok (),r,w,out',s')) : ResultOf d p out q ((A,B)::ts) r w out' := by
  obtain ⟨x,_,lx⟩ := Layout.info la
  obtain ⟨y,_,ly⟩ := Layout.info lb
  obtain ⟨cx,ex⟩ := fetch lx
  obtain ⟨cy,ey⟩ := fetch ly
  have hx : x.bit_width = 0#u32 := UScalar.eq_of_val_eq (lx.width.trans z)
  have sk : k < 2^32 := by omega
  rw [prune.project_loop,loop.eq_1] at run
  simp only [prune.project_loop.body.eq_def old new d false (reader p) (writer q) out s steps
    (u32 k) a b,lt,es,bind_tc_ok,lift,slice_len_ok,cx,cy,ex,ey,hx,↓reduceIte] at run
  apply ResultOf.map (ts := ts) (f := fun h => Values.cons (n.empty z) h)
  by_cases hy : y.bit_width != 0#u32
  · simp only [hy,↓reduceIte,ite_self] at run
    cases run
  simp only [hy,Bool.false_eq_true,↓reduceIte] at run
  by_cases unit : y.tag = types.TY_UNIT
  case' pos => rw [if_pos unit] at run
  case' neg =>
    rw [if_neg unit] at run
    by_cases ne : x.tag != y.tag
    · rw [if_pos ne] at run; cases run
    obtain ⟨⟨res,t⟩,he,_⟩ := WP.spec_imp_exists
      (SimplicityCore.Verification.Prune.empty_shape_total old a new b s (u32 k))
    rw [if_neg ne,he,bind_tc_ok] at run
    cases res
    case Err => cases run
    have fr := empty_frame platform (by rw [val32 sk]; omega) he
    rw [val32 sk] at fr
    replace hp := hp.frame fr
  all_goals
    cases hp with
    | nil =>
      simp only [show u32 0 = 0#u32 from rfl,↓reduceIte,ok.injEq,Prod.mk.injEq] at run
      obtain ⟨_,rfl,rfl,rfl,_⟩ := run
      exact ⟨[],[],.nil,⟨hr,fun _ h => by cases h⟩,Writes.nil hw,rfl,rfl⟩
    | @push j us u v X Y rest hu hv l r' m h =>
      obtain ⟨cu,eu⟩ := pop hu (by omega)
      obtain ⟨cv,ev⟩ := pop hv (by omega)
      have sub : core.num.U32.wrapping_sub (u32 (j+2)) 2#u32 = ok (u32 j) := by
        rw [sub32 (by rw [val32 sk]; change 2 ≤ j+2; omega),val32 sk]; rfl
      have ne : u32 (j+2) ≠ 0#u32 := ne_of_gt (positive32 sk)
      simp only [ne,↓reduceIte,sub,inc32,val32 (n := j) (by omega),bind_tc_ok,Std.uncurry,
        cu,cv,eu,ev] at run
      exact ih l r' m h rest hr hw run

private theorem push {i j : Std.Usize} (hi : i.val = k) (hj : j.val = k+1)
    (room : j.val < s.length) (hp : Pending old new s k ts)
    (l : Layout old a A) (r : Layout new b B) (n : Narrows A B)
    (h : k + 2*a.val ≤ 2*old.length) :
    Pending old new ((s.set i a).set j b) (k+2) ((A,B)::ts) := by
  refine .push (hp.frame ?_) ?_ ?_ l r n h
  · exact Frame.set (Frame.set (fun _ _ => rfl) hi.ge) (by omega)
  · rw [Slice.set_val_eq,List.getElem?_set_ne (show j.val ≠ k by omega),Slice.set_val_eq,hi,
      List.getElem?_set_self (show k < s.length by omega)]
  · rw [Slice.set_val_eq,hj,List.getElem?_set_self (by change k+1 < (s.set i a).length; rw [Slice.set_length]; omega)]

private theorem run_loop (platform : UScalarTy.Usize.numBits = 64)
    (space : 4*old.length < 2^32) (steps : Std.U64) : Good old new d steps := by
  induction steps using WellFounded.induction (measure (fun x : Std.U64 => x.val)).wf with
  | h steps ih =>
    intro a b A B k p q ts s out r w out' s' la lb n hk hp hr hw run
    by_cases lt : steps > 0#u64
    case neg =>
      rw [prune.project_loop,loop.eq_1] at run
      simp only [prune.project_loop.body.eq_def old new d false (reader p) (writer q) out s steps
        (u32 k) a b,lt,↓reduceIte] at run
      cases run
    obtain ⟨next,es,vs,_⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := steps) (y := 1#u64) lt)
    change next.val = steps.val - 1 at vs
    have ih : Good old new d next := ih next (show next.val < steps.val by change 0 < steps.val at lt; omega)
    by_cases z : A.bitSize = 0
    · exact zero platform space next ih lt es la lb n z hk hp hr hw run
    rw [prune.project_loop,loop.eq_1] at run
    cases n <;> cases la <;> cases lb
    case erase.unit.unit => exact (z rfl).elim
    case' erase.prod.unit | erase.sum.unit =>
      rename_i A B x l r₀ row hl hr₀ y dst
      have l' := Layout.unit dst
      have r' := Layout.unit dst
      have nl : Narrows A .unit := .erase
      have nr : Narrows B .unit := .erase
    case' prod.prod.prod | sum.sum.sum =>
      rename_i A C B D nl nr x hl hr₀ l r₀ row y _ _ l' r' dst
    all_goals
      obtain ⟨cx,ex⟩ := fetch row
      obtain ⟨cy,ey⟩ := fetch dst
      have nz : x.bit_width ≠ 0#u32 := fun e => z (row.width.symm.trans (congrArg UScalar.val e))
      simp only [prune.project_loop.body.eq_def old new d false (reader p) (writer q) out s steps
        (u32 k) a b,lt,es,bind_tc_ok,lift,slice_len_ok,cx,cy,ex,ey,nz,↓reduceIte,
        row.kind,dst.kind] at run
    case' erase.prod.unit | prod.prod.prod =>
      have v₀ := val32 (n := k) (by omega)
      have v₁ := val32 (n := k+1) (by omega)
      let i := UScalar.cast .Usize (u32 k)
      let j := UScalar.cast .Usize (u32 (k+1))
      have vi : i.val = k := (U32.cast_Usize_val_eq _).trans v₀
      have vj : j.val = k+1 := (U32.cast_Usize_val_eq _).trans v₁
      simp only [Ne.symm ty_unit_ne_prod,bne_self_eq_false,Bool.false_eq_true,
        show ¬ x.left ≥ a from Nat.not_le_of_lt hl,show ¬ x.right ≥ a from Nat.not_le_of_lt hr₀,
        ↓reduceIte,add32,v₀,bind_tc_ok,show (1#u32).val = 1 from rfl,
        show (2#u32).val = 2 from rfl] at run
      by_cases full : i ≥ Slice.len s
      · rw [if_pos full] at run; cases run
      by_cases full' : j ≥ Slice.len s
      · rw [if_neg full,if_pos full'] at run; cases run
      have sj : j.val < s.length := Nat.lt_of_not_ge full'
      have si : i.val < s.length := Nat.lt_of_not_ge full
      rw [if_neg full,if_neg full',slice_update_ok s i _ si,bind_tc_ok,
        slice_update_ok _ j _ (by rw [Slice.set_length]; exact sj),bind_tc_ok] at run
      have pend := push vi vj sj hp r₀ r' nr (by omega)
      first | apply ResultOf.map Values.prod | apply ResultOf.map Values.eraseProd
      exact ih l l' nl (by omega) pend hr hw run
    all_goals
      rcases read_one platform hr with ⟨bit,hi,read⟩ | ⟨err,f,fail⟩
      case inr =>
        simp only [Ne.symm ty_unit_ne_sum,ty_sum_ne_prod,bne_self_eq_false,Bool.false_eq_true,
          ↓reduceIte,fail,bind_tc_ok,Std.uncurry] at run
        cases run
      have rr : Room d (p+1) 0 := hi.room
      have dl : ¬ UScalar.cast .Usize x.left ≥ Slice.len old :=
        Nat.not_le_of_lt ((U32.cast_Usize_val_eq _).trans_lt (hl.trans row.inside))
      have dr : ¬ UScalar.cast .Usize x.right ≥ Slice.len old :=
        Nat.not_le_of_lt ((U32.cast_Usize_val_eq _).trans_lt (hr₀.trans row.inside))
      simp only [Ne.symm ty_unit_ne_sum,ty_sum_ne_prod,bne_self_eq_false,Bool.false_eq_true,
        ↓reduceIte,read,bind_tc_ok,Std.uncurry] at run
    case' sum.sum.sum.inl =>
      rcases write_one platform hw bit with ⟨e,he,ew⟩ | ⟨err,f,g,fail⟩
      case inr =>
        cases bit <;> simp +decide only [↓reduceIte,bind_tc_ok,
          show ¬ x.left ≥ a from Nat.not_le_of_lt hl,show ¬ x.right ≥ a from Nat.not_le_of_lt hr₀,
          dl,dr,fail,Std.uncurry] at run <;> cases run
      have ww : Room e (q+1) 0 := he.reads.room
      apply ResultOf.tag (Values.sum bit) hi he
    case' erase.sum.unit.inl =>
      apply ResultOf.tag (Values.eraseSum bit) hi (Writes.nil hw)
      have ew := hw
      have ww := hw
    all_goals
      cases bit <;>
        simp +decide only [↓reduceIte,bind_tc_ok,
          show ¬ x.left ≥ a from Nat.not_le_of_lt hl,show ¬ x.right ≥ a from Nat.not_le_of_lt hr₀,
          dl,dr,ew,Std.uncurry] at run
      · exact ih l l' nl (by omega) hp rr ww run
      · exact ih r₀ r' nr (by omega) hp rr ww run

/-- Successful compact projection consumes one value, preserves the tag
of every retained sum and leaves all unrelated output bits unchanged. -/
theorem project_witness_value_into_refines {m n : Nat} {τ : Fin m → Ty} {υ : Fin n → Ty}
    {ms ns} (src : WfTyArena old ms m τ) (dst : WfTyArena new ns n υ)
    (ha : a.val < m) (hb : b.val < n)
    (shape : Narrows (τ ⟨_,ha⟩) (υ ⟨_,hb⟩))
    (platform : UScalarTy.Usize.numBits = 64) (space : 4*old.length < 2^32)
    (hr : Room d p 0) (hw : Room out q 0)
    (run : prune.project_witness_value_into old a new b (reader p) d (writer q) out s =
      ok (.Ok (),r,w,out',s')) :
    ∃ xs ys, ProjectValue (τ ⟨_,ha⟩) (υ ⟨_,hb⟩) xs ys ∧ Reads d p xs ∧
      Writes out q ys out' ∧ r = reader (p+xs.length) ∧ w = writer (q+ys.length) := by
  have la := layout src ha
  obtain ⟨x,_,row⟩ := Layout.info la
  obtain ⟨cx,ex⟩ := fetch row
  simp only [prune.project_witness_value_into,prune.project,lift,slice_len_ok,cx,↓reduceIte,
    ex,bind_tc_ok,u64_wrap_add,u64_wrap_mul] at run
  split at run
  · cases run
  have h := run_loop platform space _ la (layout dst hb) shape
    (k := 0) (by have := row.inside; omega) .nil hr hw run
  obtain ⟨_,_,v,e⟩ := h
  cases v with
  | cons g t =>
    cases t
    simp only [List.append_nil] at e
    exact ⟨_,_,g,e⟩

end SimplicityCore.Verification.Projection
