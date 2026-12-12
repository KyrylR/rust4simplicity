import SimplicityCore.Verification.ProjectionValues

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
