import SimplicityCore.Verification.InferTrie
import SimplicityCore.Verification.CodecWire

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

/-! ### Patricia leaves and live non-Unit slots -/

namespace Patricia

abbrev Arena := Slice types.TyEntry

def live (ys : Arena) (n : Nat) : Keys :=
  {p | 0 < p.1.val ∧ p.1.val < n ∧ ∃ e, ys.val[p.1.val]? = some e ∧ key e = p.2}

def Fits (A : Space) (n : Nat) := ∀ a ∈ A, a.val+2 < n

structure Index (ys : Arena) (n : Nat) (tr : Branches) (root : Std.U32) : Prop where
  pos : 0 < n
  binary : ∀ p ∈ live ys n, p.2.Binary
  tree : 1 < n → ∃ A, Fits A n ∧ Tree tr (live ys n) A 65 root

variable {ys zs : Arena} {n : Nat} {tr : Branches} {root id : Std.U32} {q : Key}

theorem Index.unit (ys : Arena) (tr : Branches) (root : Std.U32) : Index ys 1 tr root := by
  refine ⟨by decide,fun p h => ?_,fun h => (Nat.lt_irrefl _ h).elim⟩
  have : p.1.val < 1 := h.2.1
  have : 0 < p.1.val := h.1
  omega

theorem Index.canonical (h : Index ys n tr root) {ms : Slice Digest} {τ : Fin n → Simplicity.Ty}
    (hw : WfTyArena ys ms n τ) (small : n ≤ 2^31) :
    CanonicalKeys ys n := by
  intro i j hi hj a b ht he
  have slot (l : Fin n) (hl : l.val < ys.length) (hp : 0 < l.val) :
      (u32 l.val,key (ys.val[l.val]'hl)) ∈ live ys n := by
    have hv := val32 (n := l.val) (by omega)
    exact ⟨by rw [hv]; exact hp,by rw [hv]; exact l.isLt,_,by rw [hv,List.getElem?_eq_getElem hl],rfl⟩
  have hn (l : Fin n) (hl : l.val < ys.length) (hp : 0 < l.val) :
      (ys.val[l.val]'hl).tag ≠ types.TY_UNIT := by
    rcases h.binary _ (slot l hl hp) with h|h
    · exact fun e => ty_unit_ne_sum (e.symm.trans h)
    · exact fun e => ty_unit_ne_prod (e.symm.trans h)
  have unit (l : Fin n) (hl : l.val < ys.length) (hp : ¬0 < l.val) :
      (ys.val[l.val]'hl).tag = types.TY_UNIT := by
    rcases (hw.entry_wf l).2.2.2 with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact h
    all_goals omega
  by_cases hip : 0 < i.val
  · by_cases hjp : 0 < j.val
    · obtain ⟨_,_,tree⟩ := h.tree (by omega)
      have e : key a = key b := he.resolve_left (hn i hi hip)
      have h1 := slot i hi hip
      change (u32 i.val,key a) ∈ _ at h1
      rw [e] at h1
      have hh := congrArg UScalar.val (tree.unique h1 (slot j hj hjp))
      rw [val32 (by omega),val32 (by omega)] at hh
      exact Fin.ext hh
    · exact (hn i hi hip (ht.trans (unit j hj hjp))).elim
  · by_cases hjp : 0 < j.val
    · exact (hn j hj hjp (ht.symm.trans (unit i hi hip))).elim
    · exact Fin.ext (by omega)

structure Added (ys zs : Arena) (n : Nat) (id : Std.U32) (q : Key) : Prop where
  idx : id.val = n
  atNew : ∃ e, zs.val[n]? = some e ∧ key e = q
  prev : ∀ j, j < n → zs.val[j]? = ys.val[j]?

theorem Added.live_eq (h : Added ys zs n id q) (hn : 0 < n) :
    live zs (n+1) = insert (id,q) (live ys n) := by
  ext ⟨i,x⟩
  obtain ⟨e,he,hq⟩ := h.atNew
  simp only [live,Set.mem_setOf_eq,Set.mem_insert_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨hp,hi,a,ha,rfl⟩
    by_cases hh : i.val = n
    · rw [hh,he] at ha
      cases ha
      exact .inl ⟨UScalar.eq_of_val_eq (hh.trans h.idx.symm),hq⟩
    · have hlt : i.val < n := by omega
      exact .inr ⟨hp,hlt,a,(h.prev _ hlt).symm.trans ha,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨hp,hi,a,ha,rfl⟩)
    · rw [h.idx]; exact ⟨hn,Nat.lt_succ_self _,e,he,hq⟩
    · exact ⟨hp,by omega,a,(h.prev _ hi).trans ha,rfl⟩

theorem Index.add (h : Index ys n tr root) (ha : Added ys zs n id q) (hq : q.Binary)
    {tr' root'} (ht : ∃ A, Fits A (n+1) ∧ Tree tr' (insert (id,q) (live ys n)) A 65 root') :
    Index zs (n+1) tr' root' := by
  refine ⟨by omega,?_,fun _ => by rw [ha.live_eq h.pos]; exact ht⟩
  rw [ha.live_eq h.pos]
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl|h'
  · exact hq
  · exact h.binary p h'

theorem Index.first (h : Index ys n tr root) (ha : Added ys zs n id q)
    (hq : q.Binary) (hn : n = 1) : Index zs (n+1) tr (marker ||| id) := by
  have empty : live ys n = ∅ := by
    ext p
    simp only [live,Set.mem_setOf_eq,Set.notMem_empty,iff_false]
    rintro ⟨hp,hl,_⟩; omega
  apply h.add ha hq
  rw [empty,show insert (id,q) (∅ : Keys) = {(id,q)} by ext; simp]
  exact ⟨∅,by simp [Fits],.leaf (by rw [ha.idx,hn]; decide)⟩

theorem Index.next (h : Index ys n tr root) (ha : Added ys zs n id q) (hq : q.Binary)
    {A k} (fit : Fits A n) (at' : InsertAt tr q (live ys n) A root marker 65 65 k)
    (hn : 1 < n) (hsmall : id.val < 2^31) :
    ∃ parent old,
      infer.descend tr root q.tag q.left q.right (u32 (k+1)) = ok (parent,old) ∧
      parent ≠ u32 (n-2) ∧
      (∀ tr', Graft tr tr' (u32 (n-2)) parent old id q k →
        Index zs (n+1) tr' (if parent = marker then u32 (n-2) else root)) := by
  obtain ⟨parent,old,hd,hp,build⟩ := at'
  have hi := ha.idx
  have hv : (u32 (n-2)).val = n-2 := val32 (by omega)
  have fresh : u32 (n-2) ∉ A := by intro hh; have := fit _ hh; omega
  refine ⟨parent,old,?_,?_,fun tr' g => ?_⟩
  · rw [infer.descend,marker_eq,bind_tc_ok]; exact hd
  · rcases hp with ⟨rfl,_⟩|hm
    · intro e
      have : 2^31 = (u32 (n-2)).val := congrArg UScalar.val e
      omega
    · exact fun e => fresh (e ▸ hm)
  · refine h.add ha hq ⟨insert (u32 (n-2)) A,?_,build g fresh ?_⟩
    · intro i hh
      rcases Set.mem_insert_iff.mp hh with rfl|hh
      · omega
      · exact Nat.lt_succ_of_lt (fit i hh)
    · intro x hmem
      have : id.val < n := hmem.2.1
      omega

end Patricia

/-! ### Insertion and preservation of the type arena -/

abbrev HasTypes (tys : Slice types.TyEntry) (tmrs : Slice Digest) (len : Std.Usize) :=
  ∃ τ, WfTyArena tys tmrs len.val τ

namespace Patricia

abbrev Output := core.result.Result Std.U32 infer.InferError × Arena × Slice Digest ×
  Std.Usize × Branches × Std.U32

def install (ys : Arena) (ms : Slice Digest) (l : Std.Usize)
    (tr : Branches) (root : Std.U32) (q : Key) (id bit : Std.U32) : RustM Output := do
  if id = 1#u32 then ok (.Ok id,ys,ms,l,tr,marker ||| id) else do
    let k ← core.num.U32.wrapping_sub id 2#u32
    let len ← core.slice.Slice.len tr
    if UScalar.cast .Usize k ≥ len then ok (.Err .Workspace,ys,ms,l,tr,root) else do
      let stop ← core.num.U32.wrapping_add bit 1#u32
      let pair0 ← infer.descend tr root q.tag q.left q.right stop
      let p := pair0.1
      let old := pair0.2
      let v ← infer.key_bit q.tag q.left q.right bit
      let z ← if v = 0#u32 then RustM.ok (marker ||| id,old) else ok (old,marker ||| id)
      let pair ← Slice.index_mut_usize tr (UScalar.cast .Usize k)
      let tmp := pair.2 (⟨bit,z.1,z.2⟩ : infer.Branch)
      if p = marker then ok (.Ok id,ys,ms,l,tmp,k) else do
        let size ← core.slice.Slice.len tmp
        if UScalar.cast .Usize p < size then do
          let link ← Slice.index_usize tmp (UScalar.cast .Usize p)
          let ab ← if link.zero = old then RustM.ok (k,link.one) else ok (link.zero,k)
          let tr2 ← Slice.update tmp (UScalar.cast .Usize p) {link with zero := ab.1, one := ab.2}
          ok (.Ok id,ys,ms,l,tr2,root)
        else ok (.Ok id,ys,ms,l,tmp,root)

variable {tr : Branches} {parent addr id old : Std.U32} {q : Key} {k : Nat}

private def grafted (tr : Branches) (addr id parent old : Std.U32) (q : Key) (k : Nat) :=
  let a := tr.set (UScalar.cast .Usize addr) (branch k (q.bit k) (marker ||| id) old)
  if parent = marker then a else
    match tr.val[parent.val]? with
    | none => a
    | some node => a.set (UScalar.cast .Usize parent) (patch node old addr)

private theorem grafted_ok (ha : addr.val < tr.length) (hm : addr < marker) (hi : id.val < 2^31)
    (hne : parent ≠ addr) :
    Graft tr (grafted tr addr id parent old q k) addr parent old id q k := by
  have hne' : parent.val ≠ addr.val := fun h => hne (UScalar.eq_of_val_eq h)
  have h1 : addr.val < tr.val.length := ha
  refine ⟨hm,hi,?_,fun node hget hp => ?_,fun j hj h => ?_⟩
  · unfold grafted
    split_ifs <;> try split
    all_goals simp only [Slice.set_val_eq,U32.cast_Usize_val_eq,List.getElem?_set,
      hne',↓reduceIte,h1]
  · have h2 := (List.getElem?_eq_some_iff.mp hget).choose
    simp only [grafted,ne_of_lt hp,↓reduceIte,hget,Slice.set_val_eq,U32.cast_Usize_val_eq,
      List.getElem?_set,List.length_set,h2]
  · have n1 : parent.val ≠ j.val := fun he => h (UScalar.eq_of_val_eq he.symm)
    have n2 : addr.val ≠ j.val := fun he => hj (UScalar.eq_of_val_eq he.symm)
    unfold grafted
    split_ifs <;> try split
    all_goals simp only [Slice.set_val_eq,U32.cast_Usize_val_eq,List.getElem?_set,n1,n2,↓reduceIte]

variable {ys zs : Arena} {ms : Slice Digest} {l : Std.Usize} {root : Std.U32}

private theorem install_eq (h : 2 ≤ id.val) (ha : addr.val = id.val-2) (hv : addr.val < tr.length)
    (hk : k ≤ 64) (hd : infer.descend tr root q.tag q.left q.right (u32 (k+1)) = ok (parent,old))
    (hne : parent ≠ addr) :
    install ys ms l tr root q id (u32 k) =
      ok (.Ok id,ys,ms,l,grafted tr addr id parent old q k,if parent = marker then addr else root) := by
  have hi : id ≠ 1#u32 := fun e => by rw [e] at h; contradiction
  have hs : core.num.U32.wrapping_sub id 2#u32 = ok addr := by
    rw [sub32 (x := id) (y := 2#u32) h,eq32 ha]; rfl
  have hlt : ¬ UScalar.cast .Usize addr ≥ Slice.len tr := by
    rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq]; exact Nat.not_le_of_lt hv
  have hstop : core.num.U32.wrapping_add (u32 k) 1#u32 = ok (u32 (k+1)) := by
    rw [u32_wrap_add]; congr 2; exact (BitVec.ofNat_add k 1).symm
  obtain ⟨v,he,hh⟩ := q.lookup_bit (u32 k)
  rw [val32 (by omega)] at hh
  let a := branch k (q.bit k) (marker ||| id) old
  let t := tr.set (UScalar.cast .Usize addr) a
  have hz : (if v = 0#u32 then ok (marker ||| id,old) else ok (old,marker ||| id)) =
      ok (a.zero,a.one) := by
    simp only [hh]
    unfold a branch
    cases q.bit k <;> rfl
  simp only [install,hi,↓reduceIte,hs,bind_tc_ok,slice_len_ok,hlt,hstop,hd,he,hz,Slice.index_mut_usize,
    slice_index_eq tr (U32.cast_Usize_val_eq addr) hv,grafted]
  have ha' : (⟨u32 k,a.zero,a.one⟩ : infer.Branch) = a := by unfold a branch; cases q.bit k <;> rfl
  rw [ha']
  by_cases hm : parent = marker
  · rw [if_pos hm,if_pos hm,if_pos hm]
  rw [if_neg hm,if_neg hm,if_neg hm]
  have hp := U32.cast_Usize_val_eq parent
  have ht : t.length = tr.length := Slice.set_length ..
  by_cases hl : parent.val < tr.length
  · have hp' : UScalar.cast .Usize parent < Slice.len t := by
      rw [UScalar.lt_equiv,hp,Slice.len_val,ht]; exact hl
    have hi' : parent.val < t.length := by rwa [ht]
    have hev : t.val[parent.val] = tr.val[parent.val] := by
      unfold t
      have diff : (UScalar.cast .Usize addr).val ≠ parent.val := by
        rw [U32.cast_Usize_val_eq]; exact fun e => hne (UScalar.eq_of_val_eq e.symm)
      simp only [Slice.set_val_eq,List.getElem_set_ne diff]
    rw [if_pos hp',slice_index_eq t hp hi',bind_tc_ok,hev,List.getElem?_eq_getElem hl]
    simp only [patch]
    split <;> rw [bind_tc_ok,slice_update_ok t _ _ (hp.trans_lt hi'),bind_tc_ok]
  · have hp' : ¬ UScalar.cast .Usize parent < Slice.len t := by
      rw [UScalar.lt_equiv,hp,Slice.len_val,ht]; exact hl
    rw [if_neg hp',List.getElem?_eq_none (Nat.le_of_not_lt hl)]

def Place (ys : Arena) (n : Nat) (tr : Branches) (root : Std.U32) (q : Key) (k : Nat) :=
  n = 1 ∨ (1 < n ∧ k ≤ 64 ∧ ∃ A, Fits A n ∧ InsertAt tr q (live ys n) A root marker 65 65 k)

theorem install_preserves {n : Nat} {i ys' ms' l' tr' root'}
    (h : Index ys n tr root) (added : Added ys zs n id q) (hq : q.Binary)
    (small : n < 2^31) (place : Place ys n tr root q k)
    (run : install zs ms l tr root q id (u32 k) = ok (.Ok i,ys',ms',l',tr',root')) :
    ys' = zs ∧ ms' = ms ∧ l' = l ∧ Index zs (n+1) tr' root' := by
  have hi := added.idx
  rcases place with hn|⟨hn,hk,A,fit,at'⟩
  · rw [install,if_pos (show id = 1#u32 from UScalar.eq_of_val_eq (hi.trans hn))] at run
    cases run
    exact ⟨rfl,rfl,rfl,h.first added hq hn⟩
  have ha : (u32 (n-2)).val = id.val-2 := by rw [val32 (by omega),hi]
  obtain ⟨parent,old,hd,hne,build⟩ := h.next added hq fit at' hn (by omega)
  by_cases hb : (u32 (n-2)).val < tr.length
  · rw [install_eq (by omega) ha hb hk hd hne] at run
    cases run
    have hmark : u32 (n-2) < marker := by change (u32 _).val < 2^31; omega
    exact ⟨rfl,rfl,rfl,build _ (grafted_ok hb hmark (by omega) hne)⟩
  · have hm : UScalar.cast .Usize (u32 (n-2)) ≥ Slice.len tr := by
      rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val]; omega
    have h1 : id ≠ 1#u32 := fun he => by rw [he] at hi; exact (Nat.ne_of_lt hn) hi
    simp only [install,h1,↓reduceIte,sub32 (x := id) (y := 2#u32) (by change 2 ≤ id.val; omega),
      hi,show (2#u32).val = 2 from rfl,bind_tc_ok,slice_len_ok,hm] at run
    cases run

end Patricia

/- Canonical insertion into the type and TMR arenas. -/
namespace Patricia

def Canon (ys : Arena) (ms : Slice Digest) (l : Std.Usize) (tr : Branches) (root : Std.U32) :=
  (∃ τ, WfTyArena ys ms l.val τ) ∧ (l.val ≤ 2^31 → Index ys l.val tr root)

private def addRow (ys : Arena) (ms : Slice Digest) (l : Std.Usize)
    (tr : Branches) (root : Std.U32) (q : Key) (bit : Std.U32) : RustM Output := do
  let row ← if q.tag = types.TY_SUM then do
      let (res,zs,ns,m) ← types.ty_push_sum ys ms l q.left q.right
      ok (zs,ns,m,res)
    else do
      let (res,zs,ns,m) ← types.ty_push_prod ys ms l q.left q.right
      ok (zs,ns,m,res)
  match row.2.2.2 with
  | .Ok idx => install row.1 row.2.1 row.2.2.1 tr root q idx bit
  | .Err e => ok (.Err (.Type e),row.1,row.2.1,row.2.2.1,tr,root)

variable {ys zs : Arena} {ms ns : Slice Digest} {l m : Std.Usize} {tr tr' : Branches}
  {root root' id : Std.U32} {q : Key} {k : Nat}

private theorem binary_preserves {tys : Arena} {tmrs : Slice Digest} {len : Std.Usize}
    {τ : Fin len.val → Simplicity.Ty} {hwf : WfTyArena tys tmrs len.val τ} {a b tag mk push}
    (h : BinaryPushSpec hwf a b tag mk push) :
    ∃ res ys ms l, push = ok (res,ys,ms,l) ∧ HasTypes ys ms l ∧ len.val ≤ l.val ∧ ys.length = tys.length := by
  obtain ⟨res,ys,ms,l,he,hy,_,hr⟩ := h
  refine ⟨res,ys,ms,l,he,?_⟩
  cases res with
  | Ok idx =>
    obtain ⟨_,_,hl,_,_,_,_,_,_,_,hw⟩ := hr
    exact ⟨⟨_,hw⟩,by omega,hy⟩
  | Err _ =>
    obtain ⟨_,rfl,rfl,rfl⟩ := hr
    exact ⟨⟨_,hwf⟩,le_rfl,rfl⟩

private theorem install_types {bit : Std.U32} {res}
    (run : install ys ms l tr root q id bit = ok (res,zs,ns,m,tr',root')) :
    zs = ys ∧ ns = ms ∧ m = l := by
  unfold install at run
  repeat' first
    | dsimp at run
    | solve | cases run; exact ⟨rfl,rfl,rfl⟩
    | split at run
    | obtain ⟨_,_,run⟩ := bind_success run

private theorem addRow_types {bit : Std.U32} {res} (h : HasTypes ys ms l)
    (run : addRow ys ms l tr root q bit = ok (res,zs,ns,m,tr',root')) :
    HasTypes zs ns m ∧ l.val ≤ m.val ∧ zs.length = ys.length := by
  obtain ⟨τ,wf⟩ := h
  obtain ⟨_,_,_,_,hs,h1⟩ := binary_preserves (ty_push_sum_refines _ _ _ _ wf q.left q.right)
  obtain ⟨_,_,_,_,hp,h2⟩ := binary_preserves (ty_push_prod_refines _ _ _ _ wf q.left q.right)
  unfold addRow at run
  split at run <;> simp only [hs,hp,bind_tc_ok,Std.uncurry] at run <;> split at run
  all_goals first
    | solve | cases run; assumption
    | obtain ⟨rfl,rfl,rfl⟩ := install_types run; assumption

theorem intern_preserves (h : HasTypes ys ms l) (kind a b : Std.U32) :
    infer.intern ys ms l tr root kind a b
      ⦃ fun (_,zs,ns,m,_,_) => HasTypes zs ns m ∧ l.val ≤ m.val ∧ zs.length = ys.length ⦄ := by
  obtain ⟨⟨r,zs,ns,m,t,u⟩,run,_⟩ := WP.spec_imp_exists (intern_total ys ms l tr root kind a b)
  rw [run,WP.spec_ok]
  have add (bit : Std.U32) := @addRow_types ys zs ms ns l m tr t root u ⟨kind,a,b⟩ bit r h
  have old : HasTypes ys ms l ∧ l.val ≤ l.val ∧ ys.length = ys.length := ⟨h,le_rfl,rfl⟩
  simp (config := {maxSteps := 100000}) only [infer.intern,marker_eq,lift,bind_tc_ok,slice_len_ok] at run
  by_cases hl : l > 1#usize
  case neg => rw [if_neg hl] at run; exact add 0#u32 run
  rw [if_pos hl] at run
  obtain ⟨⟨_,leaf⟩,_,run⟩ := bind_success run
  simp (config := {maxSteps := 100000}) only [Std.uncurry] at run
  by_cases hleaf : leaf < marker
  · rw [if_pos hleaf] at run; cases run; exact old
  rw [if_neg hleaf] at run
  by_cases hidx : UScalar.cast .Usize (leaf &&& ~~~marker) ≥ Slice.len ys
  · rw [if_pos hidx] at run; cases run; exact old
  rw [if_neg hidx] at run
  obtain ⟨e,_,run⟩ := bind_success run
  by_cases hk : (kind != e.tag) = true
  · rw [if_pos hk] at run; exact add 64#u32 run
  rw [if_neg hk] at run
  by_cases ha : (a != e.left) = true
  · rw [if_pos ha] at run
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨bit,_,run⟩ := bind_success run
    exact add bit run
  rw [if_neg ha] at run
  split at run
  · obtain ⟨bit,_,run⟩ := bind_success run
    exact add bit run
  · cases run; exact old

private theorem addRow_spec {τ : Fin l.val → Simplicity.Ty}
    (wf : WfTyArena ys ms l.val τ) (h : Index ys l.val tr root)
    (hq : q.Binary) (place : Place ys l.val tr root q k)
    (small : m.val ≤ 2^31)
    (run : addRow ys ms l tr root q (u32 k) = ok (.Ok id,zs,ns,m,tr',root')) :
    Index zs m.val tr' root' := by
  have push : BinaryPushSpec wf q.left q.right q.tag
      (if q.tag = types.TY_SUM then Simplicity.Ty.sum else Simplicity.Ty.prod)
      (if q.tag = types.TY_SUM then types.ty_push_sum ys ms l q.left q.right
        else types.ty_push_prod ys ms l q.left q.right) := by
    split
    · rename_i he; rw [he]; exact ty_push_sum_refines _ _ _ _ wf _ _
    · rename_i he; rw [hq.resolve_left he]; exact ty_push_prod_refines _ _ _ _ wf _ _
  obtain ⟨res,y,v,len,he,hy,_,post⟩ := push
  cases res with
  | Err _ =>
    split at he <;> rename_i hh <;>
      simp only [addRow,hh,↓reduceIte,he,bind_tc_ok] at run <;> cases run
  | Ok idx =>
    obtain ⟨_,_,hl,hi,_,_,_,_,prev,tag,hw⟩ := post
    have added : Added ys y l.val idx q := by
      refine ⟨hi,?_,fun j hj => ?_⟩
      · obtain ⟨hlt,ht,ha,hb⟩ := tag hw.len_le_tys
        have hh := hlt.trans_le hw.len_le_tys
        rw [← hi,List.getElem?_eq_getElem hh]
        exact ⟨_,rfl,by rw [key,ht,ha,hb]⟩
      · rw [List.getElem?_eq_getElem (hj.trans_le (wf.len_le_tys.trans hy.ge)),
          List.getElem?_eq_getElem (hj.trans_le wf.len_le_tys),(prev j hj).1]
    have inst : install y v len tr root q idx (u32 k) = ok (.Ok id,zs,ns,m,tr',root') := by
      split at he <;> rename_i hh <;>
        simp only [addRow,hh,↓reduceIte,he,bind_tc_ok] at run <;> exact run
    have hm := (install_types inst).2.2
    have hs : l.val < 2^31 := by rw [hm,hl] at small; omega
    obtain ⟨ez,_,_,hidx⟩ := install_preserves h added hq hs place inst
    rwa [ez,hm,hl]

private theorem intern_index {τ : Fin l.val → Simplicity.Ty}
    (wf : WfTyArena ys ms l.val τ) (h : Index ys l.val tr root)
    (hq : q.Binary) (small : m.val ≤ 2^31) (hold : l.val ≤ 2^31)
    (run : infer.intern ys ms l tr root q.tag q.left q.right = ok (.Ok id,zs,ns,m,tr',root')) :
    Index zs m.val tr' root' := by
  have add (k : Nat) (hp : Place ys l.val tr root q k) := @addRow_spec ys zs ms ns l m tr tr' root root' id q k τ
    wf h hq hp small
  rw [infer.intern] at run
  by_cases hl : l > 1#usize
  case neg =>
    rw [if_neg hl] at run
    have hle : ¬ l.val > 1 := hl
    have hl : l.val = 1 := Nat.le_antisymm (Nat.le_of_not_lt hle) h.pos
    apply add 0 (.inl hl)
    simp (config := {maxSteps := 100000}) only [lift,marker_eq,bind_tc_ok] at run
    exact run
  rw [if_pos hl] at run
  have hlt : 1 < l.val := hl
  obtain ⟨A,fit,tree⟩ := h.tree hlt
  have outside : marker ∉ A := by
    intro ha
    have hf := fit _ ha
    have : l.val ≤ 2^31 := by omega
    change 2^31+2 < l.val at hf; omega
  obtain ⟨i,x,par,hmem,hi,hd,hplace⟩ := tree.search (fuel := 65) q outside (by decide) (by decide)
  have hx : x.Binary := h.binary _ hmem
  obtain ⟨_,_,e,hget,rfl⟩ := hmem
  obtain ⟨he,hval⟩ := List.getElem?_eq_some_iff.mp hget
  have hh : infer.descend tr root q.tag q.left q.right 0#u32 = ok (par,marker ||| i) := by
    rw [infer.descend,marker_eq,bind_tc_ok]; exact hd
  have hge : ¬ marker ||| i < marker := by
    rw [UScalar.lt_equiv,leaf_val hi]; exact Nat.not_lt_of_ge (Nat.le_add_right ..)
  have hidx : ¬ UScalar.cast .Usize i ≥ Slice.len ys := by
    rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val]; exact Nat.not_le_of_lt he
  have splitAt (k : Nat) (hs : q.Split (key e) k) :
      Place ys l.val tr root q k := by
    have hk := hs.1
    exact .inr ⟨hlt,hk,A,fit,hplace k hs (by omega)⟩
  simp (config := {maxSteps := 100000}) only [hh,bind_tc_ok,Std.uncurry,marker_eq,lift,leaf_id hi,hge,↓reduceIte,
    slice_len_ok,hidx,slice_index_eq ys (U32.cast_Usize_val_eq i) he,hval,bne_iff_ne] at run
  by_cases he : q.tag ≠ e.tag
  · rw [if_pos he] at run
    exact add _ (splitAt _ (Key.tag_split hq hx he)) run
  rw [if_neg he] at run
  have ht := he
  have ht' : q.tag = (key e).tag := not_not.mp ht
  by_cases he : q.left ≠ e.left
  · rw [if_pos he] at run
    have hs := Key.left_split (y := key e) ht' he
    let j := (q.left ^^^ e.left).val.log2
    have ha : core.num.U32.wrapping_add 32#u32 (u32 j) = ok (u32 (32+j)) := by
      rw [u32_wrap_add]; congr 2; exact (BitVec.ofNat_add 32 j).symm
    rw [log2_refines,bind_tc_ok,ha,bind_tc_ok] at run
    exact add _ (splitAt _ hs) run
  rw [if_neg he] at run
  have ha := he
  by_cases he : q.right ≠ e.right
  · rw [if_pos he,log2_refines,bind_tc_ok] at run
    exact add _ (splitAt _ (Key.right_split ht' (not_not.mp ha) he)) run
  · rw [if_neg he] at run; cases run; exact h

/-- Even a lookup that reuses an existing row preserves the full index.
The length guard reserves the high bit for leaf pointers. -/
theorem intern_canonical (h : Canon ys ms l tr root) (hq : q.Binary)
    (run : infer.intern ys ms l tr root q.tag q.left q.right = ok (.Ok id,zs,ns,m,tr',root')) :
    Canon zs ns m tr' root' := by
  obtain ⟨⟨_,_,_,_,_,_⟩,he,ht,hl,_⟩ := WP.spec_imp_exists
    (intern_preserves (tr := tr) (root := root) h.1 q.tag q.left q.right)
  rw [run] at he
  cases he
  refine ⟨ht,fun hs => ?_⟩
  obtain ⟨τ,wf⟩ := h.1
  exact intern_index wf (h.2 (hl.trans hs)) hq hs (hl.trans hs) run

end Patricia

end SimplicityCore.Verification.Infer
