/- The Patricia leaves name exactly the live non-Unit type slots. -/
import SimplicityCore.Verification.InferTrie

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
end SimplicityCore.Verification.Infer
