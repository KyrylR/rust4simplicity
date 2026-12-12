import SimplicityCore.Verification.RadixPass

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open simplicity_core

namespace SimplicityCore.Verification.Radix

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {xs : Digests} (small : xs.length < 2^32)

include small in
private theorem init (a : Order) :
    infer.check_maximal_sharing_into_loop0 a (Slice.len xs)
      ⦃ fun (o,s) => s = .Err .Workspace ∧ a.length < xs.length ∨ s = .Ok () ∧ Ordered xs o 32 ⦄ := by
  unfold infer.check_maximal_sharing_into_loop0
  apply loop.spec_decr_nat (measure := fun (_,n) => n.val)
    (inv := fun (o,n) => o.length = a.length ∧ n.val ≤ xs.length ∧ ∀ i : Fin xs.length,
      n.val ≤ i.val → Entry o i.val i.val)
  · rintro ⟨o,n⟩ ⟨len,hn,p⟩
    unfold infer.check_maximal_sharing_into_loop0.body
    dsimp only
    split
    · rename_i hp
      obtain ⟨i,ei,vi⟩ := pred_usize (n := n) hp
      simp only [ei,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,lift]
      split
      · rename_i short; exact (WP.spec_ok _).mpr (.inl ⟨rfl,by omega⟩)
      · rename_i h
        have hi := Nat.lt_of_not_ge h
        simp only [slice_update_ok o i _ hi,bind_tc_ok,WP.spec_ok]
        refine ⟨⟨(Slice.set_length ..).trans len,by omega,?_⟩,by omega⟩
        intro j hj
        rcases hj.eq_or_lt with e | h'
        · rw [← e]; exact put hi rfl (by omega)
        · exact keep h'.ne (p j (by omega))
    · rename_i h
      change ¬ 0 < n.val at h
      apply (WP.spec_ok _).mpr
      exact .inr ⟨rfl,Equiv.refl _,fun _ _ _ _ _ _ b hb => by omega,fun i => p i (by omega)⟩
  · dsimp only; rw [Slice.len_val]; exact ⟨rfl,le_rfl,fun i h => by omega⟩

include small in
private theorem sort {a : Order} (b : Order) (h : Ordered xs a 32) :
    infer.check_maximal_sharing_into_loop1 xs a b 16#u32
      ⦃ fun (o,_,s) => s = .Err .Workspace ∧ b.length < xs.length ∨ s = .Ok () ∧ Ordered xs o 0 ⦄ := by
  unfold infer.check_maximal_sharing_into_loop1
  apply loop.spec_decr_nat (measure := fun (_,_,n) => n.val)
    (inv := fun (u,v,n) => (xs.length ≤ v.length ∨ b.length < xs.length) ∧ n.val ≤ 16 ∧ Ordered xs u (n.val*2))
  · rintro ⟨u,v,n⟩ ⟨space,hn,p⟩
    have fits {o : Order} {r} (q : Ordered xs o r) : xs.length ≤ o.length := by
      by_contra! short
      obtain ⟨_,_,entries⟩ := q
      obtain ⟨x,h,_⟩ := entries ⟨o.length,short⟩
      simp only [List.getElem?_eq_none (show o.val.length ≤ o.length from le_rfl)] at h
      contradiction
    unfold infer.check_maximal_sharing_into_loop1.body
    dsimp only
    split
    · rename_i hp
      change 0 < n.val at hp
      obtain ⟨m,em,vm⟩ := u32_sub_ok (x := n) (y := 1#u32) hp
      change m.val = n.val-1 at vm
      have mul : core.num.U32.wrapping_mul m 2#u32 = ok (u32 (m.val*2)) :=
        congrArg ok (UScalar.eq_of_val_eq (BitVec.toNat_mul ..))
      let k := u32 (m.val*2)
      let l := u32 (k.val+1)
      have vk : k.val = m.val*2 := val32 (by omega)
      have vl : l.val = k.val+1 := val32 (by omega)
      rw [show n.val*2 = l.val+1 by omega] at p
      obtain ⟨⟨s,r⟩,er,hr⟩ := WP.spec_imp_exists
        (radix_pass small v (byte := l) (by omega) p)
      unfold l k at er
      simp only [em,mul,inc32,bind_tc_ok,er]
      rcases hr with ⟨rfl,short⟩ | ⟨rfl,g⟩
      · exact (WP.spec_ok _).mpr (.inl ⟨rfl,by omega⟩)
      · rw [vl] at g
        apply WP.spec_bind (radix_pass small u (byte := k) (by omega) g)
        rintro ⟨s,w⟩ hx
        cases s with
        | Err err =>
          have short : u.length < xs.length := by rcases hx with h|h; exact h.2; cases h.1
          exact ((not_lt.mpr (fits p)) short).elim
        | Ok a =>
          have f : Ordered xs w k.val := by simpa using hx
          rw [vk] at f
          exact (WP.spec_ok _).mpr ⟨⟨.inl (fits g),show m.val ≤ 16 by omega,f⟩,show m.val < n.val by omega⟩
    · rename_i hz
      have he := Nat.eq_zero_of_not_pos (show ¬ 0 < n.val from hz)
      rw [he,Nat.zero_mul] at p
      exact (WP.spec_ok _).mpr (.inr ⟨rfl,p⟩)
  · exact ⟨le_or_gt _ _,by decide,h⟩

private theorem digest_eq (a b : Digest) :
    core.Array.Insts.CoreCmpPartialEqArray.eq core.U8.Insts.CoreCmpPartialEqU8 a b
      ⦃ fun r => r = true ↔ a = b ⦄ := by
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  apply loop.spec_decr_nat (measure := fun i => 32 - i.val)
    (inv := fun i => ∀ j, j < i.val → a.val[j]? = b.val[j]?)
  · intro i p
    unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
    split
    · rename_i hi
      change i.val < 32 at hi
      have ha : i.val < a.val.length := by rw [Array.length_eq]; exact hi
      have hb : i.val < b.val.length := by rw [Array.length_eq]; exact hi
      simp only [rust_primitives.slice.array_index,core.U8.Insts.CoreCmpPartialEqU8,
        slice_index_usize_ok (Array.to_slice a) i ha,slice_index_usize_ok (Array.to_slice b) i hb,bind_tc_ok,beq_iff_eq]
      split
      · rename_i eq
        obtain ⟨k,ek,vk⟩ := usize_add_ok (x := i) (y := 1#usize)
          (usize_small_le_max (by change i.val+1 ≤ 4294967295; omega))
        change k.val = i.val+1 at vk
        simp only [ek,bind_tc_ok,WP.spec_ok]
        refine ⟨?_,by omega⟩
        intro j hj
        by_cases e : j = i.val
        · subst j; rw [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]; exact congrArg some eq
        · exact p j (by omega)
      · rename_i ne
        apply (WP.spec_ok _).mpr
        exact ⟨by simp,fun e => by subst b; exact False.elim (ne rfl)⟩
    · rename_i hi
      change ¬ i.val < 32 at hi
      apply (WP.spec_ok _).mpr
      refine ⟨fun _ => Subtype.ext (List.ext_getElem (by rw [Array.length_eq,Array.length_eq]) ?_),fun _ => rfl⟩
      intro j ha hb
      have q := p j (by rw [Array.length_eq] at ha; change j < 32 at ha; omega)
      rwa [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,Option.some.injEq] at q
  · exact fun j h => False.elim (Nat.not_lt_zero j h)

private theorem together {σ : Equiv.Perm (Fin xs.length)} (g : Grouped xs σ 0)
    {i j l} (h : i ≤ j) (h' : j ≤ l) (e : atIndex xs (σ i) = atIndex xs (σ l)) :
    atIndex xs (σ i) = atIndex xs (σ j) := by
  have q := g i j l h h' (fun b _ => by unfold digit; simp only [e])
  apply Subtype.ext
  apply List.ext_getElem (by rw [Array.length_eq,Array.length_eq])
  intro k hk _
  rw [Array.length_eq] at hk
  exact UScalar.eq_of_val_eq (q ⟨k,hk⟩ (Nat.zero_le _))

def PairwiseDistinct (xs : Digests) := ∀ i j, i ≠ j → atIndex xs i ≠ atIndex xs j

def ExactVerdict (P : Prop) (s : core.result.Result Unit infer.InferError) :=
  (s = .Ok () ↔ P) ∧ (s = .Err .SharingNotMaximal ↔ ¬ P)

def Verdict (xs : Digests) (s : core.result.Result Unit infer.InferError) :=
  (s = .Ok () → ∀ i j, i ≠ j → atIndex xs i ≠ atIndex xs j) ∧
  (s = .Err .SharingNotMaximal → ∃ i j, i ≠ j ∧ atIndex xs i = atIndex xs j)

private theorem scan {a : Order} (ha : Ordered xs a 0) :
    infer.check_maximal_sharing_into_loop2 xs a (Slice.len xs) .None ⦃ ExactVerdict (PairwiseDistinct xs) ⦄ := by
  obtain ⟨σ,g,p⟩ := ha
  let f := atIndex xs ∘ σ
  let nd := fun n : Nat => ∀ i j : Fin xs.length, n ≤ i.val → i < j → f i ≠ f j
  unfold infer.check_maximal_sharing_into_loop2
  apply loop.spec_decr_nat (measure := fun (n,_) => n.val)
    (inv := fun (n,prev) => nd n.val ∧ match prev with
      | .None => n.val = xs.length
      | .Some x => ∃ j, n.val = j.val ∧ x = f j)
  · rintro ⟨n,prev⟩ ⟨q,h⟩
    unfold infer.check_maximal_sharing_into_loop2.body
    dsimp only
    split
    · rename_i hp
      obtain ⟨i,ei,vi⟩ := pred_usize (n := n) hp
      have hi : i.val < xs.length := by
        cases prev with
        | none => dsimp only at h; omega
        | some x => obtain ⟨j,e,_⟩ := h; omega
      let u : Fin xs.length := ⟨_,hi⟩
      obtain ⟨hr,v,ev,vv⟩ := Entry.read (i := i) (p u)
      have hv := (U32.cast_Usize_val_eq v).trans vv
      have hv' := hv.trans_lt (σ u).isLt
      have read : Slice.index_usize xs (UScalar.cast .Usize v) = ok (f u) :=
        slice_index_eq xs hv (σ u).isLt
      simp only [ei,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,
        not_le.mpr hr,ev,lift,not_le.mpr hv',read,↓reduceIte]
      have next (d : nd i.val) : (nd i.val ∧ ∃ j, i.val = j.val ∧ f u = f j) ∧ i.val < n.val :=
        ⟨⟨d,u,rfl,rfl⟩,by omega⟩
      cases prev with
      | none =>
        dsimp only at h
        exact (WP.spec_ok _).mpr (next (fun l r hl lr => by omega))
      | some x =>
        obtain ⟨j,ej,hx⟩ := h
        have uj : u < j := Fin.lt_def.mpr (show i.val < j.val by omega)
        apply WP.spec_bind (digest_eq (f u) x)
        intro r er
        rw [hx] at er
        split
        · rename_i yes
          have dup : ¬ PairwiseDistinct xs := fun d => d _ _ (σ.injective.ne uj.ne) (er.mp yes)
          exact (WP.spec_ok _).mpr (by simp [ExactVerdict,dup])
        · rename_i no
          apply (WP.spec_ok _).mpr
          apply next
          intro l r hl lr eq
          rcases hl.eq_or_lt with he | he
          · have hul : u = l := Fin.ext he
            subst l
            have hjr : j ≤ r := by change ⟨i.val,hi⟩ < r at lr; omega
            exact no (er.mpr (together g uj.le hjr eq))
          · exact q l r (by omega) lr eq
    · rename_i hz
      have hn := Nat.eq_zero_of_not_pos (show ¬ 0 < n.val from hz)
      rw [hn] at q
      apply (WP.spec_ok _).mpr
      suffices d : PairwiseDistinct xs by simp [ExactVerdict,d]
      intro i j ne eq
      obtain ⟨i,rfl⟩ := σ.surjective i
      obtain ⟨j,rfl⟩ := σ.surjective j
      rcases lt_or_gt_of_ne (fun e => ne (congrArg σ e)) with lt | gt
      · exact q i j (Nat.zero_le _) lt eq
      · exact q j i (Nat.zero_le _) gt eq.symm
  · dsimp only; rw [Slice.len_val]; exact ⟨fun i _ h => by omega,rfl⟩

private theorem check (xs : Digests) (a b : Order) :
    infer.check_maximal_sharing_into xs a b ⦃ fun (s,_,_) => Verdict xs s ∧
      (xs.length ≤ codec.DAG_LEN_MAX.val → xs.length ≤ a.length → xs.length ≤ b.length →
        ExactVerdict (PairwiseDistinct xs) s) ⦄ := by
  simp only [infer.check_maximal_sharing_into,slice_len_ok,bind_tc_ok,lift,
    gt_iff_lt,UScalar.lt_equiv,U32.cast_Usize_val_eq,Slice.len_val]
  split
  · rename_i h; exact (WP.spec_ok _).mpr ⟨⟨by simp,by simp⟩,fun le => absurd h (not_lt.mpr le)⟩
  · rename_i hn
    have small : xs.length < 2^32 :=
      (Nat.le_of_not_gt hn).trans_lt codec.DAG_LEN_MAX.hBounds
    apply WP.spec_bind (init small a)
    rintro ⟨u,s⟩ h
    cases s with
    | Err e =>
      obtain ⟨he,short⟩ : e = .Workspace ∧ a.length < xs.length := by simpa using h
      exact (WP.spec_ok _).mpr ⟨⟨by simp,by simp [he]⟩,fun _ le => absurd short (not_lt.mpr le)⟩
    | Ok _ =>
      apply WP.spec_bind (sort small b (a := u) (by simpa using h))
      rintro ⟨v,w,t⟩ p
      cases t with
      | Err e =>
        obtain ⟨he,short⟩ : e = .Workspace ∧ b.length < xs.length := by simpa using p
        exact (WP.spec_ok _).mpr ⟨⟨by simp,by simp [he]⟩,fun _ _ le => absurd short (not_lt.mpr le)⟩
      | Ok _ =>
        apply WP.spec_bind (scan (xs := xs) (a := v) (by simpa using p))
        intro r q
        apply (WP.spec_ok _).mpr
        refine ⟨⟨q.1.mp,fun e => ?_⟩,fun _ _ _ => q⟩
        by_contra! h; exact q.2.mp e h

theorem check_maximal_sharing_into_refines (xs : Digests) (a b : Order) :
    infer.check_maximal_sharing_into xs a b ⦃ fun (s,_,_) => Verdict xs s ⦄ := by
  obtain ⟨⟨s,u,v⟩,h,q⟩ := WP.spec_imp_exists (check xs a b)
  exact WP.exists_imp_spec ⟨_,h,q.1⟩

theorem check_maximal_sharing_into_iff {a b : Order} (size : xs.length ≤ codec.DAG_LEN_MAX.val)
    (ha : xs.length ≤ a.length) (hb : xs.length ≤ b.length) :
    infer.check_maximal_sharing_into xs a b
      ⦃ fun (s,_,_) => ExactVerdict (PairwiseDistinct xs) s ⦄ := by
  obtain ⟨⟨s,u,v⟩,h,q⟩ := WP.spec_imp_exists (check xs a b)
  exact WP.exists_imp_spec ⟨_,h,q.2 size ha hb⟩

end SimplicityCore.Verification.Radix
