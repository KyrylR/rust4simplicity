import SimplicityCore.Spec.Admission
import SimplicityCore.Verification.RadixPass
import SimplicityCore.Verification.Infer

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open simplicity_core

namespace SimplicityCore.Verification.Radix

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-! ### Maximal sharing of digests -/

section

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

end

/-! ### Wire identities and maximal sharing -/

open Simplicity.Admission
open SimplicityCore.Verification.Sha256 SimplicityCore.Verification.Merkle

abbrev Roots := Slice node.NodeRoots

def source (wire : Wire) (hidden : Digests) (map : Order) (roots : Roots) (i : Nat) :
    Option Identity := do
  let n ← wire.val[i]?
  if n.tag = codec.HIDDEN then
    let h ← hidden.val[n.left.val]?
    return .hidden (bytesToHash256 h)
  else
    let j ← map.val[i]?
    let r ← roots.val[j.val]?
    return .live (bytesToHash256 r.ihr)

variable {wire : Wire} {hidden : Digests} {map : Order} {roots : Roots}
    {n : Std.U32} {buf : Digests}

private def Collected (src : Nat → Option Identity) (xs : Digests) (i : Nat) :=
  ∃ id d, src i = some id ∧ xs.val[i]? = some d ∧ bytesToHash256 d = id.digest

private theorem collect (len : buf.length = n.val) (wire : Wire) (hidden : Digests)
    (map : Order) (roots : Roots) :
    infer.collect_wire_identities_into wire n hidden map roots buf
      ⦃ fun (s,xs) => (s = .Err .Workspace ∧
        ∃ i, i < n.val ∧ source wire hidden map roots i = none) ∨ s = .Ok () ∧ xs.length = n.val ∧
        ∀ i, i < n.val → Collected (source wire hidden map roots) xs i ⦄ := by
  let src := source wire hidden map roots
  simp only [infer.collect_wire_identities_into,lift,bind_tc_ok,infer.collect_wire_identities_into_loop]
  apply loop.spec_decr_nat (measure := fun (_,k) => k.val)
    (inv := fun (o,k) => k.val ≤ n.val ∧ o.length = n.val ∧
      ∀ i, i < n.val → k.val ≤ i → Collected src o i)
  · rintro ⟨o,k⟩ ⟨hk,ho,q⟩
    unfold infer.collect_wire_identities_into_loop.body
    dsimp only
    split
    · rename_i hp
      obtain ⟨i,ei,vi⟩ := pred_usize (n := k) hp
      have hi : i.val < o.length := by omega
      have next (d : Digest) (id : Identity) (hs : src i.val = some id)
          (hd : bytesToHash256 d = id.digest) :
          (i.val ≤ n.val ∧ (o.set i d).length = n.val ∧ ∀ j, j < n.val →
            i.val ≤ j → Collected src (o.set i d) j) ∧ i.val < k.val := by
        refine ⟨⟨by omega,by rw [Slice.set_length,ho],?_⟩,by omega⟩
        intro j hj ij
        unfold Collected; rw [Slice.set_val_eq]
        rcases ij.eq_or_lt with rfl | lt
        · exact ⟨id,d,hs,List.getElem?_set_self hi,hd⟩
        · rw [List.getElem?_set_ne lt.ne]
          exact q j hj (by omega)
      simp only [ei,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,
        not_le.mpr hi,↓reduceIte]
      split
      · rename_i missing
        exact (WP.spec_ok _).mpr (.inl ⟨rfl,i.val,by omega,by
          simp [source,List.getElem?_eq_none missing]⟩)
      rename_i hw
      have hw' := Nat.lt_of_not_ge hw
      simp only [slice_index_usize_ok wire i hw',bind_tc_ok,lift,U32.cast_Usize_val_eq]
      split
      · rename_i tag
        split
        · rename_i missing
          exact (WP.spec_ok _).mpr (.inl ⟨rfl,i.val,by omega,by
            simp [source,List.getElem?_eq_getElem hw',tag,List.getElem?_eq_none missing]⟩)
        rename_i hh
        have hh' := Nat.lt_of_not_ge hh
        obtain ⟨d,ed,hd⟩ := hidden_identity_hash_refines (hidden.val[wire.val[i.val].left.val]'hh')
        simp only [slice_index_eq hidden (U32.cast_Usize_val_eq _) hh',ed,bind_tc_ok,
          slice_update_ok o i d hi]
        apply (WP.spec_ok _).mpr
        apply next d (.hidden (bytesToHash256 (hidden.val[wire.val[i.val].left.val]'hh'))) _ (bytesToHash256_of_toBytesList hd)
        simp [src,source,List.getElem?_eq_getElem hw',tag,List.getElem?_eq_getElem hh']
      · rename_i tag
        split
        · rename_i missing
          exact (WP.spec_ok _).mpr (.inl ⟨rfl,i.val,by omega,by
            simp [source,List.getElem?_eq_getElem hw',tag,List.getElem?_eq_none missing]⟩)
        rename_i hm
        have hm' := Nat.lt_of_not_ge hm
        simp only [slice_index_usize_ok map i hm',bind_tc_ok]
        split
        · rename_i missing
          exact (WP.spec_ok _).mpr (.inl ⟨rfl,i.val,by omega,by
            simp [source,List.getElem?_eq_getElem hw',tag,List.getElem?_eq_getElem hm',List.getElem?_eq_none missing]⟩)
        rename_i hr
        have hr' := Nat.lt_of_not_ge hr
        simp only [slice_index_eq roots (U32.cast_Usize_val_eq _) hr',bind_tc_ok,
          slice_update_ok o i _ hi]
        apply (WP.spec_ok _).mpr
        apply next _ (.live (bytesToHash256 (roots.val[map.val[i.val].val]'hr').ihr)) _ rfl
        simp [src,source,List.getElem?_eq_getElem hw',tag,List.getElem?_eq_getElem hm',
          List.getElem?_eq_getElem hr']
    · rename_i hz
      change ¬ 0 < k.val at hz
      exact (WP.spec_ok _).mpr (.inr ⟨rfl,ho,fun i h => q i h (by omega)⟩)
  · dsimp only; rw [U32.cast_Usize_val_eq]; exact ⟨le_rfl,len,fun _ h g => absurd g (not_le.mpr h)⟩

private theorem injective : Function.Injective bytesToHash256 := by
  intro x y e
  have p := congrArg Simplicity.Hash256.toBytes e
  rw [bytesToHash256_toBytes,bytesToHash256_toBytes,toBytesList,toBytesList] at p
  apply Subtype.ext
  simpa only [List.map_map,show (fun b : BitVec 8 => (⟨b⟩ : Std.U8)) ∘ UScalar.bv = id from rfl,List.map_id] using
    congrArg (List.map (fun b : BitVec 8 => (⟨b⟩ : Std.U8))) p

def Identities (wire : Wire) (hidden : Digests) (map : Order) (roots : Roots)
    {count : Nat} (ids : Fin count → Identity) :=
  ∀ i, source wire hidden map roots i.val = some (ids i)

private theorem collected_verdict {xs : Digests} {s : core.result.Result Unit infer.InferError}
    {m : Nat} (h : xs.length = m)
    (c : ∀ i, i < m → Collected (source wire hidden map roots) xs i) (v : Verdict xs s) :
    ∃ ids : Fin m → Identity, Identities wire hidden map roots ids ∧
      (s = .Ok () → MaximalSharing ids) ∧
      (s = .Err .SharingNotMaximal → ∃ i j, i ≠ j ∧ (ids i).digest = (ids j).digest) := by
  subst m
  have eq (i : Fin xs.length) : ∃ id, source wire hidden map roots i.val = some id ∧
      bytesToHash256 (atIndex xs i) = id.digest := by
    obtain ⟨id,d,es,ed,hd⟩ := c i.val i.isLt
    rw [List.getElem?_eq_getElem i.isLt,Option.some.injEq] at ed
    exact ⟨id,es,by rw [← hd,← ed]; rfl⟩
  choose ids h₁ h₂ using eq
  refine ⟨ids,h₁,fun hs i j ne e => v.1 hs i j ne (injective ?_),fun hs => ?_⟩
  · rw [h₂,h₂,e]
  · obtain ⟨i,j,ne,e⟩ := v.2 hs
    exact ⟨i,j,ne,by rw [← h₂,← h₂,e]⟩

theorem check_wire_sharing_refines {work work' : Order} {out : Digests}
    {s : core.result.Result Unit infer.InferError}
    (run : infer.check_wire_sharing wire n hidden map roots buf work = ok (s,out,work'))
    (tested : s ≠ .Err .Workspace) :
    ∃ ids : Fin n.val → Identity, Identities wire hidden map roots ids ∧
      (s = .Ok () → MaximalSharing ids) ∧
      (s = .Err .SharingNotMaximal → ∃ i j, i ≠ j ∧ (ids i).digest = (ids j).digest) := by
  simp only [infer.check_wire_sharing,lift,bind_tc_ok,slice_len_ok,gt_iff_lt,UScalar.lt_equiv,
    Slice.len_val,U32.cast_Usize_val_eq] at run
  split at run
  · cases run; exact (tested rfl).elim
  rename_i hb
  split at run
  · cases run; exact (tested rfl).elim
  obtain ⟨⟨⟨head,tail⟩,back⟩,esp,run⟩ := bind_success run
  have len : head.length = n.val := by
    simp only [core.slice.Slice.split_at_mut,rust_primitives.slice.slice_split_at_mut,
      Aeneas.Std.core.slice.Slice.split_at_mut,U32.cast_Usize_val_eq,Nat.le_of_not_lt hb,
      ↓reduceDIte,bind_tc_ok,Std.uncurry] at esp
    cases esp
    simp only [Slice.length,List.splitAt_eq,List.length_take,
      Nat.min_eq_left (Nat.le_of_not_lt hb)]
  obtain ⟨⟨res,xs⟩,ec,run⟩ := bind_success run
  obtain ⟨_,ec',h⟩ := WP.spec_imp_exists (collect len wire hidden map roots)
  rw [ec,ok.injEq] at ec'
  subst_vars
  rcases h with ⟨rfl,_⟩ | ⟨rfl,hx,c⟩
  · cases run; exact (tested rfl).elim
  obtain ⟨⟨⟨a,b⟩,_⟩,_,run⟩ := bind_success run
  obtain ⟨⟨r,_,_⟩,er,run⟩ := bind_success run
  cases run
  obtain ⟨_,er',v⟩ := WP.spec_imp_exists (check_maximal_sharing_into_refines xs a b)
  rw [er,ok.injEq] at er'
  subst_vars
  exact collected_verdict hx c v


private theorem split_order (work : Order) (room : 2*n.val ≤ work.length) :
    ∃ a b back, core.slice.Slice.split_at_mut work (UScalar.cast .Usize n) =
      ok ((a,b),back) ∧ n.val ≤ a.length ∧ n.val ≤ b.length := by
  have h : n.val ≤ work.length := by omega
  simp only [core.slice.Slice.split_at_mut,rust_primitives.slice.slice_split_at_mut,
    Aeneas.Std.core.slice.Slice.split_at_mut,U32.cast_Usize_val_eq,h,↓reduceDIte,
    bind_tc_ok,Std.uncurry]
  refine ⟨_,_,_,rfl,?_⟩
  simp only [Slice.length,List.splitAt_eq,List.length_take,List.length_drop]
  change 2*n.val ≤ work.val.length at room
  omega

/-- The extracted entry point is called `check_wire_sharing`. The workspace
splits into two disjoint order slices. Every referenced identity must exist. -/
theorem verify_wire_sharing_into_iff {work : Order} {ids : Fin n.val → Identity}
    (valid : Identities wire hidden map roots ids) (size : n.val ≤ codec.DAG_LEN_MAX.val)
    (space : n.val ≤ buf.length) (room : 2*n.val ≤ work.length) :
    infer.check_wire_sharing wire n hidden map roots buf work
      ⦃ fun (s,_,_) => ExactVerdict (MaximalSharing ids) s ⦄ := by
  obtain ⟨⟨s,out,rest⟩,run,_⟩ := WP.spec_imp_exists
    (SimplicityCore.Verification.Infer.check_wire_sharing_total wire n hidden map roots buf work)
  refine WP.exists_imp_spec ⟨_,run,?_⟩
  simp only [infer.check_wire_sharing,lift,bind_tc_ok,slice_len_ok,gt_iff_lt,UScalar.lt_equiv,
    Slice.len_val,U32.cast_Usize_val_eq,not_lt.mpr space,not_lt.mpr (show n.val ≤ work.length by omega),
    ↓reduceIte] at run
  obtain ⟨⟨⟨head,tail⟩,back⟩,esp,run⟩ := bind_success run
  have len : head.length = n.val := by
    simp only [core.slice.Slice.split_at_mut,rust_primitives.slice.slice_split_at_mut,
      Aeneas.Std.core.slice.Slice.split_at_mut,U32.cast_Usize_val_eq,space,
      ↓reduceDIte,bind_tc_ok,Std.uncurry] at esp
    cases esp
    simp only [Slice.length,List.splitAt_eq,List.length_take,Nat.min_eq_left space]
  obtain ⟨⟨res,xs⟩,ec,run⟩ := bind_success run
  obtain ⟨_,ec',h⟩ := WP.spec_imp_exists (collect len wire hidden map roots)
  rw [ec,ok.injEq] at ec'
  subst_vars
  rcases h with ⟨_,i,hi,e⟩ | ⟨rfl,hx,c⟩
  · have v := valid ⟨i,hi⟩; rw [show source wire hidden map roots i = _ from v] at e; contradiction
  obtain ⟨⟨⟨a,b⟩,bk⟩,es,run⟩ := bind_success run
  obtain ⟨a',b',_,eb,ha,hb⟩ := split_order work room
  rw [es,ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at eb
  rcases eb with ⟨⟨rfl,rfl⟩,rfl⟩
  obtain ⟨⟨r',u',v'⟩,er',run⟩ := bind_success run
  obtain ⟨⟨r,u,v⟩,er,q⟩ := WP.spec_imp_exists
    (check_maximal_sharing_into_iff (a := a) (b := b) (xs := xs)
      (hx.trans_le size) (hx.trans_le ha) (hx.trans_le hb))
  rw [er,ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at er'
  rcases er' with ⟨rfl,rfl,rfl⟩
  cases run
  have eq (i : Fin n.val) : bytesToHash256 (atIndex xs (i.cast hx.symm)) = (ids i).digest := by
    obtain ⟨id,d,es,ed,hd⟩ := c i.val i.isLt
    rw [valid i,Option.some.injEq] at es
    rw [List.getElem?_eq_getElem (i.isLt.trans_eq hx.symm),Option.some.injEq] at ed
    rw [es,← hd,← ed]; rfl
  have iff : MaximalSharing ids ↔ PairwiseDistinct xs := by
    constructor
    · intro h i j ne e
      apply h (i.cast hx) (j.cast hx) (fun g => ne (Fin.ext (Fin.mk.inj g)))
      rw [← eq,← eq]
      exact congrArg bytesToHash256 e
    · intro h i j ne e
      apply h (i.cast hx.symm) (j.cast hx.symm) (fun g => ne (Fin.ext (Fin.mk.inj g)))
      apply injective; rw [eq,eq,e]
  rw [propext iff]; exact q

end SimplicityCore.Verification.Radix
