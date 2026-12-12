import SimplicityCore.Spec.Admission
import SimplicityCore.Verification.RadixCheck

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open simplicity_core

namespace SimplicityCore.Verification.Radix

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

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
      ⦃ fun (s,xs) => s = .Err .Workspace ∨ s = .Ok () ∧ xs.length = n.val ∧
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
      · exact (WP.spec_ok _).mpr (.inl rfl)
      rename_i hw
      have hw' := Nat.lt_of_not_ge hw
      simp only [slice_index_usize_ok wire i hw',bind_tc_ok,lift,U32.cast_Usize_val_eq]
      split
      · rename_i tag
        split
        · exact (WP.spec_ok _).mpr (.inl rfl)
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
        · exact (WP.spec_ok _).mpr (.inl rfl)
        rename_i hm
        have hm' := Nat.lt_of_not_ge hm
        simp only [slice_index_usize_ok map i hm',bind_tc_ok]
        split
        · exact (WP.spec_ok _).mpr (.inl rfl)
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
  rcases h with rfl | ⟨rfl,hx,c⟩
  · cases run; exact (tested rfl).elim
  obtain ⟨⟨⟨a,b⟩,_⟩,_,run⟩ := bind_success run
  obtain ⟨⟨r,_,_⟩,er,run⟩ := bind_success run
  cases run
  obtain ⟨_,er',v⟩ := WP.spec_imp_exists (check_maximal_sharing_into_refines xs a b)
  rw [er,ok.injEq] at er'
  subst_vars
  exact collected_verdict hx c v

end SimplicityCore.Verification.Radix
