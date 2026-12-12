import SimplicityCore.Verification.ElementsHeap

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Tx
open Simplicity (Hash256 ctx8Init ctx8Finalize)
open Simplicity.Tx Simplicity.Elements
open simplicity_core jets.elements jets.ctx8

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Rows := List Simplicity.Elements.Fee
def live (f : Fees) (n : Nat) : Rows := (f.val.take n).map fee
def weight (k : Hash256) (xs : Rows) := (xs.map fun x => if x.1 = k then x.2 else 0).sum

private theorem weight_zero {k xs} (h : k ∉ xs.map Prod.fst) : weight k xs = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact if_neg (fun e => h (List.mem_map.mpr ⟨x,hx,e⟩))

private structure Compact (xs ys : Rows) : Prop where
  sorted : ys.Pairwise (fun a b => key a.1 < key b.1)
  support : ∀ k, k ∈ ys.map Prod.fst ↔ k ∈ xs.map Prod.fst
  totals : ∀ y ∈ ys, y.2 = weight y.1 xs

private theorem weight_step (k : Hash256) (xs : Rows) (x : Simplicity.Elements.Fee) :
    weight k (xs ++ [x]) = weight k xs + if x.1 = k then x.2 else 0 := by
  simp [weight]

private theorem Compact.push {xs ys} (h : Compact xs ys) (x : Simplicity.Elements.Fee)
    (lt : ∀ y ∈ ys, key y.1 < key x.1) : Compact (xs ++ [x]) (ys ++ [x]) := by
  constructor
  · simpa only [List.pairwise_append,List.pairwise_singleton,true_and,List.mem_singleton,
      forall_eq] using And.intro h.sorted lt
  · intro k; simp only [List.map_append,List.mem_append,h.support]
  · intro y hy
    rw [weight_step]
    rcases List.mem_append.mp hy with hy|hy
    · rw [if_neg (fun e => (lt y hy).ne (congrArg key e.symm)),add_zero,h.totals y hy]
    · obtain rfl := List.mem_singleton.mp hy
      have miss : y.1 ∉ xs.map Prod.fst := by
        intro m
        obtain ⟨z,hz,e⟩ := List.mem_map.mp ((h.support _).mpr m)
        exact (lt z hz).ne (congrArg key e)
      rw [weight_zero miss,if_pos rfl,zero_add]

private theorem Compact.merge {xs ys x} (h : Compact xs (ys ++ [x])) (v : BitVec 64) :
    Compact (xs ++ [(x.1,v)]) (ys ++ [(x.1,x.2+v)]) := by
  obtain ⟨hs,_,hl⟩ := List.pairwise_append.mp h.sorted
  constructor
  · refine List.pairwise_append.mpr ⟨hs,List.pairwise_singleton _ _,?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact hl a ha x (by simp)
  · intro k
    have h' := h.support k
    simp only [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at h' ⊢
    tauto
  · intro y hy
    rw [weight_step]
    rcases List.mem_append.mp hy with hy|hy
    · rw [if_neg (fun e => (hl y hy x (by simp)).ne (congrArg key e.symm)),add_zero,
        h.totals y (List.mem_append_left _ hy)]
    · obtain rfl := List.mem_singleton.mp hy
      simp only [↓reduceIte,h.totals x (by simp)]

private theorem live_next (f : Fees) {i : Nat} (h : i < f.length) :
    live f (i+1) = live f i ++ [fee f.val[i]] := by
  rw [live,live,List.take_succ_eq_append_getElem h,List.map_append,List.map_singleton]

private theorem live_set (f : Fees) (i : Std.Usize) (x : jets.elements.Fee) (h : i.val < f.length) :
    live (f.set i x) (i.val+1) = live f i.val ++ [fee x] := by
  rw [live_next _ (by rw [Slice.set_length]; exact h)]
  simp only [live,Slice.set,Slice.setAtNat,List.take_set_of_le (le_refl _),List.getElem_set,↓reduceIte]

private theorem last_index (u : Std.Usize) :
    ∃ l, core.num.Usize.wrapping_sub u 1#usize = ok l ∧
      (if u.val = 0 then l.val = Usize.max else l.val+1 = u.val) := by
  by_cases z : u.val = 0
  · have eq : u = 0#usize := UScalar.eq_of_val_eq z
    subst u
    refine ⟨⟨(0#usize).bv - (1#usize).bv⟩,rfl,?_⟩
    rw [if_pos z]
    change ((0#usize).bv - (1#usize).bv).toNat = _
    rw [BitVec.toNat_sub,UScalar.bv_toNat,UScalar.bv_toNat,show (0#usize).val = 0 from rfl,
      show (1#usize).val = 1 from rfl,← size_bound]
    exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega)
  obtain ⟨l,e,v⟩ := size_sub u 1#usize (by change 1 ≤ _; omega)
  change l.val = u.val-1 at v
  exact ⟨l,e,by rw [if_neg z]; omega⟩

private def Remains (f g : Fees) (i : Nat) :=
  ∀ j, i ≤ j → g.val[j]? = f.val[j]?

private theorem remains_set {f g i} (h : Remains f g i) (k : Std.Usize) (hk : k.val ≤ i)
    (x : jets.elements.Fee) : Remains f (g.set k x) (i+1) := by
  intro j hj
  simp only [Slice.set,Slice.setAtNat,List.getElem?_set,if_neg (show k.val ≠ j by omega)]
  exact h j (by omega)

private theorem aggregate_ok (f : Fees) (n : Std.Usize) (hn : n.val ≤ f.length)
    (sorted : ∀ i j, i < j → j < n.val → keys f i ≤ keys f j) :
    aggregate f n ⦃ fun (u,g) => u.val ≤ g.length ∧ Compact (live f n.val) (live g u.val) ⦄ := by
  unfold aggregate aggregate_loop
  apply loop.spec_decr_nat (measure := fun (_,_,i) => n.val-i.val)
    (inv := fun (g,u,i) => g.length = f.length ∧ u.val ≤ i.val ∧ i.val ≤ n.val ∧
      Remains f g i.val ∧ Compact (live f i.val) (live g u.val))
  · rintro ⟨g,u,i⟩ ⟨len,ui,ine,rem,h⟩
    simp only [aggregate_loop.body,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,
      Slice.len_val]
    split
    case isFalse =>
      rw [show n.val = i.val by omega]
      rw [WP.spec_ok]; exact ⟨by change u.val ≤ g.length; omega,h⟩
    rename_i lt
    have hi := lt.trans_le hn
    have hg := hi.trans_eq len.symm
    have hu := ui.trans_lt hg
    have eq := rem i.val le_rfl
    rw [List.getElem?_eq_getElem hg,List.getElem?_eq_getElem hi,Option.some.injEq] at eq
    obtain ⟨j,ej,vj⟩ := usize_succ_of_index g i hg
    obtain ⟨l,el,vl⟩ := last_index u
    obtain ⟨w,ew,vw⟩ := size_add u 1#usize (hu.trans_le g.length_ineq)
    change w.val = u.val+1 at vw
    let x := fee f.val[i.val]
    have push (hl : ∀ a ∈ live g u.val, key a.1 < key x.1) :
        Compact (live f j.val) (live (g.set u f.val[i.val]) w.val) := by
      rw [vj,live_next _ hi,vw,live_set _ _ _ hu]; exact h.push x hl
    simp only [not_le.mpr hg,↓reduceIte,slice_index_usize_ok g i hg,eq,el,bind_tc_ok,ej,
      hu,slice_update_ok g u _ hu,ew]
    split
    · rename_i lg
      have lu : l.val+1 = u.val := by
        split at vl
        · have : g.length ≤ Usize.max := g.length_ineq; omega
        exact vl
      have last := live_next g lg
      rw [← lu,last] at h
      simp only [slice_index_usize_ok g l lg,bind_tc_ok]
      obtain ⟨z,ez,_,ze⟩ := WP.spec_imp_exists (cmp g.val[l.val].asset f.val[i.val].asset)
      simp only [ez,bind_tc_ok]
      change z = 0#i8 ↔ (fee g.val[l.val]).1 = x.1 at ze
      split
      · rename_i e
        have same := ze.mp e
        simp only [u64_wrap_add,Slice.index_mut_usize,slice_index_usize_ok g l lg,bind_tc_ok,uncurry,WP.spec_ok]
        refine ⟨⟨by rw [Slice.set_length]; exact len,by omega,by omega,
          by rw [vj]; exact remains_set rem l (by omega) _,?_⟩,by omega⟩
        rw [vj,live_next _ hi,← lu,live_set _ _ _ lg]
        have hm := h.merge x.2
        change Compact (live f i.val ++ [(x.1,x.2)])
          (live g l.val ++ [((fee g.val[l.val]).1,(fee g.val[l.val]).2+x.2)])
        rw [← same]; exact hm
      · rename_i ne
        have le : key (fee g.val[l.val]).1 ≤ key x.1 := by
          have mem := (h.support (fee g.val[l.val]).1).mp (by simp)
          simp only [live,List.map_map] at mem
          obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
          obtain ⟨k,hk,rfl⟩ := List.mem_take_iff_getElem.mp ha
          have sk := sorted k i.val (lt_of_lt_of_le hk (min_le_left _ _)) lt
          rw [keys_at f (lt_of_lt_of_le hk (min_le_right _ _)),keys_at f hi] at sk
          rw [← e]; exact sk
        have below := lt_of_le_of_ne le (fun e => ne (ze.mpr (key_inj e)))
        simp only [bind_tc_ok,uncurry,WP.spec_ok]
        refine ⟨⟨by rw [Slice.set_length]; exact len,by omega,by omega,
          by rw [vj]; exact remains_set rem u ui _,push ?_⟩,by omega⟩
        rw [← lu,last]
        intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact ((List.pairwise_append.mp h.sorted).2.2 _ ha _ (List.mem_singleton_self _)).trans below
        · obtain rfl := List.mem_singleton.mp ha; exact below
    · have z : u.val = 0 := by split at vl <;> omega
      simp only [bind_tc_ok,uncurry,WP.spec_ok]
      refine ⟨⟨by rw [Slice.set_length]; exact len,by omega,by omega,
        by rw [vj]; exact remains_set rem u ui _,push ?_⟩,by omega⟩
      simp [live,z]
  · exact ⟨rfl,le_rfl,Nat.zero_le _,fun _ _ => rfl,⟨by simp [live],fun _ => Iff.rfl,by simp [live]⟩⟩

private theorem row_refines (ds : Slice jets.elements.Datum) (o : ElementsOutputView) :
    fee_row o ⦃ fun f => fee f = feeRow (output ds o) ⦄ := by
  rcases o with ⟨a,v,n,s,e,r,p,q,d,i,k⟩
  induction a <;> induction v <;>
    simp only [fee_row,WP.spec_ok,fee,feeRow,output,confidential,value,EMPTY_FEE,zero_hash] <;> rfl

theorem prepare_fees_refines (ds : Slice jets.elements.Datum) (os : Slice ElementsOutputView) (f : Fees) :
    prepare_fees os f ⦃ fun (r,g) => match r with
      | .Err e => e = .OutOfBounds ∧ f.length < (feeRows (os.val.map (output ds))).length
      | .Ok u => u.val ≤ g.length ∧ FeeTable (os.val.map (output ds)) (live g u.val) ⦄ := by
  unfold prepare_fees prepare_fees_loop
  apply loop.spec_decr_nat (measure := fun (_,_,i) => os.length-i.val)
    (inv := fun (g,n,i) => g.length = f.length ∧ n.val ≤ g.length ∧
      live g n.val = feeRows ((os.val.take i.val).map (output ds)))
  · rintro ⟨g,n,i⟩ ⟨len,hg,he⟩
    simp only [prepare_fees_loop.body,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,
      Slice.len_val]
    split
    · rename_i lt
      obtain ⟨j,ej,vj⟩ := usize_succ_of_index os i lt
      simp only [slice_index_usize_ok os i lt,ej,bind_tc_ok]
      have step : feeRows ((os.val.take j.val).map (output ds)) =
          live g n.val ++ (if os.val[i.val].raw_fee then [feeRow (output ds os.val[i.val])] else []) := by
        rw [he,vj,List.take_succ_eq_append_getElem lt]
        simp only [feeRows,List.map_append,List.map_singleton,List.filter_append,List.filter_cons,
          List.filter_nil,output]
        split <;> rfl
      split
      · rename_i raw
        rw [if_pos raw] at step
        split
        · rename_i full
          refine (WP.spec_ok _).mpr ⟨rfl,?_⟩
          have e := congrArg List.length step
          simp only [live,List.length_map,List.length_take,min_eq_left hg,List.length_append,
            List.length_singleton] at e
          have h := congrArg List.length (congrArg (fun xs => feeRows (xs.map (output ds)))
            (List.take_append_drop j.val os.val))
          simp only [List.map_append,feeRows,List.filter_append,List.length_append] at h
          unfold feeRows at e ⊢
          omega
        rename_i space
        have h := Nat.lt_of_not_le space
        obtain ⟨w,ew,vw⟩ := size_add n 1#usize (h.trans_le g.length_ineq)
        change w.val = n.val+1 at vw
        apply WP.spec_bind (row_refines ds _); intro x hx
        simp only [slice_update_ok _ _ _ h,ew,bind_tc_ok,WP.spec_ok,Slice.set_length,vw,vj,live_set _ _ _ h,hx]
        rw [vj] at step
        exact ⟨⟨len,h,step.symm⟩,by omega⟩
      · rename_i miss
        rw [if_neg miss,List.append_nil] at step
        exact (WP.spec_ok _).mpr ⟨⟨len,hg,step.symm⟩,by change os.length-j.val < _; omega⟩
    · rename_i done
      rw [List.take_of_length_le (Nat.le_of_not_lt done)] at he
      apply WP.spec_bind (sort_fees_refines _ _ hg); rintro z ⟨lz,p,hs⟩
      apply WP.spec_bind (aggregate_ok _ _ (hg.trans_eq lz.symm) hs)
      rintro ⟨u,b⟩ ⟨bound,h⟩
      have perm : (live z n.val).Perm (feeRows (os.val.map (output ds))) := by
        rw [← he]; exact p.map fee
      exact (WP.spec_ok _).mpr ⟨bound,h.sorted.imp (fun e => (key_lt _ _).mpr e),
        fun k => (h.support k).trans (perm.map Prod.fst).mem_iff,fun x hx =>
          (h.totals x hx).trans (perm.map (fun a : Simplicity.Elements.Fee => if a.1 = x.1 then a.2 else 0)).sum_eq⟩
  · exact ⟨rfl,Nat.zero_le _,rfl⟩

/-- The half-open search interval contains every possible matching index.
Its length stays strictly below two to the power of the remaining steps. -/
theorem total_fee_refines (f : Fees) (n : Std.Usize) (k : Hash) (os : List Output)
    (hn : n.val ≤ f.length) (tab : FeeTable os (live f n.val)) :
    total_fee f n k ⦃ fun v => v.bv = totalFee os (bytesToHash256 k) ⦄ := by
  let a := bytesToHash256 k
  have mem (i : Nat) (hi : i < n.val) : fee (f.val[i]'(hi.trans_le hn)) ∈ live f n.val :=
    List.mem_map.mpr ⟨_,List.mem_take_iff_getElem.mpr ⟨i,lt_min hi (hi.trans_le hn),rfl⟩,rfl⟩
  have mono (i j : Nat) (ij : i < j) (hj : j < n.val) : keys f i < keys f j := by
    have len : (live f n.val).length = n.val := by simp [live,min_eq_left hn]
    have h := List.pairwise_iff_getElem.mp tab.1 i j (by omega) (by omega) ij
    simp only [live,List.getElem_map,List.getElem_take,key_lt] at h
    rw [keys_at f ((ij.trans hj).trans_le hn),keys_at f (hj.trans_le hn)]; exact h
  let inRange (l r : Nat) := ∀ i, i < n.val → keys f i = key a → l ≤ i ∧ i < r
  have miss (l r : Nat) (le : r ≤ l) (h : inRange l r) : (0#u64).bv = totalFee os a := by
    symm; apply weight_zero
    intro m
    have e := (tab.2.1 a).mpr m
    simp only [live,List.map_map] at e
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp e
    obtain ⟨i,hi,rfl⟩ := List.mem_take_iff_getElem.mp hx
    obtain ⟨il,ir⟩ := h i (lt_of_lt_of_le hi (min_le_left _ _)) (by
      rw [keys_at f (lt_of_lt_of_le hi (min_le_right _ _))]; exact congrArg key eq)
    omega
  unfold total_fee total_fee_loop
  apply loop.spec_decr_nat (measure := fun (_,_,s) => s.val)
    (inv := fun (l,r,s) => r.val ≤ n.val ∧ r.val-l.val < 2^s.val ∧ inRange l.val r.val)
  · rintro ⟨l,r,s⟩ ⟨rn,sz,inv⟩
    simp only [total_fee_loop.body,gt_iff_lt,UScalar.lt_equiv,show (0#u32).val = 0 from rfl,
      ge_iff_le,UScalar.le_equiv]
    split
    case isFalse =>
      rw [show s.val = 0 by omega,pow_zero] at sz
      exact (WP.spec_ok _).mpr (miss _ _ (by omega) inv)
    rename_i pos
    split
    · rename_i le; exact (WP.spec_ok _).mpr (miss _ _ le inv)
    rename_i lt
    obtain ⟨s',es,vs⟩ := u32_sub_ok (x := s) (y := 1#u32) pos
    change s'.val = s.val-1 at vs
    rw [show s.val = s'.val+1 by omega,pow_succ] at sz
    obtain ⟨d,ed,vd⟩ := size_sub r l (by omega)
    obtain ⟨b,eb,vb⟩ := half d
    have max : f.length ≤ Usize.max := f.length_ineq
    obtain ⟨m,em,vm⟩ := size_add l b (by omega)
    have mn : m.val < n.val := by omega
    have mf := mn.trans_le hn
    simp only [es,ed,eb,em,bind_tc_ok,slice_len_ok,Slice.len_val,not_le.mpr mf,↓reduceIte,
      slice_index_usize_ok f m mf]
    apply WP.spec_bind (cmp _ _); rintro z ⟨hz,ze⟩
    change z < 0#i8 ↔ key a < key (fee f.val[m.val]).1 at hz
    rw [← keys_at _ mf] at hz
    split
    · rename_i e
      rw [WP.spec_ok,ze.mp e]
      exact tab.2.2 _ (mem _ mn)
    rename_i ne
    split
    · rename_i e
      simp only [WP.spec_ok]
      refine ⟨⟨mn.le,by omega,fun i hi eq => ⟨(inv _ hi eq).1,?_⟩⟩,by omega⟩
      have kt := hz.mp e
      rw [← eq] at kt
      exact lt_of_not_ge fun le => kt.not_ge (le.eq_or_lt.elim (by intro t; rw [t]) (fun t => (mono _ _ t hi).le))
    rename_i ge
    have gt : keys f m.val < key a := lt_of_le_of_ne (le_of_not_gt (mt hz.mpr ge)) (by
      rw [keys_at f mf]; exact fun h => ne (ze.mpr (key_inj h.symm)))
    obtain ⟨j,ej,vj⟩ := size_add m 1#usize (mf.trans_le max)
    change j.val = m.val+1 at vj
    simp only [ej,bind_tc_ok,WP.spec_ok]
    refine ⟨⟨rn,by omega,fun i hi eq => ⟨?_,(inv _ hi eq).2⟩⟩,by omega⟩
    rw [← eq] at gt
    have : m.val < i := lt_of_not_ge fun le =>
      gt.not_ge (le.eq_or_lt.elim (by intro t; rw [t]) (fun t => (mono _ _ t mn).le))
    omega
  · exact ⟨le_rfl,by simpa using (hn.trans f.length_ineq).trans_lt size64,fun _ hi _ => ⟨Nat.zero_le _,hi⟩⟩

end SimplicityCore.Verification.Elements
