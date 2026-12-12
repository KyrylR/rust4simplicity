import SimplicityCore.Verification.Consensus

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification
open simplicity_core

namespace SimplicityCore.Verification.Admission

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

open Simplicity (Term Ty)
open Simplicity.StaticAnalysis (JetCost)
open Simplicity.Admission Node Types Analysis

variable {J : Ty → Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
  {jetId : ∀ {A B}, J A B → Std.U32} {jc : JetCost J}
  {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
  {len : Nat} {τ : Fin len → Ty} {ns : Slice node.Node} {roots : Slice node.NodeRoots}
  {si ti : Fin ns.length → Fin len} {terms : ∀ i, Term J (τ (si i)) (τ (ti i))}
  {costs : Slice Std.U32} {rows : Slice admission.Bounds} {bits : Std.U32}

private theorem fold_cast {A A' B B'} (p : A = A') (q : B = B') (t : Term J A B) :
    fold bits.val jc (castTerm p q t) = fold bits.val jc t := by cases p; cases q; rfl

private theorem child_eq {i : Std.Usize} {x : Std.U32}
    (hi : x.val < i.val) (hr : i.val ≤ rows.length) :
    admission.child rows i (UScalar.cast .Usize x) true =
      ok (.Ok (rows.val[x.val]'(hi.trans_le hr))) := by
  simp only [admission.child,ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,
    slice_len_ok,bind_tc_ok,Slice.len_val,not_le.mpr hi,not_le.mpr (hi.trans_le hr),
    ↓reduceIte,slice_index_eq rows (U32.cast_Usize_val_eq _) (hi.trans_le hr)]

private theorem fetch {i : Std.Usize} {x : Std.U32}
    (hi : x.val < i.val) (hr : i.val ≤ rows.length) (p : Bool) :
    admission.child rows i (UScalar.cast .Usize x) p =
      ok (.Ok (if p then rows.val[x.val]'(hi.trans_le hr) else admission.HIDDEN_BOUNDS)) := by
  cases p
  · rfl
  · exact child_eq hi hr

private theorem finish {op x y b : Std.U32} {l r : admission.Bounds} {z : Bounds}
    (h : combine bits.val (shape op) (bounds l) (bounds r) x.val y.val b.val = z) :
    ∃ v, (do let w ← admission.combine op l r x y b bits
             ok (core.result.Result.Ok w : core.result.Result _ admission.AdmissionError)) =
           ok (.Ok v) ∧ bounds v = z := by
  obtain ⟨v,e,hv⟩ := combine_refines op l r x y b bits
  exact ⟨v,by rw [e,bind_tc_ok],hv.trans h⟩

private theorem step_refines
    (hw : WfNodeArena jr jetId tys tmrs len τ ns roots ns.length si ti terms)
    (hj : JetCostsWf jetId jc costs)
    {i : Std.Usize} (hi : i.val < ns.length) (hr : i.val ≤ rows.length)
    (prev : ∀ k (hk : k < i.val), bounds (rows.val[k]'(hk.trans_le hr)) =
      fold bits.val jc (terms ⟨k,hk.trans hi⟩))
    {nd : node.Node} {s t : Fin len} {tm : Term J (τ s) (τ t)}
    (hn : ns.val[i.val] = nd) (hs : nd.src_ty.val = s.val) (ht : nd.tgt_ty.val = t.val)
    (live : nd.op ≠ node.OP_FAIL)
    (hop : NodeOpWf jetId τ i.val (fun k hk => si ⟨k,hk.trans hi⟩)
      (fun k hk => ti ⟨k,hk.trans hi⟩) (fun k hk => terms ⟨k,hk.trans hi⟩) nd s t tm) :
    ∃ v, admission.step tys ns costs rows i bits = ok (.Ok v) ∧ bounds v = fold bits.val jc tm := by
  have src := s.isLt.trans_le hw.wf_ty.len_le_tys
  have tgt := t.isLt.trans_le hw.wf_ty.len_le_tys
  have get : Slice.index_usize ns i = ok nd := by rw [slice_index_usize_ok ns i hi,hn]
  simp only [admission.step,slice_len_ok,bind_tc_ok,lift,ge_iff_le,UScalar.le_equiv,
    U32.cast_Usize_val_eq,Slice.len_val,not_le.mpr hi,↓reduceIte,get,hs,ht,
    not_le.mpr src,not_le.mpr tgt]
  cases hop
  case fail op _ _ _ => exact False.elim (live op)
  case' iden op _ _ _ | unit op _ _ _ => rw [op]
  case' jet j op _ _ aux => rw [op]
  case' injl l _ _ _ op _ _ | injr l _ _ _ op _ _ | take l _ _ _ op _ _ | drop l _ _ _ op _ _
      | assertl l _ _ _ _ _ _ _ op _ _ | assertr l _ _ _ _ _ _ _ op _ _ =>
    rw [op]
    simp only [fetch l hr,bind_tc_ok]
  case' comp l r _ _ _ op _ | disconnect l r B C D hsrc htgt _ _ _ op _
      | «case» l r _ _ _ _ _ _ _ _ op _ | pair l r _ _ _ op _ =>
    rw [op]
    simp only [fetch l hr,fetch r hr,bind_tc_ok]
  case' witness op _ | word hword op _ => rw [op]
  all_goals
    simp +decide only [
      node.OP_IDEN,node.OP_UNIT,node.OP_INJL,node.OP_INJR,node.OP_TAKE,node.OP_DROP,
      node.OP_COMP,node.OP_CASE,node.OP_ASSERTL,node.OP_ASSERTR,node.OP_PAIR,node.OP_DISCONNECT,
      node.OP_WITNESS,node.OP_WORD,node.OP_JET,bind_tc_ok,
      slice_index_eq tys ((U32.cast_Usize_val_eq _).trans hs) src,
      slice_index_eq tys ((U32.cast_Usize_val_eq _).trans ht) tgt,fold_cast,fold]
  case jet =>
    obtain ⟨hj,hcost⟩ := hj j
    simp only [aux,not_le.mpr hj,↓reduceIte,slice_index_eq costs (U32.cast_Usize_val_eq _) hj,
      bind_tc_ok]
    apply finish
    rw [← hcost]
    simp +decide only [↓reduceIte,shape,node.OP_PAIR,node.OP_COMP,node.OP_DISCONNECT]
    try unfold admission.HIDDEN_BOUNDS admission.ZERO
    rfl
  case' word => rw [congrArg Ty.bitSize hword]
  case' comp | disconnect =>
    have li := l.trans hi
    let k : Fin ns.length := ⟨_,li⟩
    obtain ⟨a,c,_⟩ := hw.entry_wf k
    have mid := (ti k).isLt.trans_le hw.wf_ty.len_le_tys
    dsimp only [k] at a c mid
    simp only [not_le.mpr li,↓reduceIte,slice_index_eq ns (U32.cast_Usize_val_eq _) li,
      bind_tc_ok,c,not_le.mpr mid,slice_index_eq tys ((U32.cast_Usize_val_eq _).trans c) mid]

  case' disconnect =>
    obtain ⟨tag,wm,hl,first⟩ := wfTy_prod_of_denote hw.wf_ty _ htgt
    have sx := (si k).isLt.trans_le hw.wf_ty.len_le_tys
    have lx := hl.trans_le hw.wf_ty.len_le_tys
    dsimp only [k] at sx
    simp only [tag,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,a,not_le.mpr sx,not_le.mpr lx,
      slice_index_eq tys ((U32.cast_Usize_val_eq _).trans a) sx,
      slice_index_eq tys (U32.cast_Usize_val_eq _) lx,bind_tc_ok]
    apply finish
    simp only [↓reduceIte]
    rw [prev _ l,prev _ r,(hw.wf_ty.entry_wf (si k)).1,wm,
      (hw.wf_ty.entry_wf ⟨_,hl⟩).1,first,congrArg Ty.bitSize hsrc]
    simp +decide only [↓reduceIte,shape,node.OP_PAIR,node.OP_COMP,node.OP_DISCONNECT]
  case' comp =>
    apply finish
    simp only [↓reduceIte]
    rw [prev _ l,prev _ r,(hw.wf_ty.entry_wf (ti k)).1]
    simp +decide only [↓reduceIte,shape,node.OP_PAIR,node.OP_COMP]
    rfl
  all_goals
    apply finish
    simp +decide only [↓reduceIte,shape,node.OP_PAIR,node.OP_COMP,node.OP_DISCONNECT]
    try unfold admission.HIDDEN_BOUNDS admission.ZERO
    try simp (disch := assumption) only [prev]
    try rw [← (hw.wf_ty.entry_wf s).1]
    try rw [← (hw.wf_ty.entry_wf t).1]
    rfl

private theorem offset (n k : Std.Usize) (h : k.val ≤ n.val) :
    ∃ i, core.num.Usize.wrapping_sub n k = ok i ∧ i.val = n.val - k.val := by
  refine ⟨UScalar.wrapping_sub n k,rfl,?_⟩
  change (n.bv-k.bv).toNat = _
  have hn : n.val < 2^System.Platform.numBits := n.hBounds
  rw [BitVec.toNat_sub,UScalar.bv_toNat,UScalar.bv_toNat,
    show 2^System.Platform.numBits - k.val + n.val =
      n.val - k.val + 2^System.Platform.numBits by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable (hw : WfNodeArena jr jetId tys tmrs len τ ns roots ns.length si ti terms)
    (hj : JetCostsWf jetId jc costs)
    (live : ∀ i : Fin ns.length, ns.val[i.val].op ≠ node.OP_FAIL)

include hw hj live in
private theorem fold_loop (bits : Std.U32) (room : ns.length ≤ rows.length) :
    admission.consensus_bounds_into_loop tys ns costs bits rows (Slice.len ns) (.Err .InvalidDag)
      ⦃ fun (out,res) => ∃ h : ns.length ≤ out.length,
        ∀ i : Fin ns.length, bounds (out.val[i.val]'(i.isLt.trans_le h)) =
          fold bits.val jc (terms i) ∧
          (i.val + 1 = ns.length → res = .Ok (out.val[i.val]'(i.isLt.trans_le h))) ⦄ := by
  unfold admission.consensus_bounds_into_loop
  apply loop.spec_decr_nat (measure := fun (_,n,_) => n.val)
    (inv := fun (out,n,res) => n.val ≤ ns.length ∧ ∃ h : ns.length ≤ out.length,
      ∀ i : Fin ns.length, i.val < ns.length - n.val →
        bounds (out.val[i.val]'(i.isLt.trans_le h)) = fold bits.val jc (terms i) ∧
        (i.val + 1 = ns.length - n.val → res = .Ok (out.val[i.val]'(i.isLt.trans_le h))))
  · rintro ⟨out,n,res⟩ ⟨hn,ho,p⟩
    unfold admission.consensus_bounds_into_loop.body
    dsimp only
    split
    · rename_i hp
      change 0 < n.val at hp
      obtain ⟨i,ei,vi⟩ := offset (Slice.len ns) n (by rwa [Slice.len_val])
      rw [Slice.len_val] at vi
      have hi : i.val < ns.length := by omega
      have hi' := hi.trans_le ho
      obtain ⟨k,ek,vk,_⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := n) (y := 1#usize) hp)
      change k.val = n.val-1 at vk
      obtain ⟨hs,ht,_,_,op,_⟩ := hw.entry_wf ⟨_,hi⟩
      obtain ⟨v,ev,hv⟩ := step_refines (bits := bits) hw hj hi hi'.le
        (fun j hj => (p ⟨j,hj.trans hi⟩ (vi ▸ hj)).1) rfl hs ht (live ⟨_,hi⟩) op
      simp only [slice_len_ok,bind_tc_ok,ei,ek,ge_iff_le,UScalar.le_equiv,Slice.len_val,
        not_le.mpr hi',↓reduceIte,ev,slice_update_ok out i v hi',WP.spec_ok]
      refine ⟨⟨by omega, by rw [Slice.set_length]; exact ho,?_⟩,by omega⟩
      rintro ⟨j,hj⟩ hj'
      change j < ns.length-k.val at hj'
      by_cases e : j = i.val
      · subst j
        simp only [Slice.set_val_eq,List.getElem_set_self,hv,implies_true,and_self]
      · simp only [Slice.set_val_eq,List.getElem_set_ne (Ne.symm e)]
        exact ⟨(p ⟨j,hj⟩ (by dsimp only; omega)).1,by omega⟩
    · rename_i hz
      have he := Nat.eq_zero_of_not_pos (show ¬ 0 < n.val from hz)
      rw [he,Nat.sub_zero] at p
      exact (WP.spec_ok _).mpr ⟨ho,fun i => p i i.isLt⟩
  · dsimp only; rw [Slice.len_val]
    exact ⟨le_rfl,room,fun i hi => by omega⟩

include hw hj live in
theorem consensus_bounds_into_refines (root : Fin ns.length) (last : root.val+1 = ns.length)
    (limit : ns.length ≤ 8000000) (width : bits ≠ 0#u32) (room : ns.length ≤ rows.length) :
    ∃ total out, admission.consensus_bounds_into tys ns costs bits rows = ok (.Ok total,out) ∧
      summary total = totals bits.val (τ (si root)).bitSize (τ (ti root)).bitSize
        (fold bits.val jc (terms root)) ∧
      ∃ h : ns.length ≤ out.length, ∀ i : Fin ns.length,
        bounds (out.val[i.val]'(i.isLt.trans_le h)) = fold bits.val jc (terms i) := by
  obtain ⟨⟨out,res⟩,run,h,p⟩ := WP.spec_imp_exists (fold_loop hw hj live bits room)
  obtain ⟨hb,r⟩ := p root
  rw [r last] at run
  obtain ⟨i,ei,vi⟩ := offset (Slice.len ns) 1#usize (by rw [Slice.len_val]; change 1 ≤ _; omega)
  rw [Slice.len_val] at vi
  have ri : i.val = root.val := by change i.val = ns.length - 1 at vi; omega
  obtain ⟨hs,ht,_⟩ := hw.entry_wf root
  have src := (si root).isLt.trans_le hw.wf_ty.len_le_tys
  have tgt := (ti root).isLt.trans_le hw.wf_ty.len_le_tys
  let a := tys.val[(si root).val].bit_width
  let b := tys.val[(ti root).val].bit_width
  obtain ⟨u,eu,hu⟩ := round_eq a bits
  obtain ⟨v,ev,hv⟩ := round_eq b bits
  dsimp only [a,b] at eu ev hu hv
  simp only [admission.consensus_bounds_into,width,slice_len_ok,lift,bind_tc_ok,gt_iff_lt,
    ge_iff_le,UScalar.le_equiv,UScalar.lt_equiv,U32.cast_Usize_val_eq,Slice.len_val,
    show codec.DAG_LEN_MAX.val = 8000000 by unfold codec.DAG_LEN_MAX; rfl,
    not_lt.mpr limit,↓reduceIte,run,Std.uncurry,ei,ri,not_le.mpr root.isLt,
    slice_index_eq ns ri root.isLt,hs,ht,not_le.mpr src,not_le.mpr tgt,
    slice_index_eq tys ((U32.cast_Usize_val_eq _).trans hs) src,
    slice_index_eq tys ((U32.cast_Usize_val_eq _).trans ht) tgt,saturating_add_u32_eq,
    mx,u32_wrap_add,eu,ev]
  refine ⟨_,out,rfl,?_,h,fun i => (p i).1⟩
  rw [← hb]
  simp only [summary,totals,bounds,extra,mx_val,wrap_val,saturating_add_u32_val,
    u32_max_eq,hu,hv,(hw.wf_ty.entry_wf (si root)).1,(hw.wf_ty.entry_wf (ti root)).1,
    analysis.IO_EXTRA_FRAMES,sat,clip]
  rfl

/-- Both arena folds provide the same fuel numerator, even at saturation. -/
theorem consensus_cost_eq {A B} {t : Term J A B} {row : admission.Bounds} {b : analysis.NodeBounds}
    (h : bounds row = fold bits.val jc t) (hb : BoundsRefines jc t b) :
    row.cost.val = b.cost.val := by
  change (bounds row).cost = _
  rw [h,fold_cost,hb.cost,u32_max_eq]; rfl

/-- Transfer an accepted consensus cost to the unsaturated cost and fuel
premises of exec_into_with_computed_bounds_of_cost on the same live DAG. -/
theorem consensus_fuel {tl : Std.Usize} {τ : Fin tl.val → Ty}
    {si ti : Fin ns.length → Fin tl.val} {terms : ∀ i, Term J (τ (si i)) (τ (ti i))}
    (hw : WfNodeArena jr jetId tys tmrs tl.val τ ns roots ns.length si ti terms)
    (hj : JetCostsWf jetId jc costs)
    (live : ∀ i : Fin ns.length, ns.val[i.val].op ≠ node.OP_FAIL)
    (root : Fin ns.length) (last : root.val + 1 = ns.length)
    (limit : ns.length ≤ 8000000) (width : bits ≠ 0#u32) (room : ns.length ≤ rows.length)
    {total out bs bs' b lo hi} {steps : Std.U32}
    (cons : admission.consensus_bounds_into tys ns costs bits rows = ok (.Ok total,out))
    (pass : admission.check_consensus_admission total lo hi = ok (.Ok ()))
    (hbs : ns.length ≤ bs.length)
    (computed : analysis.compute_bounds_into tys tl ns (Slice.len ns) costs bs = ok (.Ok (),bs'))
    (get : bs'.val[root.val]? = some b) (fuel : total.cost.val / 20 + 1 ≤ steps.val) :
    total.cost.val = b.cost.val ∧ b.cost.val < U32.max ∧ b.cost.val / 20 + 1 ≤ steps.val := by
  obtain ⟨_,_,run,ht,_⟩ := consensus_bounds_into_refines hw hj live root last limit width room
  rw [cons] at run
  cases run
  obtain ⟨_,_,e,hl,hb⟩ := compute_bounds_into_refines (node_len := Slice.len ns) hw hj bs hbs
  rw [computed] at e
  cases e
  have h := hb root
  rw [List.getElem?_eq_getElem (root.isLt.trans_le (hbs.trans hl.ge)),Option.some.injEq] at get
  subst b
  have eq := congrArg Totals.cost ht
  simp only [summary,totals,fold_cost,clip] at eq
  have cost := h.cost
  rw [u32_max_eq] at cost
  have same := eq.trans cost.symm
  rw [check_consensus_admission_refines,check] at pass
  split at pass
  · cases pass
  split at pass
  · cases pass
  rename_i le
  simp only [summary,milliweight] at le
  exact ⟨same,by rw [← same,u32_max_eq]; omega,by rwa [← same]⟩

end SimplicityCore.Verification.Admission
