import SimplicityCore.Spec.Prune

import SimplicityCore.Verification.Prune

/-! Wire-DAG pruning root-CMR soundness and edge-hiding refinement. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Codec
open simplicity_core

namespace SimplicityCore.Verification.Prune

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-! ### Root-CMR preservation across wire pruning -/

abbrev Pending := Slice prune.Pending
abbrev Keys := Slice prune.Key

variable {wire out out' : Wire} {hidden cmrs cmrs' : Digests} {map m m' : Order}
    {roots : Roots} {mask : Bytes} {s s' : Pending} {keys keys' : Keys}
    {i tag sp sp' root root' count count' : Std.U32}

/-- The pruned wire root preserves the original node’s CMR and tag. -/
def RootCmr (i : Std.U32) (map : Order) (roots : Roots) (count : Std.U32)
    (out : Wire) (cmrs : Digests) (tag : Std.U32) :=
  ∃ j r n, prune.index map i = ok j ∧ roots.val[j.val]? = some r ∧
    0 < count.val ∧ cmrs.val[count.val - 1]? = some r.cmr ∧
    out.val[count.val - 1]? = some n ∧ n.tag = tag

/-- The bottom frame in slot 0 retains the original root index and tag. -/
private def Bottom (s : Pending) (i tag : Std.U32) :=
  ∀ p, s.val[0]? = some p → p.old = i ∧ p.record.tag = tag

private theorem emitted {n : codec.WireNode} {h : Digest} {id : Std.U32}
    (live : n.tag ≠ codec.HIDDEN) (dg : prune.digest n i hidden map roots = ok (.Ok h))
    (e : prune.emit out cmrs count n h = ok (.Ok id, out', cmrs', count')) :
    RootCmr i map roots count' out' cmrs' n.tag := by
  rw [prune.digest, if_neg live] at dg
  obtain ⟨j, ej, dg⟩ := bind_success dg
  simp only [lift, bind_tc_ok, slice_len_ok, ge_iff_le, UScalar.le_equiv,
    U32.cast_Usize_val_eq, Slice.len_val] at dg
  split at dg
  · cases dg
  rename_i hr
  have hr' := Nat.lt_of_not_ge hr
  rw [slice_index_eq roots (U32.cast_Usize_val_eq _) hr', bind_tc_ok] at dg
  cases dg

  simp only [prune.emit, lift, bind_tc_ok, slice_len_ok, ge_iff_le, UScalar.le_equiv,
    U32.cast_Usize_val_eq, Slice.len_val, inc32] at e
  obtain ⟨hc, e⟩ := guard_passed e (by simp)
  obtain ⟨ho, e⟩ := guard_passed e (by simp)
  obtain ⟨hm, e⟩ := guard_passed e (by simp)
  have v := U32.cast_Usize_val_eq count
  rw [slice_update_ok out _ _ (v.trans_lt (Nat.lt_of_not_ge ho)), bind_tc_ok,
    slice_update_ok cmrs _ _ (v.trans_lt (Nat.lt_of_not_ge hm)), bind_tc_ok] at e
  cases e

  refine ⟨j, _, n, ej, List.getElem?_eq_getElem hr', ?_⟩
  have lim := (Nat.lt_of_not_ge hc).trans
    (show codec.DAG_LEN_MAX.val < 2^32 from codec.DAG_LEN_MAX.hBounds)
  have cap : codec.DAG_LEN_MAX.val = 8000000 := by
    unfold codec.DAG_LEN_MAX
    rfl
  rw [val32 (by omega), Nat.add_sub_cancel, Slice.set_val_eq, Slice.set_val_eq, v,
    List.getElem?_set_self (Nat.lt_of_not_ge hm), List.getElem?_set_self (Nat.lt_of_not_ge ho)]
  exact ⟨by omega, rfl, rfl, rfl⟩

private theorem Bottom.update {top : Std.Usize} {p q : prune.Pending} (h : Bottom s i tag)
    (get : Slice.index_usize s top = ok p) (eq : q.old = p.old) (et : q.record.tag = p.record.tag)
    (run : Slice.update s top q = ok s') : Bottom s' i tag := by
  by_cases hi : top.val < s.length
  · rw [slice_index_usize_ok _ _ hi] at get
    rw [slice_update_ok _ _ _ hi] at run
    cases run
    cases get

    intro x
    rw [Slice.set_val_eq]
    by_cases z : top.val = 0
    · have g := h _ (by rw [← z, List.getElem?_eq_getElem hi])
      rw [z, List.getElem?_set_self (show 0 < s.length by omega)]
      rintro ⟨⟩
      exact ⟨eq.trans g.1, et.trans g.2⟩
    · rw [List.getElem?_set_ne z]
      exact h x

  · simp [Slice.index_usize, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at get

private theorem Bottom.push {q : prune.Pending} (h : Bottom s i tag) (pos : 0 < sp.val)
    (run : Slice.update s (UScalar.cast .Usize sp) q = ok s') : Bottom s' i tag := by
  simp only [Slice.update] at run
  split at run <;> cases run
  intro x
  change (s.set (UScalar.cast .Usize sp) q).val[0]? = some x → _
  rw [Slice.set_val_eq, List.getElem?_set_ne (by
    rw [U32.cast_Usize_val_eq]
    omega)]
  exact h x

private theorem walk_root (live : tag ≠ codec.HIDDEN) (bst : Bottom s i tag) (pos : 0 < sp.val)
    (bound : sp.val + 1 < 2^32)
    (run : prune.walk wire hidden map roots mask s sp m keys root out cmrs count =
      ok (.Ok (), s', sp', m', keys', root', out', cmrs', count')) :
    sp'.val ≤ sp.val + 1 ∧
      (if sp' = 0#u32 then RootCmr i map roots count' out' cmrs' tag else Bottom s' i tag) := by
  simp only [prune.walk, sub32 (x := sp) (y := 1#u32) pos, bind_tc_ok, lift, slice_len_ok,
    show (1#u32).val = 1 from rfl] at run
  obtain ⟨_, run⟩ := guard_passed run (by simp)
  obtain ⟨p, get, run⟩ := bind_success run
  obtain ⟨⟨x, f⟩, ex, run⟩ := bind_success run
  obtain rfl : x = p.record := by split at ex <;> cases ex <;> rfl
  obtain ⟨⟨y, g⟩, ey, run⟩ := bind_success run
  obtain rfl : y = p.record := by split at ey <;> cases ey <;> rfl
  dsimp only [Std.uncurry] at run
  have nz : sp ≠ 0#u32 := ne_of_gt (show sp > 0#u32 from pos)

  by_cases ef : f = true
  case' pos => rw [if_pos ef] at run
  case' neg =>
    rw [if_neg ef] at run
    by_cases eg : g = true
    case' pos => rw [if_pos eg] at run
    case neg =>
      rw [if_neg eg] at run
      obtain ⟨v, _, run⟩ := bind_success run
      obtain ⟨(_ | _), dg, run⟩ := bind_success run
      on_goal 2 => cases run
      obtain ⟨(_ | _), _, run⟩ := bind_success run
      on_goal 2 => cases run
      obtain ⟨diff, ed, run⟩ := bind_success run
      split at run
      · cases run
      rename_i ne
      rw [bne_iff_ne, not_not] at ne
      subst diff
      have eq := difference_eq ed

      obtain ⟨_, run⟩ := guard_passed run (by simp)
      obtain ⟨⟨r, _, _, _⟩, em, run⟩ := bind_success run
      rw [← eq] at em
      cases r
      case Err => cases run
      obtain ⟨_, _, run⟩ := bind_success run
      cases run

      have vp := val32 (n := sp.val - 1) (by omega)
      refine ⟨by omega, ?_⟩
      split
      · rename_i z
        have top : (UScalar.cast .Usize (u32 (sp.val - 1))).val = 0 := by
          rw [z, U32.cast_Usize_val_eq]
          rfl
        have h : s.val[0]? = some p := by
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, top] at get
          split at get <;> cases get
          assumption
        obtain ⟨hi, ht⟩ := bst p h
        subst i tag
        exact emitted (n := {p.record with left := v}) live dg em
      · exact bst

  all_goals
    obtain ⟨_, run⟩ := guard_passed run (by simp)
    obtain ⟨_, run⟩ := guard_passed run (by simp)
    obtain ⟨child, _, run⟩ := bind_success run
    obtain ⟨(drop | _), _, run⟩ := bind_success run
    on_goal 2 => cases run
    obtain ⟨id, _, run⟩ := bind_success run
    cases drop
    case' false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      split at run
      case isTrue =>
        obtain ⟨_, run⟩ := guard_passed run (by simp)
        obtain ⟨t, hu, run⟩ := bind_success run
        rw [inc32, bind_tc_ok] at run
        cases run
        rw [if_neg (ne_of_gt (positive32 bound)), val32 bound]
        exact ⟨le_rfl, bst.push pos hu⟩

    case' true =>
      obtain ⟨(_ | _), _, run⟩ := bind_success run
      on_goal 2 => cases run
      obtain ⟨⟨(_ | _), _, _, _, _, _⟩, _, run⟩ := bind_success run
      on_goal 2 => cases run
      dsimp only [Std.uncurry] at run
      split at run
      case' isTrue =>
        obtain ⟨_, run⟩ := guard_passed run (by simp)
        obtain ⟨_, _, run⟩ := bind_success run

  all_goals
    obtain ⟨_, _, run⟩ := bind_success run
    obtain ⟨_, hu, run⟩ := bind_success run
    cases run
    rw [if_neg nz]
    refine ⟨by omega, bst.update get ?_ ?_ hu⟩ <;> rfl

private theorem walk_all (live : tag ≠ codec.HIDDEN) (bst : Bottom s i tag) (fuel : Std.U32)
    (bound : 1 + fuel.val < 2^32) (wire : Wire) (hidden : Digests) (map : Order)
    (roots : Roots) (mask : Bytes) (m : Order) (keys : Keys) (out : Wire) (cmrs : Digests) :
    prune.prune_wire_dag_into_loop1 wire hidden map roots mask s m keys out cmrs
      1#u32 prune.NONE 0#u32 fuel
      ⦃ fun (_, _, _, o, c, sp, n, status) =>
          status = .Ok () → sp = 0#u32 → RootCmr i map roots n o c tag ⦄ := by
  unfold prune.prune_wire_dag_into_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, f) => f.val)
    (inv := fun (s, _, _, _, _, sp, _, _, f) =>
      Bottom s i tag ∧ 0 < sp.val ∧ sp.val + f.val < 2^32)

  · rintro ⟨t, u, k, o, c, j, r, n, f⟩ ⟨ht, hj, hf⟩
    simp only [prune.prune_wire_dag_into_loop1.body]
    split
    · rename_i hp
      change 0 < f.val at hp
      obtain ⟨v, ev, hv⟩ := u32_sub_ok (x := f) (y := 1#u32) hp
      change v.val = f.val - 1 at hv
      obtain ⟨⟨st, t', j', u', k', r', o', c', n'⟩, e, _⟩ :=
        WP.spec_imp_exists (walk_total wire hidden map roots mask t j u k r o c n)
      simp only [ev, e, bind_tc_ok, Std.uncurry]

      cases st with
      | Err _ => exact (WP.spec_ok _).mpr (by simp)
      | Ok _ =>
        obtain ⟨le, h⟩ := walk_root live ht hj (by omega) e
        dsimp only
        split
        · exact (WP.spec_ok _).mpr (fun _ _ => (if_pos ‹_›).mp h)
        · rename_i ne
          rw [if_neg ne] at h
          have p : 0 < j'.val := Nat.pos_of_ne_zero (fun z => ne (UScalar.eq_of_val_eq z))
          exact (WP.spec_ok _).mpr
            ⟨⟨h, p, show j'.val + v.val < 2^32 by omega⟩, show v.val < f.val by omega⟩

    · exact (WP.spec_ok _).mpr (fun _ eq => ((ne_of_gt (show j > 0#u32 from hj)) eq).elim)

  · exact ⟨bst, by decide, bound⟩

theorem prune_wire_dag_into_sound
    (run : prune.prune_wire_dag_into wire i hidden map roots mask s m keys out cmrs =
      ok (.Ok count, s', m', keys', out', cmrs')) :
    ∃ n, wire.val[i.val]? = some n ∧ n.tag ≠ codec.HIDDEN ∧
      RootCmr i map roots count out' cmrs' n.tag := by
  simp only [prune.prune_wire_dag_into, lift, slice_len_ok, bind_tc_ok, inc32,
    core.slice.Slice.is_empty, u32_wrap_mul] at run
  obtain ⟨cap, run⟩ := guard_passed run (by simp)
  obtain ⟨hw, run⟩ := guard_passed run (by simp)
  obtain ⟨hs, run⟩ := guard_passed run (by simp)
  have hi : i.val < wire.length := by simpa only [U32.cast_Usize_val_eq] using slice_in_bounds.mp hw
  rw [slice_index_eq wire (U32.cast_Usize_val_eq i) hi, bind_tc_ok] at run
  split at run
  · cases run
  rename_i live

  have h₀ : (0#usize).val < s.length := by
    rw [decide_eq_true_eq] at hs
    exact Nat.pos_of_ne_zero fun h => hs (UScalar.eq_of_val_eq ((Slice.len_val _).trans h))
  rw [Slice.index_mut_usize, slice_index_usize_ok s _ h₀, bind_tc_ok, bind_tc_ok] at run
  dsimp only [Std.uncurry] at run
  obtain ⟨_, run⟩ := guard_passed run (by simp)
  obtain ⟨u, _, run⟩ := bind_success run
  obtain ⟨⟨t, m₁, k, o, c, sp, n, res⟩, er, run⟩ := bind_success run
  cases res
  case Err => cases run
  dsimp only [Std.uncurry] at run
  split at run
  on_goal 2 => cases run
  rename_i eq
  cases run

  let x := wire.val[i.val]
  let f : Std.U32 := ⟨(u32 (i.val + 1)).bv * (4#u32).bv⟩
  have lim : 1 + f.val < 2^32 := by
    have hi' : i.val < 8000000 := by
      unfold codec.DAG_LEN_MAX at cap
      exact Nat.lt_of_not_ge cap
    change 1 + ((u32 (i.val + 1)).bv * 4#32).toNat < 2^32
    rw [BitVec.toNat_mul, UScalar.bv_toNat, val32 (by omega)]
    change 1 + ((i.val + 1) * 4) % 2^32 < 2^32
    omega
  have bot : Bottom (s.set 0#usize ⟨i, 0#u32, x⟩) i x.tag := fun p => by
    rw [Slice.set_val_eq, show (0#usize).val = 0 from rfl,
      List.getElem?_set_self (show 0 < s.length from h₀)]
    rintro ⟨⟩
    exact ⟨rfl, rfl⟩

  obtain ⟨y, ey, h⟩ := WP.spec_imp_exists
    (walk_all live bot f lim wire hidden map roots mask u keys out cmrs)
  rw [er, ok.injEq] at ey
  subst y
  exact ⟨x, List.getElem?_eq_getElem hi, live, h rfl eq⟩

/-! ### Edge-hiding refinement -/

open Simplicity.Prune (hideEdge)

def hiddenAt (wire : Wire) (i : Std.U32) :=
  decide ((wire.val[i.val]?).map codec.WireNode.tag = some codec.HIDDEN)

private theorem hide_flags (v : Std.U8) (right : Bool) :
    let f := v &&& (admission.VISIT_LEFT ||| admission.VISIT_RIGHT)
    let side := if right then admission.VISIT_RIGHT else admission.VISIT_LEFT
    f ≠ 0#u8 → hideEdge true false false right v.val = some (decide (f &&& side = 0#u8)) := by
  have flag : ∀ x : Fin 256, ∀ r : Bool, x.val &&& 6 ≠ 0 →
      hideEdge true false false r x.val =
        some (decide (x.val &&& 6 &&& (if r then 4 else 2) = 0)) := by decide +kernel

  dsimp only
  cases right <;>
    simp only [Bool.false_eq_true, ↓reduceIte, UScalar.eq_equiv, UScalar.val_and, ne_eq,
      admission.VISIT_LEFT, admission.VISIT_RIGHT]
  · exact flag ⟨v.val, v.hBounds⟩ false
  · exact flag ⟨v.val, v.hBounds⟩ true

theorem hide_refines {edge : Std.U32} {drop : Bool}
    (run : prune.hide wire map mask i edge = ok (.Ok drop)) :
    ∃ n j, wire.val[i.val]? = some n ∧ prune.index map i = ok j ∧
      hideEdge (decide (n.tag = codec.CASE)) (hiddenAt wire n.left) (hiddenAt wire n.right)
        (decide (edge ≠ 0#u32)) (mask.val[j.val]?.getD 0#u8).val = some drop := by
  obtain ⟨j, ej, _⟩ := WP.spec_imp_exists (index_total map i)
  simp only [prune.hide, lift, slice_len_ok, bind_tc_ok, ge_iff_le, UScalar.le_equiv,
    U32.cast_Usize_val_eq, Slice.len_val, ej, bne_iff_ne] at run
  split at run
  · cases run
  rename_i hi
  have h := Nat.lt_of_not_ge hi
  rw [slice_index_eq wire (U32.cast_Usize_val_eq _) h, bind_tc_ok] at run
  refine ⟨_, j, List.getElem?_eq_getElem h, ej, ?_⟩

  split at run
  · rename_i other
    cases run
    simp [hideEdge, other]
  rename_i hc
  obtain ⟨hl, run⟩ := guard_passed run (by simp)
  obtain ⟨hr, run⟩ := guard_passed run (by simp)
  have l := Nat.lt_of_not_ge hl
  have r := Nat.lt_of_not_ge hr
  simp only [slice_index_eq wire (U32.cast_Usize_val_eq _) l,
    slice_index_eq wire (U32.cast_Usize_val_eq _) r, bind_tc_ok] at run
  simp only [hiddenAt, List.getElem?_eq_getElem l, List.getElem?_eq_getElem r,
    Option.map_some, Option.some.injEq, not_ne_iff.mp hc, decide_true]

  split at run
  · rename_i left
    split at run <;> rename_i e <;> cases run <;> simp [hideEdge, left, e]
  rename_i left
  split at run
  · rename_i right
    split at run <;> rename_i e <;> cases run <;> simp [hideEdge, left, right, e]
  rename_i right

  obtain ⟨hj, run⟩ := guard_passed run (by simp)
  have hm := Nat.lt_of_not_ge hj
  rw [slice_index_eq mask (U32.cast_Usize_val_eq _) hm, bind_tc_ok] at run
  split at run
  · cases run
  rename_i nz
  simp only [left, right, decide_false, List.getElem?_eq_getElem hm, Option.getD_some]

  by_cases he : edge = 0#u32
  · rw [if_pos he, bind_tc_ok] at run
    cases run
    simp only [he, ne_eq, not_true_eq_false, decide_false]
    exact hide_flags _ false nz
  · rw [if_neg he, bind_tc_ok] at run
    cases run
    rw [decide_eq_true he]
    exact hide_flags _ true nz

end SimplicityCore.Verification.Prune
