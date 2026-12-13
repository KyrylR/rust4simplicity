import SimplicityCore.Verification.CodecValue
import SimplicityCore.Verification.Infer

/-! Compressed Patricia trie and binary type-key invariants for canonical type interning. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Types
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-! ### Binary type keys independent of cached widths and roots -/

section
structure Key where
  tag : Std.U32
  left : Std.U32
  right : Std.U32

def key (e : types.TyEntry) : Key := ⟨e.tag, e.left, e.right⟩

/-- Distinct live arena entries encode distinct types. -/
def CanonicalKeys (tys : Slice types.TyEntry) (len : Nat) :=
  ∀ i j : Fin len, ∀ (hi : i.val < tys.length) (hj : j.val < tys.length),
    let a := tys.val[i.val]'hi
    let b := tys.val[j.val]'hj
    a.tag = b.tag → (a.tag = types.TY_UNIT ∨ key a = key b) → i = j

theorem tyDenote_injective {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len : Nat}
    {tyDenote : Fin len → Simplicity.Ty}
    (wf : WfTyArena tys tmrs len tyDenote) (uniq : CanonicalKeys tys len) :
    Function.Injective tyDenote := by
  suffices ∀ t i j, tyDenote i = t → tyDenote j = t → i = j from fun i j h => this _ i j h rfl

  intro t
  induction t with
  | unit =>
    intro i j hi hj
    have h (k : Fin len) (hk : tyDenote k = .unit) :
        (tys.val[k.val]'(k.isLt.trans_le wf.len_le_tys)).tag = types.TY_UNIT := by
      rcases (wf.entry_wf k).2.2.2 with ⟨h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · exact h
      all_goals
        rw [hk] at h
        contradiction
    exact uniq i j _ _ ((h i hi).trans (h j hj).symm) (.inl (h i hi))

  | sum _ _ il ir | prod _ _ il ir =>
    intro i j hi hj
    have a := (wf.entry_wf i).2.2.2
    have b := (wf.entry_wf j).2.2.2
    rw [hi] at a
    rw [hj] at b
    simp only [Simplicity.Ty.sum.injEq, Simplicity.Ty.prod.injEq, reduceCtorEq, and_false,
      exists_false, or_false, false_or] at a b
    obtain ⟨_, _, hta, hl, hr⟩ := a
    obtain ⟨_, _, htb, hl', hr'⟩ := b

    have ht := hta.trans htb.symm
    refine uniq i j _ _ ht (.inr ?_)
    simp only [key, Key.mk.injEq]
    exact ⟨ht,
      UScalar.eq_of_val_eq (congrArg (Fin.val : Fin len → Nat) (il _ _ hl.symm hl'.symm)),
      UScalar.eq_of_val_eq (congrArg (Fin.val : Fin len → Nat) (ir _ _ hr.symm hr'.symm))⟩
end

section
namespace Key

def Binary (x : Key) := x.tag = types.TY_SUM ∨ x.tag = types.TY_PROD

/-- The tag occupies bit 64 above the two 32-bit child indices. -/
def bit (x : Key) (k : Nat) : Bool :=
  if k = 64 then x.tag.val.testBit 0
  else if k ≥ 32 then x.left.val.testBit (k % 32)
  else x.right.val.testBit k

def Split (x y : Key) (k : Nat) : Prop :=
  k ≤ 64 ∧ x.bit k ≠ y.bit k ∧ ∀ j, k < j → j ≤ 64 → x.bit j = y.bit j

variable {x y : Key} {a b : Std.U32}

private theorem xor_high (h : a ≠ b) :
    let k := (a ^^^ b).val.log2
    k < 32 ∧ a.val.testBit k ≠ b.val.testBit k ∧
      ∀ j, k < j → a.val.testBit j = b.val.testBit j := by
  have hz : (a ^^^ b).val ≠ 0 := by
    rw [UScalar.val_xor]
    intro he
    apply h
    exact UScalar.eq_of_val_eq (by simpa [Nat.xor_assoc] using congrArg (· ^^^ b.val) he)

  refine ⟨(Nat.log2_lt hz).2 (a ^^^ b).hBounds, fun he => ?_, fun j hj => ?_⟩
  · have hh := Nat.testBit_log2 hz
    rw [UScalar.val_xor, Nat.testBit_xor] at hh
    rw [UScalar.val_xor] at he
    simp [he] at hh

  · have hh := Nat.testBit_eq_false_of_lt ((Nat.log2_lt hz).mp hj)
    rw [UScalar.val_xor, Nat.testBit_xor] at hh
    cases h : a.val.testBit j <;> cases h' : b.val.testBit j <;> simp_all

theorem tag_split (hx : x.Binary) (hy : y.Binary) (he : x.tag ≠ y.tag) : Split x y 64 := by
  refine ⟨le_rfl, ?_, by omega⟩
  rcases hx with ha | ha <;> rcases hy with hb | hb <;>
    simp only [bit, ha, hb, types.TY_SUM, types.TY_PROD, ↓reduceIte] at he ⊢ <;>
    first | contradiction | decide

theorem left_split (ht : x.tag = y.tag) (he : x.left ≠ y.left) :
    Split x y (32 + (x.left ^^^ y.left).val.log2) := by
  obtain ⟨hk, hd, hi⟩ := xor_high he
  let k := (x.left ^^^ y.left).val.log2
  refine ⟨by omega, ?_, fun j hj _ => ?_⟩
  · change x.bit (32 + k) ≠ y.bit (32 + k)
    simpa only [bit, if_neg (show 32 + k ≠ 64 by omega),
      if_pos (Nat.le_add_right 32 k), show (32 + k) % 32 = k by omega] using hd

  · unfold bit
    split
    · rw [ht]
    · rw [if_pos (by omega), if_pos (by omega)]
      exact hi _ (by omega)

theorem right_split (ht : x.tag = y.tag) (hl : x.left = y.left) (he : x.right ≠ y.right) :
    Split x y (x.right ^^^ y.right).val.log2 := by
  obtain ⟨hk, hd, hi⟩ := xor_high he
  refine ⟨by omega, ?_, fun j hj _ => ?_⟩
  · unfold bit
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hd

  · unfold bit
    rw [hl, ht]
    split_ifs <;> first | rfl | exact hi _ hj

private theorem low (n : Std.U32) : (n &&& 1#u32 = 0#u32) ↔ n.val.testBit 0 = false := by
  rw [u32_eq_iff, UScalar.val_and, Nat.testBit_eq_decide_div_mod_eq]
  change (n.val &&& 1 = 0) ↔ decide (n.val / 1 % 2 = 1) = false
  rw [Nat.and_one_is_mod, Nat.div_one, decide_eq_false_iff_not]
  omega

theorem lookup_bit (x : Key) (k : Std.U32) :
    ∃ v, infer.key_bit x.tag x.left x.right k = ok v ∧
      (v = 0#u32 ↔ x.bit k.val = false) := by
  have he : k = 64#u32 ↔ k.val = 64 := u32_eq_iff _ _
  have hb : k ≥ 32#u32 ↔ k.val ≥ 32 := Iff.rfl
  have hm : (k &&& 31#u32).val = k.val % 32 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 5

  simp only [infer.key_bit, bit, he, hb, lift, bind_tc_ok, u32_shr_ok _ (k &&& 31#u32) (by omega)]
  split
  · exact ⟨_, rfl, low _⟩

  split
  all_goals
    refine ⟨_, rfl, ?_⟩
    rw [low]
    change ((_ : Std.U32).bv >>> (k &&& 31#u32).val).toNat.testBit 0 = false ↔ _
    rw [BitVec.toNat_ushiftRight, UScalar.bv_toNat, Nat.testBit_shiftRight, hm, Nat.add_zero]
  · rw [Nat.mod_eq_of_lt (by omega)]
end Key
end

/-! ### Compressed trie with disjoint branch addresses -/

namespace Patricia

abbrev Branches := Slice infer.Branch
abbrev Keys := Set (Std.U32 × Key)
abbrev Space := Set Std.U32
abbrev marker := 2147483648#u32

theorem marker_eq : infer.LEAF = ok marker := by
  unfold infer.LEAF
  rfl
def descend (tr : Branches) (q : Key) (stop : Nat) (e p : Std.U32) (fuel : Nat) :=
  infer.descend_loop marker tr q.tag q.left q.right (u32 stop) e p (u32 fuel)
def child (b : infer.Branch) (side : Bool) := if side then b.one else b.zero
def part (S : Keys) (k : Nat) (v : Bool) : Keys := {p | p ∈ S ∧ p.2.bit k = v}
def Shared (S : Keys) (k : Nat) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ j, k < j → j ≤ 64 → a.2.bit j = b.2.bit j

/-- Well-formed compressed Patricia subtrie over `Keys` owning disjoint branch slots `Space`. -/
inductive Tree (tr : Branches) : Keys → Space → Nat → Std.U32 → Prop where
  | leaf {i : Std.U32} {x : Key} {cap : Nat} (hi : i.val < 2^31) :
      Tree tr {(i, x)} ∅ cap (marker ||| i)
  | fork {S : Keys} {A : Space} {cap : Nat} {e : Std.U32} {node : infer.Branch}
      {B : Bool → Space} (he : e < marker) (get : tr.val[e.val]? = some node)
      (hb : node.bit.val < cap) (dist : node.zero ≠ node.one) (share : Shared S node.bit.val)
      (here : e ∈ A) (sub : ∀ b, B b ⊆ A) (sep : ∀ b, e ∉ B b ∧ ∀ j ∈ B b, j ∉ B (!b))
      (kids : ∀ b, Tree tr (part S node.bit.val b) (B b) node.bit.val (child node b)) :
      Tree tr S A cap e

variable {tr tr' : Branches} {S : Keys} {A : Space} {cap k : Nat}
  {e p i j : Std.U32} {x : Key} {node : infer.Branch}

theorem Tree.unique (h : Tree tr S A cap e) (ha : (i, x) ∈ S) (hb : (j, x) ∈ S) : i = j := by
  induction h with
  | leaf _ =>
    rw [Set.mem_singleton_iff] at ha hb
    exact congrArg Prod.fst (ha.trans hb.symm)
  | @fork _ _ _ _ b _ _ _ _ _ _ _ _ _ _ ih => exact ih (x.bit b.bit.val) ⟨ha, rfl⟩ ⟨hb, rfl⟩

theorem Tree.frame (h : Tree tr S A cap e)
    (heq : ∀ j ∈ A, tr'.val[j.val]? = tr.val[j.val]?) : Tree tr' S A cap e := by
  induction h with
  | leaf hi => exact .leaf hi
  | fork he get hb dist share here sub sep _ ih =>
    exact .fork he ((heq _ here).trans get) hb dist share here sub sep
      (fun v => ih v (fun j hj => heq j (sub v hj)))

theorem leaf_val (hi : i.val < 2^31) : (marker ||| i).val = 2^31 + i.val := by
  rw [UScalar.val_or]
  exact (Nat.two_pow_add_eq_or_of_lt hi 1).symm.trans (by rw [Nat.mul_one])

theorem leaf_id (hi : i.val < 2^31) : (marker ||| i) &&& ~~~marker = i := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, leaf_val hi]
  change (2^31 + i.val) &&& (2^31 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem Tree.fresh (h : Tree tr S A cap e) (hi : i < marker) (ha : i ∉ A) : i ≠ e := by
  cases h with
  | leaf hx =>
    intro h
    rw [h, UScalar.lt_equiv, leaf_val hx] at hi
    change 2^31 + _ < 2^31 at hi
    omega
  | fork _ _ _ _ _ here _ _ _ => exact fun h => ha (h.symm ▸ here)

theorem leaf_search (tr : Branches) (q : Key) (p : Std.U32) (stop : Nat) (hi : i.val < 2^31)
    (hf : k ≤ 65) : descend tr q stop (marker ||| i) p k = ok (p, marker ||| i) := by
  rw [descend, infer.descend_loop, loop.eq_1]
  cases k with
  | zero => rfl

  | succ k =>
    have h : marker ||| i ≥ marker := by
      rw [ge_iff_le, UScalar.le_equiv, leaf_val hi]
      exact Nat.le_add_right _ _
    simp only [infer.descend_loop.body.eq_def marker tr q.tag q.left q.right (u32 stop)
      (marker ||| i) p (u32 (k + 1)), positive32 (show k + 1 < 2^32 by omega), ↓reduceIte,
      dec32 (show k + 1 < 2^32 by omega), bind_tc_ok, h]

theorem fork_search (q : Key) (p : Std.U32) {stop : Nat} (hs : stop ≤ 65) (he : e < marker)
    (get : tr.val[e.val]? = some node) (hp : 0 < k) (hf : k ≤ 65) :
    descend tr q stop e p k =
      if node.bit.val < stop then ok (p, e)
      else descend tr q stop (child node (q.bit node.bit.val)) e (k - 1) := by
  cases k with
  | zero => cases hp

  | succ k =>
    obtain ⟨idx, hget⟩ := List.getElem?_eq_some_iff.mp get
    have hlt : ¬ UScalar.cast .Usize e ≥ Slice.len tr := by
      rw [ge_iff_le, UScalar.le_equiv, U32.cast_Usize_val_eq, Slice.len_val]
      exact Nat.not_le_of_lt idx
    have hstop : node.bit < u32 stop ↔ node.bit.val < stop := by
      rw [UScalar.lt_equiv, val32 (by omega)]
    obtain ⟨v, hv, hh⟩ := q.lookup_bit node.bit

    rw [descend, infer.descend_loop, loop.eq_1]
    simp only [infer.descend_loop.body.eq_def marker tr q.tag q.left q.right (u32 stop) e p
      (u32 (k + 1)), positive32 (show k + 1 < 2^32 by omega), ↓reduceIte,
      dec32 (show k + 1 < 2^32 by omega), bind_tc_ok, not_le_of_gt he, lift, slice_len_ok,
      hlt, slice_index_eq tr (U32.cast_Usize_val_eq e) idx, hget, hstop, hv, hh, child]
    cases q.bit node.bit.val <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> split_ifs <;> rfl

def branch (k : Nat) (side : Bool) (fresh old : Std.U32) : infer.Branch :=
  if side then ⟨u32 k, old, fresh⟩ else ⟨u32 k, fresh, old⟩
def patch (node : infer.Branch) (old fresh : Std.U32) : infer.Branch :=
  if node.zero = old then {node with zero := fresh} else {node with one := fresh}

/-- Frame specification for allocating a new branch at `addr` and relinking `parent`. -/
structure Graft (tr tr' : Branches) (addr parent old id : Std.U32) (q : Key) (k : Nat) : Prop where
  marked : addr < marker
  small : id.val < 2^31
  put : tr'.val[addr.val]? = some (branch k (q.bit k) (marker ||| id) old)
  link : ∀ node, tr.val[parent.val]? = some node → parent < marker →
    tr'.val[parent.val]? = some (patch node old addr)
  frame : ∀ j : Std.U32, j ≠ addr → j ≠ parent → tr'.val[j.val]? = tr.val[j.val]?

variable {addr old id : Std.U32} {q : Key} {y : Std.U32 × Key}

private theorem shared_insert {x : Std.U32 × Key} (hx : x ∈ S) (hs : Shared S k)
    (ha : ∀ j, k < j → j ≤ 64 → q.bit j = x.2.bit j) :
    Shared (insert (id, q) S) k := fun a h b g j hj hm =>
  let one (a : Std.U32 × Key) (h : a ∈ insert (id, q) S) : a.2.bit j = x.2.bit j :=
    (Set.mem_insert_iff.mp h).elim (fun e => e ▸ ha j hj hm) (fun h => hs _ h _ hx _ hj hm)
  (one a h).trans (one b g).symm

private theorem part_insert (S : Keys) (id : Std.U32) (q : Key) (v : Bool) (k : Nat) :
    part (insert (id, q) S) k v =
      if v = q.bit k then insert (id, q) (part S k v) else part S k v := by
  ext b
  simp only [part, Set.mem_setOf_eq, Set.mem_insert_iff]
  split <;> simp only [Set.mem_insert_iff, Set.mem_setOf_eq] <;> grind

theorem join {x : Std.U32 × Key} (h : Tree tr S A k e) (hx : x ∈ S) (hs : Shared S k)
    (same : ∀ y ∈ S, y.2.bit k = x.2.bit k) (split : q.Split x.2 k) (hk : k < cap)
    (hne : e ≠ marker ||| id) (g : Graft tr tr' addr p e id q k)
    (fresh : addr ∉ A) (outside : p ∉ A) :
    Tree tr' (insert (id, q) S) (insert addr A) cap addr := by
  let v := q.bit k
  let B := fun b => if b = v then (∅ : Space) else A
  have hbranch : (branch k v (marker ||| id) e).bit.val = k := by
    cases hv : v <;> exact val32 (n := k) (by
      have := split.1
      omega)
  have hold := h.frame (tr' := tr')
    (fun j hj => g.frame j (fun eq => fresh (eq ▸ hj)) (fun eq => outside (eq ▸ hj)))
  have hdist : (branch k v (marker ||| id) e).zero ≠ (branch k v (marker ||| id) e).one := by
    cases v <;> first | exact hne | exact Ne.symm hne
  have hsep : ∀ b, addr ∉ B b ∧ ∀ j ∈ B b, j ∉ B (!b) := fun b => by
    have hnot : b ≠ v → (!b) = v := fun h => (Bool.eq_not_of_ne (Ne.symm h)).symm
    by_cases h : b = v <;> simp [B, h, hnot, fresh]

  refine .fork (B := B) g.marked g.put (hbranch.trans_lt hk) hdist
    (by
      rw [hbranch]
      exact shared_insert hx hs split.2.2) (by simp)
    (fun b => by
      unfold B
      split <;> simp) hsep fun b => ?_

  rw [hbranch, part_insert]
  change Tree _ (if b = v then _ else _) _ _ (child (branch k v _ _) b)
  by_cases he : b = v
  · subst b
    have empty : part S k v = ∅ := by
      ext y
      simp only [part, Set.mem_setOf_eq, Set.notMem_empty, iff_false]
      exact fun h => split.2.1 (h.2.symm.trans (same y h.1))
    have hc : child (branch k v (marker ||| id) e) v = marker ||| id := by cases v <;> rfl
    rw [if_pos rfl, empty, hc, show B v = ∅ from if_pos rfl,
      show insert (id, q) (∅ : Keys) = {(id, q)} by
        ext
        simp]
    exact Tree.leaf g.small

  · have all : part S k b = S := by
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h,
        (same y h).trans ((Bool.eq_not_of_ne split.2.1.symm).trans (Bool.eq_not_of_ne he).symm)⟩⟩
    have hc : child (branch k v (marker ||| id) e) b = e := by
      rw [Bool.eq_not_of_ne he]
      cases v <;> rfl
    rw [if_neg he, all, hc, show B b = A from if_neg he]
    exact hold

private theorem patch_child (b : infer.Branch) (h : b.zero ≠ b.one) (v : Bool) (a : Std.U32) :
    let b' := patch b (child b v) a
    b'.bit = b.bit ∧ child b' v = a ∧ child b' (!v) = child b (!v) := by
  cases v <;> simp [patch, child, h]

private theorem sides (b : infer.Branch) (v : Bool) (h : child b v ≠ child b (!v)) :
    b.zero ≠ b.one := by
  cases v <;> first | exact h | exact Ne.symm h

theorem rejoin {x : Std.U32 × Key} {parent : Std.U32} {B : Bool → Space}
    (he : e < marker) (get : tr.val[e.val]? = some node) (hb : node.bit.val < cap)
    (dist : node.zero ≠ node.one) (share : Shared S node.bit.val) (here : e ∈ A)
    (sub : ∀ b, B b ⊆ A) (sep : ∀ b, e ∉ B b ∧ ∀ j ∈ B b, j ∉ B (!b))
    (kids : ∀ b, Tree tr (part S node.bit.val b) (B b) node.bit.val (child node b))
    (hx : x ∈ S) (split : q.Split x.2 k) (hk : k < node.bit.val) (fresh : addr ∉ A)
    (g : Graft tr tr' addr parent old id q k) (v : Bool) (hv : v = q.bit node.bit.val)
    (whereAt : (parent = e ∧ old = child node v) ∨ parent ∈ B v)
    (left : Tree tr' (insert (id, q) (part S node.bit.val v)) (insert addr (B v))
      node.bit.val (if parent = e then addr else child node v)) :
    Tree tr' (insert (id, q) S) (insert addr A) cap e := by
  have hsep : parent ∉ B (!v) :=
    whereAt.elim (fun ⟨rfl, _⟩ => (sep _).1) (fun hm => (sep v).2 _ hm)
  have right := (kids (!v)).frame (tr' := tr')
    (fun j hj => g.frame j (fun eq => fresh (eq ▸ sub _ hj)) (fun eq => hsep (eq ▸ hj)))

  have hn : ∃ b, tr'.val[e.val]? = some b ∧ b.bit = node.bit ∧
      child b v = (if parent = e then addr else child node v) ∧
      child b (!v) = child node (!v) ∧ b.zero ≠ b.one := by
    by_cases h : parent = e
    · subst parent
      rw [(whereAt.resolve_right (sep v).1).2] at g
      obtain ⟨hbit, hl, hr⟩ := patch_child node dist v addr
      refine ⟨_, g.link _ get he, hbit, by rwa [if_pos rfl], hr, sides _ v ?_⟩
      rw [hl, hr]
      exact (kids _).fresh g.marked (fun ha => fresh (sub _ ha))

    · exact ⟨node, by rw [g.frame e (fun h => fresh (h ▸ here)) (Ne.symm h), get],
        rfl, by rw [if_neg h], rfl, dist⟩

  obtain ⟨b, hget, hbit, hl, hr, hne⟩ := hn
  let C := fun w => if w = v then insert addr (B w) else B w
  refine .fork (B := C) he hget (by rwa [hbit]) hne
    (by
      rw [hbit]
      exact shared_insert hx share (fun j hj => split.2.2 j (by omega)))
    (Set.mem_insert_of_mem _ here) (fun w j hj => ?_) (fun w => ?_) (fun w => ?_)

  · unfold C at hj
    split at hj
    · exact (Set.mem_insert_iff.mp hj).elim (fun e => e ▸ Set.mem_insert _ _)
        (fun h => Set.mem_insert_of_mem _ (sub w h))
    · exact Set.mem_insert_of_mem _ (sub w hj)

  · have hf : ∀ z, addr ∉ B z := fun z h => fresh (sub z h)
    have hne : e ≠ addr := fun h => fresh (h ▸ here)
    have hh : (!w) ≠ w := by cases w <;> decide
    simp only [C]
    split_ifs <;> grind

  · rw [hbit, part_insert, ← hv]
    by_cases hw : w = v
    · subst w
      rw [if_pos rfl, hl, show C v = insert addr (B v) from if_pos rfl]
      exact left
    · rw [if_neg hw, show C w = B w from if_neg hw, Bool.eq_not_of_ne hw, hr]
      exact right

variable {fuel : Nat}

def InsertAt (tr : Branches) (q : Key) (S : Keys) (A : Space) (e p : Std.U32)
    (cap fuel k : Nat) :=
  ∃ parent old, descend tr q (k + 1) e p fuel = ok (parent, old) ∧
    ((parent = p ∧ old = e) ∨ parent ∈ A) ∧
    ∀ {tr' addr id}, Graft tr tr' addr parent old id q k → addr ∉ A →
      (∀ x, (id, x) ∉ S) →
      Tree tr' (insert (id, q) S) (insert addr A) cap (if parent = p then addr else e)

theorem Tree.search (h : Tree tr S A cap e) (q : Key) (hp : p ∉ A) (hc : cap ≤ fuel)
    (hf : fuel ≤ 65) :
    ∃ (i : Std.U32) (x : Key) (last : Std.U32), (i, x) ∈ S ∧ i.val < 2^31 ∧
      descend tr q 0 e p fuel = ok (last, marker ||| i) ∧
      ∀ k, q.Split x k → k < cap → InsertAt tr q S A e p cap fuel k := by
  induction h generalizing fuel p with
  | @leaf i x cap hi =>
    refine ⟨i, x, p, by simp, hi, leaf_search _ _ _ _ hi hf, fun k hdiff hk =>
      ⟨p, _, leaf_search _ _ _ _ hi hf, .inl ⟨rfl, rfl⟩, fun {tr' addr id} g fresh hnew => ?_⟩⟩
    rw [if_pos rfl]
    have hne : marker ||| i ≠ marker ||| id := fun he => hnew x (by
      have h := congrArg UScalar.val he
      rw [leaf_val hi, leaf_val g.small] at h
      rw [← (UScalar.eq_of_val_eq (by omega) : i = id)]
      simp)

    refine join (.leaf hi) (x := (i, x)) (by simp) ?_
      (by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]) hdiff hk hne g fresh hp
    intro a ha b hb
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
    simp

  | @fork S A cap e node B he get hb dist share here sub sep kids ih =>
    let v := q.bit node.bit.val
    obtain ⟨i, x, last, hx, hi, hr, recur⟩ :=
      ih v (p := e) (fuel := fuel - 1) (sep v).1 (by omega) (by omega)
    have hfull := fork_search q p (tr := tr) (k := fuel) (stop := 0) (by decide) he get (by omega) hf
    rw [if_neg (Nat.not_lt_zero _)] at hfull
    refine ⟨i, x, last, hx.1, hi, hfull.trans hr, fun k hdiff hk => ?_⟩

    have hd := fork_search q p (tr := tr) (k := fuel) (stop := k + 1)
      (by
        have := hdiff.1
        omega) he get (by omega) hf
    rcases lt_trichotomy node.bit.val k with hs | hs | hs
    · rw [if_pos (by omega)] at hd
      refine ⟨p, e, hd, .inl ⟨rfl, rfl⟩, fun g fresh _ => ?_⟩
      rw [if_pos rfl]
      have ne : e ≠ marker ||| _ := fun eq => by
        have hlt : e.val < 2^31 := he
        rw [eq, leaf_val g.small] at hlt
        omega
      exact join (.fork he get hs dist share here sub sep kids) hx.1
        (fun a ha b hb j hj => share _ ha _ hb _ (by omega))
        (fun y hy => share y hy _ hx.1 k hs hdiff.1) hdiff hk ne g fresh hp

    · subst k
      exact (hdiff.2.1 hx.2.symm).elim

    · rw [if_neg (by omega)] at hd
      obtain ⟨parent, old, heq, at', insert⟩ := recur k hdiff hs
      have inA : parent ∈ A := at'.elim (fun h => h.1.symm ▸ here) (fun h => sub v h)
      refine ⟨parent, old, hd.trans heq, .inr inA, fun g fresh hnew => ?_⟩
      rw [if_neg (show parent ≠ p from fun eq => hp (eq ▸ inA))]
      exact rejoin he get hb dist share here sub sep kids hx.1 hdiff hs fresh g v rfl at'
        (insert g (fun h => fresh (sub v h)) (fun y h => hnew y h.1))

end Patricia
end SimplicityCore.Verification.Infer
