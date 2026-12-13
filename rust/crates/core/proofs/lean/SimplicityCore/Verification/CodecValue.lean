import SimplicityCore.Verification.CodecSpan
import SimplicityCore.Verification.Types

/-! Each pending witness stack describes the same values in a compact stream and a padded stream. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Jets
open Simplicity.Codec
open simplicity_core

namespace SimplicityCore.Verification.Codec

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

open Simplicity (Ty)
open Simplicity.BitMachine (encode)
open SimplicityCore.Verification.Types SimplicityCore.Verification.Sha256

/-! ### Compact and padded value encodings -/

def padded {A : Ty} (v : A.Sem) := (encode v).map (·.getD false)

@[simp] theorem padded_length {A : Ty} (v : A.Sem) : (padded v).length = A.bitSize := by
  rw [padded, List.length_map, Simplicity.BitMachine.encode_length]

theorem padded_match {A : Ty} {v : A.Sem} {d : Bytes} {p : Nat} (h : Reads d p (padded v)) : CellsMatch d p (encode v) := by
  intro j hj b he
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at he
  rw [h.bits j (by simpa only [padded, List.length_map] using hj)]
  simp only [padded, List.getElem_map, he]
  rfl

theorem Reads.append {d p xs ys} (h : Reads d p xs) (g : Reads d (p+xs.length) ys) : Reads d p (xs ++ ys) := by
  refine ⟨by simpa only [Room, List.length_append, ← Nat.add_assoc] using g.room, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hx : i < xs.length
  · rw [List.getElem_append_left hx, h.bits i hx]
  · rw [List.getElem_append_right (by omega), ← g.bits, show p+xs.length+(i-xs.length)=p+i by omega]

private inductive Values : List Ty → List Bool → List Bool → Prop where
  | nil : Values [] [] []
  | cons {A : Ty} {ts xs ys} (v : A.Sem) : Values ts xs ys → Values (A::ts) (compactEncode v ++ xs) (padded v ++ ys)

/-- A zero-width type has a value whose compact and padded encodings are both empty. -/
protected theorem zero_width_encodings (A : Ty) (hw : A.bitSize = 0) : ∃ v : A.Sem, compactEncode v = [] ∧ padded v = [] := by
  have inhabit (T : Ty) : Nonempty T.Sem := by
    induction T with
    | unit => exact ⟨()⟩
    | sum _ _ left _ => exact left.map Sum.inl
    | prod _ _ left right => exact left.map2 Prod.mk right

  obtain ⟨v⟩ := inhabit A
  exact ⟨v, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ((compactEncode_length v).trans hw.le)),
    List.eq_nil_of_length_eq_zero (by rw [padded_length, hw])⟩

private theorem Values.empty {ts xs ys A} (ha : Ty.bitSize A = 0) (h : Values ts xs ys) : Values (A::ts) xs ys := by
  obtain ⟨v, hc, hp⟩ := Codec.zero_width_encodings A ha
  simpa only [hc, hp, List.nil_append] using Values.cons v h

private theorem Values.pair {ts xs ys A B} (h : Values (A::B::ts) xs ys) : Values (.prod A B :: ts) xs ys := by
  match h with
  | .cons a (.cons b rest) =>
    simpa only [padded, encode, List.map_append, compactEncode, Simplicity.Merkle.compactBits, List.append_assoc] using
      Values.cons (A := .prod A B) (a, b) rest

private theorem Values.sum {ts xs ys A B} (bit : Bool) (h : Values ((if bit then B else A)::ts) xs ys) :
    Values (.sum A B :: ts) (bit::xs)
      ((bit :: List.replicate (max A.bitSize B.bitSize - (if bit then B else A).bitSize) false) ++ ys) := by
  match bit, h with
  | false, .cons v rest =>
    simpa [padded, encode, compactEncode, Simplicity.Merkle.compactBits, Ty.padL] using
      Values.cons (A := .sum A B) (.inl v) rest
  | true, .cons v rest =>
    simpa [padded, encode, compactEncode, Simplicity.Merkle.compactBits, Ty.padR] using
      Values.cons (A := .sum A B) (.inr v) rest

private def size (ts : List Ty) := (ts.map Ty.bitSize).sum
@[simp] private theorem size_cons (A ts) : size (A::ts) = Ty.bitSize A + size ts := by simp [size]

private theorem room_of_le {d : Bytes} {p m n : Nat} (h : Room d p n) (hmn : m ≤ n) : Room d p m := by
  unfold Room at *
  omega

private theorem room_shift {d e : Bytes} {p k m n : Nat} (h : Room d p n) (hl : e.length = d.length) (hkm : k + m ≤ n) :
    Room e (p + k) m := by
  rw [Room, hl, Nat.add_assoc]
  exact room_of_le h hkm

private theorem pad (n : Nat) (hn : n < 2^32) : Emits (List.replicate n false)
    (fun w d => codec.hash_compact_value_and_materialize_loop0_loop0 w d (u32 n)) := by
  induction n with
  | zero =>
    intro d p hr
    refine ⟨d, ?_, Writes.nil hr⟩
    dsimp only
    rw [codec.hash_compact_value_and_materialize_loop0_loop0, loop.eq_1]
    rfl

  | succ n ih =>
    rw [List.replicate_succ]
    intro d p hr
    obtain ⟨e, he, hw⟩ := (emit_bit false).seq (ih (by omega)) d p hr
    refine ⟨e, ?_, hw⟩

    dsimp only at he ⊢
    rw [codec.hash_compact_value_and_materialize_loop0_loop0, loop.eq_1]
    simp only [codec.hash_compact_value_and_materialize_loop0_loop0.body.eq_def _ _ (u32 (n+1)),
      positive32 hn, ↓reduceIte, dec32 hn, bind_tc_ok]
    obtain ⟨⟨w, b⟩, hb, he⟩ := bind_success he
    rw [show u32 false.toNat = 0#u32 from rfl] at hb
    rw [hb, bind_tc_ok]
    exact he

theorem next_bit {d : Bytes} {p : Nat} (hr : Room d p 0) :
    (∃ b, Reads d p [b] ∧ codec.BitReader.bits (reader p) d 1#u32 = ok (u32 b.toNat, reader (p+1))) ∨
    ∃ v r err, codec.BitReader.bits (reader p) d 1#u32 = ok (v, r) ∧ r.error = .Some err := by
  obtain ⟨⟨v, r⟩, he, _⟩ := WP.spec_imp_exists (BitReader.bits_total (reader p) d 1#u32)
  cases h : r.error with
  | some err => exact .inr ⟨v, r, err, he, h⟩

  | none =>
    have room := (bits_facts he h).2.2 (by decide)
    change Room d (u64 p).val 1 at room
    rw [val64 (show p < 2^64 from hr.2)] at room
    have hb : Reads d p [bitAt d p] := ⟨room, fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      rfl⟩
    exact .inl ⟨_, hb, read_bit hb⟩

/-! ### Witness traversal and materialization -/

private abbrev Stack := Slice Std.U32
variable {len : Nat} {τ : Fin len → Ty} {tys : Slice types.TyEntry} {tmrs : Slice Digest}
  {r : codec.BitReader} {w : codec.BitWriter} {s s' : Stack} {out d b : Bytes}
  {xs : List Bool} {ts : List Ty} {p q : Nat} {state state' : codec.BitHash}

private inductive Pending (τ : Fin len → Ty) (s : Stack) : Nat → List Ty → Prop where
  | nil : Pending τ s 0 []
  | push {k ts} (i : Fin len) : i.val + k < 2^32 → s.val[k]? = some (u32 i.val) → Pending τ s k ts → Pending τ s (k+1) (τ i :: ts)

private theorem Pending.set {k : Nat} (h : Pending τ s k ts) (i : Std.Usize) (v : Std.U32) (hi : k ≤ i.val) :
    Pending τ (s.set i v) k ts := by
  induction h with
  | nil => exact .nil
  | push j hj he _ ih => exact .push j hj (by rw [Slice.set_val_eq, List.getElem?_set_ne (by omega), he]) (ih (by omega))

private def ResultOf (d : Bytes) (p : Nat) (b : Bytes) (q : Nat) (xs : List Bool)
    (ts : List Ty) (r : codec.BitReader) (w : codec.BitWriter) (out : Bytes) (h : codec.BitHash) :=
  ∃ us vs, Values ts us vs ∧ Reads d p us ∧ Writes b q vs out ∧
    r = reader (p+us.length) ∧ w = writer (q+vs.length) ∧ Buffered (xs ++ us) h

private theorem ResultOf.map {ts' : List Ty} (h : ResultOf d p b q xs ts r w out state)
    (f : ∀ {us vs}, Values ts us vs → Values ts' us vs) : ResultOf d p b q xs ts' r w out state :=
  let ⟨us, vs, ha, hb⟩ := h
  ⟨us, vs, f ha, hb⟩

private def skipCount (A B : Ty) (bit : Bool) := max A.bitSize B.bitSize - (if bit then B else A).bitSize

private theorem ResultOf.sum {A B : Ty} {bit : Bool} {b' : Bytes}
    (hr : Reads d p [bit]) (hw : Writes b q (bit :: List.replicate (skipCount A B bit) false) b')
    (h : ResultOf d (p+1) b' (q+1+skipCount A B bit) (xs ++ [bit]) ((if bit then B else A)::ts) r w out state) :
    ResultOf d p b q xs (.sum A B::ts) r w out state := by
  obtain ⟨us, vs, ha, hb, hc, he, hf, hg⟩ := h
  have hl : q + (bit :: List.replicate (skipCount A B bit) false).length = q+1+skipCount A B bit := by
    simp
    omega
  rw [← hl] at hc hf

  refine ⟨_, _, ha.sum bit, hr.append hb, hw.append hc, ?_, ?_, ?_⟩
  · rw [he, List.length_cons]
    congr 1
    omega

  · rw [hf, List.length_append, Nat.add_assoc]
    rfl

  · rw [List.append_assoc] at hg
    exact hg

private theorem get_entry {α : Type} (a : Slice α) (x : Std.U32) (hx : x.val < a.length) :
    ¬ UScalar.cast .Usize x ≥ Slice.len a ∧ Slice.index_usize a (UScalar.cast .Usize x) = ok (a.val[x.val]'hx) := by
  refine ⟨?_, slice_index_eq a (U32.cast_Usize_val_eq x) hx⟩
  change ¬ (Slice.len a).val ≤ _
  rw [Slice.len_val, U32.cast_Usize_val_eq]
  omega

private theorem pop {i : Fin len} {k : Nat} (hs : s.val[k]? = some (u32 i.val)) (hk : k+1 < 2^32) :
    core.num.U32.wrapping_sub (u32 (k+1)) 1#u32 = ok (u32 k) ∧
    ¬ UScalar.cast .Usize (u32 k) ≥ Slice.len s ∧ Slice.index_usize s (UScalar.cast .Usize (u32 k)) = ok (u32 i.val) := by
  have hl : k < s.length := (List.getElem?_eq_some_iff.mp hs).choose
  have hx := val32 (n := k) (by omega)
  obtain ⟨h1, h2⟩ := get_entry s (u32 k) (by rwa [hx])
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hs

  refine ⟨?_, h1, by simpa only [hx, hs] using h2⟩
  have h1 : (1#u32).val ≤ (u32 (k + 1)).val := by
    rw [val32 hk]
    exact Nat.le_add_left _ _
  rw [sub32 h1, val32 hk]
  rfl

private theorem skip_sum (a b width : Std.U32) (A B : Ty) (bit : Bool)
    (ha : a.val = A.bitSize) (hb : b.val = B.bitSize) (hw : width.val = (Ty.sum A B).bitSize) :
    ∃ m, (if a > b then ok a else ok b) = ok m ∧ core.num.U32.wrapping_sub width 1#u32 = ok m ∧
      core.num.U32.wrapping_sub m (if bit then b else a) = ok (u32 (skipCount A B bit)) := by
  let m := if a > b then a else b
  have hm : m.val = max A.bitSize B.bitSize := by
    simp only [m, gt_iff_lt, UScalar.lt_equiv]
    split <;> omega
  rw [Ty.bitSize] at hw

  refine ⟨m, by
    unfold m
    split <;> rfl, ?_, ?_⟩
  · have h1 : (1#u32).val ≤ width.val := by
      change 1 ≤ width.val
      omega
    rw [sub32 h1]
    exact congrArg ok (eq32 (x := m) (by
      change m.val = width.val - 1
      omega)).symm

  · cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, skipCount] <;> rw [sub32 (by omega), hm] <;> simp only [ha, hb]

private theorem Values.empty_right {A B ts us vs} (hw : Ty.bitSize B = 0) (h : Values (A::ts) us vs) :
    Values (.prod A B::ts) us vs := by
  cases h with | cons a ha => exact Values.pair (.cons a (.empty hw ha))

private theorem dec64 {x y : Std.U64} (h : y.val ≤ x.val) : ∃ z, (x - y) = ok z ∧ z.val = x.val - y.val :=
  WP.spec_imp_exists (by
    step as ⟨z, hz⟩
    exact hz)

private theorem zero_branch_eq {α : Type} {t : types.TyEntry}
    (htp : t.tag ≠ types.TY_UNIT → t.tag = types.TY_PROD) (fail_val : α) (f : RustM α) :
    (if t.tag != types.TY_UNIT then
        if t.tag != types.TY_PROD then ok fail_val else f
      else f) = f := by
  simp only [bne_iff_ne]
  split
  · rw [if_neg (not_not.mpr (htp ‹_›))]
  · rfl

private theorem traversal (hwf : WfTyArena tys tmrs len τ) (steps : Std.U64) (cur : Std.U32) {k : Nat}
    (hc : cur.val < len) (hk : cur.val + k < 2^32) (hp : Pending τ s k ts)
    (hr : Room d p 0) (hb : Buffered xs state) (hw : Room b q ((τ ⟨cur.val, hc⟩).bitSize + size ts))
    (hl : xs.length + ((τ ⟨cur.val, hc⟩).bitSize + size ts) < 2^32)
    (run : codec.hash_compact_value_and_materialize_loop0 (reader p) d tys s (writer q) b state cur (u32 k) steps =
      ok (r, s', w, out, state', true)) : ResultOf d p b q xs (τ ⟨cur.val, hc⟩ :: ts) r w out state' := by
  induction steps using WellFounded.induction (measure (fun x : Std.U64 => x.val)).wf generalizing cur k s ts p q b xs state with
  | h steps ih =>
    have hcur := lt_of_lt_of_le hc hwf.len_le_tys
    obtain ⟨hn, hget⟩ := get_entry tys cur hcur
    let t := tys.val[cur.val]'hcur
    change _ = ok t at hget
    have ht : t.bit_width.val = (τ ⟨cur.val, hc⟩).bitSize := (hwf.entry_wf ⟨cur.val, hc⟩).1

    rw [codec.hash_compact_value_and_materialize_loop0, loop.eq_1] at run
    simp only [codec.hash_compact_value_and_materialize_loop0.body.eq_def
      d tys (reader p) s (writer q) b state cur (u32 k) steps] at run
    by_cases hf : steps > 0#u64
    case neg =>
      rw [if_neg hf] at run
      cases run

    obtain ⟨next, he, hnext⟩ := dec64 (x := steps) (y := 1#u64) hf
    have ih := @ih next (show next.val < steps.val by
      change steps.val > 0 at hf
      change next.val = steps.val - 1 at hnext
      omega)
    simp only [if_pos hf, he, bind_tc_ok, lift, slice_len_ok, hn, hget] at run

    by_cases hz : t.bit_width = 0#u32
    · have hzero : (τ ⟨cur.val, hc⟩).bitSize = 0 := ht.symm.trans (congrArg UScalar.val hz)
      rw [hzero, Nat.zero_add] at hw hl
      have htp : t.tag ≠ types.TY_UNIT → t.tag = types.TY_PROD := fun hne => by
        rcases (hwf.entry_wf ⟨cur.val, hc⟩).2.2.2 with ⟨h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩
        · exact absurd h hne
        · rw [h, Ty.bitSize] at hzero
          omega
        · exact h

      simp only [hz, ↓reduceIte] at run
      rw [zero_branch_eq htp] at run
      cases hp with
      | nil =>
        simp only [show u32 0 = 0#u32 from rfl, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨rfl, _, rfl, rfl, rfl, _⟩ := run
        exact ⟨[], [], .empty hzero .nil, ⟨hr, fun _ hj => by cases hj⟩, Writes.nil hw, rfl, rfl, by simpa only [List.append_nil] using hb⟩

      | @push k ts i hi hidx hs =>
        obtain ⟨hsub, hle, hpop⟩ := pop hidx (by omega)
        have hk' : u32 (k+1) ≠ 0#u32 := ne_of_gt (positive32 (by omega))
        have hi' : (u32 i.val).val = i.val := val32 (by omega)
        have hrec := ih (s := s) (k := k) (p := p) (b := b) (q := q) (u32 i.val)
          (hi'.symm ▸ i.isLt) (hi'.symm ▸ hi) hs hr hb
        simp only [hi', Fin.eta] at hrec
        simp only [hk', ↓reduceIte, hsub, hpop, hle, bind_tc_ok] at run
        exact (hrec hw hl run).map (Values.empty hzero)

    · obtain ⟨hleft, hright, shape⟩ : ∃ (hl : t.left.val < cur.val) (hr : t.right.val < cur.val),
          let A := τ ⟨t.left.val, by omega⟩
          let B := τ ⟨t.right.val, by omega⟩
          (t.tag = types.TY_SUM ∧ τ ⟨cur.val, hc⟩ = .sum A B) ∨ (t.tag = types.TY_PROD ∧ τ ⟨cur.val, hc⟩ = .prod A B) := by
        rcases (hwf.entry_wf ⟨cur.val, hc⟩).2.2.2 with ⟨_, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩
        · rw [h, Ty.bitSize] at ht
          exact (hz (UScalar.eq_of_val_eq ht)).elim
        · exact ⟨a, b, .inl h⟩
        · exact ⟨a, b, .inr h⟩

      have hL := hleft.trans hc
      have hR := hright.trans hc
      let i : Fin len := ⟨_, hL⟩
      let j : Fin len := ⟨_, hR⟩
      let a := tys.val[t.left.val]'(hL.trans_le hwf.len_le_tys)
      let c := tys.val[t.right.val]'(hR.trans_le hwf.len_le_tys)
      obtain ⟨hnL, hgetL⟩ := get_entry tys t.left (hL.trans_le hwf.len_le_tys)
      obtain ⟨hnR, hgetR⟩ := get_entry tys t.right (hR.trans_le hwf.len_le_tys)
      change _ = ok a at hgetL
      change _ = ok c at hgetR
      have ha : a.bit_width.val = (τ i).bitSize := (hwf.entry_wf i).1
      have hc' : c.bit_width.val = (τ j).bitSize := (hwf.entry_wf j).1
      simp only [hz, ↓reduceIte, show ¬ t.left ≥ cur from Nat.not_le_of_lt hleft,
        show ¬ t.right ≥ cur from Nat.not_le_of_lt hright, hnL, hnR, hgetL, hgetR, bind_tc_ok] at run
      unfold i at ha
      unfold j at hc'

      rcases shape with ⟨tag, shape⟩ | ⟨tag, shape⟩ <;> rw [shape] at ht hw hl ⊢
      · rcases next_bit hr with ⟨bit, hbit, hread⟩ | ⟨x, rr, err, hread, herr⟩
        · obtain ⟨m, hm, hm', hskip⟩ := skip_sum _ _ _ (τ i) (τ j) bit ha hc' ht
          let child := if bit then t.right else t.left
          have hchild : child.val < cur.val := by
            unfold child
            split <;> assumption
          have hty : τ ⟨child.val, hchild.trans hc⟩ = (if bit then τ j else τ i) := by cases bit <;> rfl
          let n := skipCount (τ i) (τ j) bit
          have hsize : 1+n+(if bit then τ j else τ i).bitSize = t.bit_width.val := by
            rw [ht, Ty.bitSize]
            unfold n skipCount i j
            split <;> omega

          rw [← ht] at hl hw
          obtain ⟨h', hpush, hbuf⟩ := hb.push bit (by omega)
          obtain ⟨buf, hput, hwrite⟩ := emit_bit bit b q (room_of_le hw (by
            change 1 ≤ _
            omega))
          obtain ⟨buf', hpad, hw'⟩ := pad n (by omega) buf (q+1)
            (by
              rw [List.length_replicate]
              exact room_shift hw hwrite.len (by omega))
          dsimp only at hput hpad
          rw [List.length_replicate] at hpad

          have hsel : (if u32 bit.toNat = 0#u32 then ok t.left else ok t.right) = ok child := by cases bit <;> rfl
          have hx : (if u32 bit.toNat = 0#u32 then ok a.bit_width else ok c.bit_width) =
              ok (if bit then c.bit_width else a.bit_width) := by cases bit <;> rfl
          unfold n at hpad
          simp only [tag, ty_sum_ne_prod, ↓reduceIte, hm, hm', bind_tc_ok, bne_self_eq_false, Bool.false_eq_true,
            hread, Std.uncurry, show (reader (p+1)).error = .None from rfl, hpush, hput, List.length_singleton, hsel, hx, hskip,
            hpad] at run

          have hrec := ih child (hchild.trans hc) (by omega) hp hbit.room hbuf (q := q+1+n) (b := buf')
          rw [hty] at hrec
          have hroom' : Room buf' (q + 1 + n) ((if bit then τ j else τ i).bitSize + size ts) := by
            rw [Nat.add_assoc]
            exact room_shift hw (hw'.len.trans hwrite.len) (by omega)
          exact ResultOf.sum hbit (hwrite.append hw') (hrec hroom' (by
            rw [List.length_append, List.length_singleton]
            omega) run)

        · obtain ⟨m, hm, hm', _⟩ := skip_sum _ _ _ (τ i) (τ j) false ha hc' ht
          simp only [tag, ty_sum_ne_prod, ↓reduceIte, hm, hm', bind_tc_ok, bne_self_eq_false, Bool.false_eq_true, hread, Std.uncurry,
              herr] at run
          cases run

      · rw [Ty.bitSize] at ht hw hl
        have hle : ¬ a.bit_width > t.bit_width := by
          change ¬ a.bit_width.val > t.bit_width.val
          omega
        have hsub : core.num.U32.wrapping_sub t.bit_width a.bit_width = ok c.bit_width := by
          rw [sub32 (le_of_not_gt hle)]
          exact congrArg ok (eq32 (x := c.bit_width) (by omega)).symm
        simp only [tag, hle, hsub, bind_tc_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run

        by_cases hza : a.bit_width = 0#u32
        · have h0 : (τ i).bitSize = 0 := ha.symm.trans (congrArg UScalar.val hza)
          simp only [hza, ↓reduceIte] at run
          exact ResultOf.map (ih t.right hR (by omega) hp hr hb (room_of_le hw (by omega)) (by omega) run)
            (fun h => .pair (.empty h0 h))

        simp only [hza, ↓reduceIte, bne_iff_ne] at run
        by_cases hzc : c.bit_width = 0#u32
        · have h0 : (τ j).bitSize = 0 := hc'.symm.trans (congrArg UScalar.val hzc)
          rw [if_neg (not_not.mpr hzc)] at run
          exact ResultOf.map (ih t.left hL (by omega) hp hr hb (room_of_le hw (by omega)) (by omega) run) (Values.empty_right h0)

        rw [if_pos hzc] at run
        let idx := UScalar.cast .Usize (u32 k)
        have hv : idx.val = k := (U32.cast_Usize_val_eq _).trans (val32 (by omega))
        by_cases hfull : UScalar.cast .Usize (u32 k) ≥ Slice.len s
        · simp only [hfull, ↓reduceIte, codec.BitReader.fail, reader, bind_tc_ok] at run
          cases run

        have hidx : idx.val < s.length := by
          simpa only [ge_iff_le, UScalar.le_equiv, Slice.len_val, not_le] using hfull
        simp only [hfull, ↓reduceIte, slice_update_ok s (UScalar.cast .Usize (u32 k)) t.right hidx,
          inc32, val32 (show k < 2^32 by omega), bind_tc_ok] at run

        have hks : k < s.length := by omega
        have hp' : Pending τ (s.set idx t.right) (k+1) (τ j :: ts) :=
          .push j (by
            dsimp [j]
            omega)
            (by
              rw [Slice.set_val_eq, hv, List.getElem?_set_self hks]
              exact congrArg some (eq32 rfl))
            (hp.set idx t.right hv.ge)
        rw [Nat.add_assoc, ← size_cons] at hw hl
        exact (ih t.left hL (by omega) hp' hr hb hw hl run).map Values.pair

/-- A successful pass consumes exactly one compact value.
Its hash and padded cells describe that value and all other bits are preserved. -/
theorem hash_compact_value_and_materialize_refines {ty : Std.U32} {digest : Digest}
    (hwf : WfTyArena tys tmrs len τ) (ht : ty.val < len) (hr : Room d p 0) (hq : q < 2^32)
    (run : codec.hash_compact_value_and_materialize (reader p) d tys ty s (writer q) b = ok (.Ok digest, r, s', w, out)) :
    ∃ v : (τ ⟨ty.val, ht⟩).Sem,
      Reads d p (compactEncode v) ∧ r = reader (p + (compactEncode v).length) ∧
      Writes b q (padded v) out ∧ CellsMatch out q (encode v) ∧
      w = writer (q + (τ ⟨ty.val, ht⟩).bitSize) ∧ q + (τ ⟨ty.val, ht⟩).bitSize < 2^32 ∧
      toBytesList digest = (Simplicity.Merkle.valueHash v).toBytes := by
  obtain ⟨hn, hget⟩ := get_entry tys ty (ht.trans_le hwf.len_le_tys)
  let e := tys.val[ty.val]'(ht.trans_le hwf.len_le_tys)
  change _ = ok e at hget
  have he : e.bit_width.val = (τ ⟨ty.val, ht⟩).bitSize := (hwf.entry_wf ⟨ty.val, ht⟩).1
  let z : Std.U64 := ⟨(writer q).pos.bv + (UScalar.cast .U64 e.bit_width).bv⟩
  have hz : z.val = q + (τ ⟨ty.val, ht⟩).bitSize := by
    have hl : e.bit_width.val < 2^32 := e.bit_width.hBounds
    change ((u64 q).bv + (UScalar.cast .U64 e.bit_width).bv).toNat = _
    rw [BitVec.toNat_add, UScalar.bv_toNat, UScalar.bv_toNat, U32.cast_U64_val_eq, val64 (by omega), Nat.mod_eq_of_lt (by omega), he]

  simp only [codec.hash_compact_value_and_materialize, lift, slice_len_ok, hn, hget,
    u64_wrap_add (writer q).pos (UScalar.cast .U64 e.bit_width), bind_tc_ok, ↓reduceIte] at run
  split at run
  · cases run
  rename_i hmax
  split at run
  · cases run
  split at run
  · cases run
  rename_i hend
  rw [gt_iff_lt, UScalar.lt_equiv, U32.cast_U64_val_eq, u32_max_val, hz] at hend
  have hbound : q + (τ ⟨ty.val, ht⟩).bitSize < 2^32 := by omega

  obtain ⟨fit, hfit, _⟩ := WP.spec_imp_exists (fits_total (Slice.len b) z)
  rw [hfit] at run
  simp only [bind_tc_ok] at run
  cases fit
  · cases run
  have hroom := fits_iff.mp hfit
  rw [hz, Slice.len_val] at hroom
  have hw : Room b q ((τ ⟨ty.val, ht⟩).bitSize + size []) :=
    ⟨hroom, lt_trans hbound (by decide)⟩
  rw [gt_iff_lt, UScalar.lt_equiv, show codec.MAX_WITNESS_CELLS.val = 5242880 by
    unfold codec.MAX_WITNESS_CELLS
    rfl] at hmax
  simp only [↓reduceIte, u64_wrap_add, u64_wrap_mul, bind_tc_ok] at run

  obtain ⟨⟨r1, s1, w1, b1, h1, done1⟩, hloop, run⟩ := bind_success run
  dsimp only [Std.uncurry] at run
  split at run
  case h_2 => cases run
  split at run
  · cases run
  split at run
  case isFalse => cases run
  subst done1
  split at run
  · cases run

  obtain ⟨us, vs, ha, hread, hwrite, hr', hw', hbuf⟩ := traversal hwf _ ty ht ty.hBounds
    Pending.nil hr buffered_empty hw (by
      change 0 + ((τ ⟨ty.val, ht⟩).bitSize + 0) < 2^32
      omega) hloop
  cases ha with | cons v tail =>
    cases tail
    simp only [List.append_nil, List.nil_append, padded_length] at hread hwrite hr' hw' hbuf
    obtain ⟨a, hf, hash⟩ := hbuf.finish (by
      have := compactEncode_length v
      omega)
    rw [hf, bind_tc_ok] at run
    cases run
    exact ⟨v, hread, hr', hwrite, padded_match hwrite.reads, hw', hbound, hash⟩

end SimplicityCore.Verification.Codec
