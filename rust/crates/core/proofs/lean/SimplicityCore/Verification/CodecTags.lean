/- Range checks on arbitrary decoded fields, including invalid codes. -/
import SimplicityCore.Verification.BitcoinCodec

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Jets
open Simplicity.Codec
open simplicity_core

namespace SimplicityCore.Verification.Codec

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

section
variable {d : Bytes} {r r' : codec.BitReader}

private theorem shl_one {v : Std.U32} {k : Nat} (h : v.val < 2^k) (b : Bool) :
    ((⟨v.bv.shiftLeft (1#u32).val⟩ : Std.U32) ||| UScalar.cast_fromBool .U32 b).val <
      2^(k+1) := by
  rw [UScalar.val_or]
  apply Nat.or_lt_two_pow
  · change (v.bv <<< 1).toNat < _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,UScalar.bv_toNat,Nat.pow_succ]
    exact lt_of_le_of_lt (Nat.mod_le ..) (Nat.mul_lt_mul_of_pos_right h (by decide))
  · exact lt_of_lt_of_le (by cases b <;> decide : (UScalar.cast_fromBool .U32 b).val < 2^1)
      (Nat.pow_le_pow_right (by decide) (by omega))

private theorem read_bound (pos : Std.U64) (width : Std.U32) :
    codec.BitReader.read_loop pos d width 0#u32 ⦃ fun (_,x) => x.val < 2^width.val ⦄ := by
  unfold codec.BitReader.read_loop
  apply loop.spec_decr_nat (measure := fun (_,w,_) => w.val)
    (inv := fun (_,w,v) => w.val ≤ width.val ∧ v.val < 2^(width.val-w.val))
  · rintro ⟨i,w,v⟩ ⟨hle,hv⟩
    have hv' := hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le width.val w.val))
    unfold codec.BitReader.read_loop.body
    dsimp only
    split
    · rename_i hp
      obtain ⟨w',he,hw⟩ := u32_sub_ok (x := w) (y := 1#u32) hp
      change w'.val = w.val-1 at hw
      change w.val > 0 at hp
      simp only [he,bind_tc_ok,lift,slice_len_ok,u64_shr_ok _ 3#u32 (by decide),
        shl32 _ 1#u32 (by decide),u64_wrap_add]
      wire_steps
      all_goals
        rw [show width.val-w'.val = width.val-w.val+1 by omega]
        exact ⟨by omega,shl_one hv _,by omega⟩
    · exact (WP.spec_ok _).mpr hv'
  · exact ⟨le_rfl,by simp⟩

private theorem bits_bound (r : codec.BitReader) (d : Bytes) (width : Std.U32) :
    ∃ x r', codec.BitReader.bits r d width = ok (x,r') ∧ x.val < 2^width.val := by
  have hz : (0#u32).val < 2^width.val := Nat.pow_pos (by decide)
  obtain ⟨s,he,_⟩ := WP.spec_imp_exists (BitReader.fail_total r .Range)
  unfold codec.BitReader.bits codec.BitReader.read
  split <;> simp only [he,bind_tc_ok] <;> split
  all_goals first
    | exact ⟨_,_,rfl,hz⟩
    | (obtain ⟨⟨_,x⟩,hx,hl⟩ := WP.spec_imp_exists (read_bound (d := d) _ width)
       rw [hx,bind_tc_ok]
       dsimp only [Std.uncurry]
       split <;> first | exact ⟨_,_,rfl,hz⟩ | exact ⟨_,_,rfl,hl⟩)

private def tagOf (a b c : Std.U32) :=
  let t : Std.U32 := ⟨a.bv.shiftLeft 3⟩
  if t < codec.WORD then
    let u := t ||| (⟨b.bv.shiftLeft 1⟩ : Std.U32)
    if u < codec.HIDDEN then u ||| c else u
  else t

def tagBits (n : Nat) :=
  if n < 12 then field n 5 else if n < 16 then field (n/2) 4 else field (n/8) 2

private theorem tags : ∀ a b : Fin 4, ∀ c : Fin 2,
    let x := (⟨(u32 a.val).bv.shiftLeft 3⟩ : Std.U32)
    let y := x ||| (⟨(u32 b.val).bv.shiftLeft 1⟩ : Std.U32)
    let t := (tagOf (u32 a.val) (u32 b.val) (u32 c.val)).val
    (t ≤ 12 ∨ t = 14 ∨ t = 16 ∨ t = 24) ∧
      tagBits t = if x < codec.WORD then
        if y < codec.HIDDEN then field a.val 2 ++ field b.val 2 ++ field c.val 1
        else field a.val 2 ++ field b.val 2
      else field a.val 2 := by
  unfold tagOf codec.WORD codec.HIDDEN
  decide +kernel

theorem tag_bound (r : codec.BitReader) (d : Bytes) :
    ∃ t r', codec.read_tag r d = ok (t,r') ∧
      (t.val ≤ 12 ∨ t.val = 14 ∨ t.val = 16 ∨ t.val = 24) ∧
      (r'.error = .None → Consumes d r (tagBits t.val) r') := by
  obtain ⟨a,r1,h1,ha⟩ := bits_bound r d 2#u32
  obtain ⟨b,r2,h2,hb⟩ := bits_bound r1 d 2#u32
  obtain ⟨c,r3,h3,hc⟩ := bits_bound r2 d 1#u32
  have hh := tags ⟨a.val,ha⟩ ⟨b.val,hb⟩ ⟨c.val,hc⟩
  dsimp only [tagOf] at hh
  rw [← eq32 (x := a) rfl,← eq32 (x := b) rfl,← eq32 (x := c) rfl] at hh
  simp only [codec.read_tag,h1,h2,h3,bind_tc_ok,Std.uncurry,shl32 _ 3#u32 (by decide),
    shl32 _ 1#u32 (by decide),lift,show (3#u32).val = 3 by rfl,show (1#u32).val = 1 by rfl]
  split_ifs at * <;> refine ⟨_,_,rfl,hh.1,fun h => ?_⟩ <;> rw [hh.2]
  · have c3 := (bits_consumed h3 h (by intro hx; contradiction)).2
    have c2 := (bits_consumed h2 c3.clean (by intro hx; contradiction)).2
    exact ((bits_consumed h1 c2.clean (by intro hx; contradiction)).2.append c2).append c3
  · have c2 := (bits_consumed h2 h (by intro hx; contradiction)).2
    exact (bits_consumed h1 c2.clean (by intro hx; contradiction)).2.append c2
  · exact (bits_consumed h1 h (by intro hx; contradiction)).2

def ValidTag (profile : codec.Profile) (n : WireNode) := n.tag ≤ 10 ∨ n.tag = 12 ∨ n.tag = 14 ∨
    (n.tag = 16 ∧ n.right < 32) ∨ (n.tag = 24 ∧ n.left < jetCount profile)

theorem decode_record_tag {mode profile i hidden used node hidden' used'}
    (run : codec.decode_record r d mode profile i hidden used =
      ok (.Ok node,r',hidden',used')) : ValidTag profile (record node) := by
  have span := decode_record_span run
  obtain ⟨tag,r1,ht,ht',_⟩ := tag_bound r d
  simp only [codec.decode_record,ht,bind_tc_ok,Std.uncurry,
    show 0#u32 ≤ tag from Nat.zero_le _,↓reduceIte] at run
  split at run
  · rename_i h
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨⟨_,_⟩,_,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    exact .inl (le_trans (show tag.val ≤ 7 from h) (by decide))
  split at run
  · obtain ⟨⟨res,rr⟩,he,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok id =>
      dsimp only [Std.uncurry] at run
      split at run <;> cases run
      obtain ⟨j,hj,_⟩ := decode_jet_sound he
      rw [hj]
      exact .inr (.inr (.inr (.inr ⟨rfl,by
        change (u32 j.val).val < jetCount profile
        rw [val32 (lt_trans j.isLt (by cases profile <;> simp only [jetCount] <;> decide))]; exact j.isLt⟩)))
  · obtain ⟨⟨res,_⟩,_,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok _ =>
      simp only [Std.uncurry,lift,bind_tc_ok,slice_len_ok,u32_wrap_add] at run
      split at run
      · obtain ⟨⟨_,_⟩,_,run⟩ := bind_success run
        dsimp only [Std.uncurry] at run
        split at run <;> cases run
        exact .inr (.inl rfl)
      · cases run
  · obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨⟨_,_⟩,_,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    exact .inr (.inr (.inr (.inl ⟨rfl,(span (by unfold codec.WORD; rfl)).1⟩)))
  · obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨⟨_,_⟩,_,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    exact .inl le_rfl
  · obtain ⟨rr,hf,run⟩ := bind_success run
    split at run <;> cases run
    exact (fail_error hf (by assumption)).elim
  · rename_i _ _ _ h16 _ h11
    split at run <;> cases run
    have a : tag.val ≠ 16 := fun h => h16 (UScalar.eq_of_val_eq h)
    have b : tag.val ≠ 11 := fun h => h11 (UScalar.eq_of_val_eq h)
    have c : tag.val ≠ 24 := fun h => by
      have : tag = 24#u32 := UScalar.eq_of_val_eq h
      contradiction
    unfold ValidTag record; dsimp; omega

end

section
/- Local edge validation and the prefix invariant of the decoder. -/
def records (w : Wire) (k : Nat) := (w.val.take k).map record
def Extends (w : Wire) (k : Nat) (l : List WireNode) :=
  ∀ i, i < k → ∀ hi : i < w.length, l[i]? = some (record (w.val[i]'hi))

variable {w : Wire} {k : Nat} {l : List WireNode} {i : Std.U32} {n : codec.WireNode}

theorem records_extends (w : Wire) (k : Nat) : Extends w k (records w k) := by
  intro i h hi
  rw [records,List.getElem?_map,List.getElem?_take_of_lt h,List.getElem?_eq_getElem hi]
  rfl

@[simp] theorem records_length (hw : k ≤ w.length) : (records w k).length = k := by
  rw [records,List.length_map,List.length_take,Nat.min_eq_left hw]

private theorem hidden_iff {idx : Nat} {n : codec.WireNode} (he : l[idx]? = some (record n)) :
    hidden l idx ↔ n.tag = codec.HIDDEN := by
  simp only [Simplicity.Codec.hidden,he,Option.some.injEq,exists_eq_left',record]
  exact ⟨fun h => UScalar.eq_of_val_eq (by unfold codec.HIDDEN; exact h),
    fun h => by rw [h]; unfold codec.HIDDEN; decide⟩

theorem check_edges_sound (h : codec.check_edges w i n = ok (.Ok ())) (ext : Extends w i.val l) :
    ValidEdges l i.val (record n) := by
  simp only [codec.check_edges,lift,bind_tc_ok,slice_len_ok] at h
  split at h
  · rename_i hge
    rw [ge_iff_le,UScalar.le_equiv,show codec.IDEN.val = 8 by unfold codec.IDEN; decide] at hge
    simp [ValidEdges,record,WireNode.children,show ¬ n.tag.val < 4 by omega,Nat.not_lt.mpr hge]
  rename_i hlt
  rw [ge_iff_le,UScalar.le_equiv,show codec.IDEN.val = 8 by unfold codec.IDEN; decide] at hlt
  split at h
  · cases h
  rename_i hl
  have hL : n.left.val < i.val := Nat.lt_of_not_ge hl
  split at h
  · cases h
  rename_i hx
  rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq] at hx
  have hli := Nat.lt_of_not_ge hx
  have hlh := hidden_iff (ext _ hL hli)
  rw [slice_index_eq w (U32.cast_Usize_val_eq n.left) hli,bind_tc_ok] at h
  split at h
  · rename_i hb
    rw [UScalar.le_equiv,show codec.DISCONNECT.val = 3 by unfold codec.DISCONNECT; decide] at hb
    split at h
    · cases h
    rename_i hr
    have hR : n.right.val < i.val := Nat.lt_of_not_ge hr
    split at h
    · cases h
    rename_i hy
    rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq] at hy
    have hri := Nat.lt_of_not_ge hy
    have hrh := hidden_iff (ext _ hR hri)
    rw [slice_index_eq w (U32.cast_Usize_val_eq n.right) hri,bind_tc_ok] at h
    simp only [ValidEdges,record,WireNode.children,show n.tag.val < 4 by omega,↓reduceIte,
      List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,exists_or,or_and_right,
      exists_eq_left,hlh,hrh]
    have hc : n.tag = codec.CASE → n.tag.val = 1 := by
      intro ht; rw [ht]; unfold codec.CASE; decide
    simp only [bne_iff_ne] at h
    refine ⟨⟨hL,hR⟩,?_⟩
    split_ifs at h <;> try cases h
    · rename_i h1 h2 h3
      exact fun _ => ⟨hc (not_not.mp h2),fun e => h3 (eq_true e.2).symm⟩
    · rename_i h1 h2 h3 _
      exact fun _ => ⟨hc (not_not.mp h3),fun e => h1 e.1⟩
    · rintro (h|h) <;> contradiction
  · rename_i hb
    rw [UScalar.le_equiv,show codec.DISCONNECT.val = 3 by unfold codec.DISCONNECT; decide] at hb
    have hne : n.tag ≠ codec.CASE := by
      intro ht; rw [ht] at hb; exact hb (by unfold codec.CASE; decide)
    simp only [ValidEdges,record,WireNode.children,show ¬ n.tag.val < 4 by omega,
      show n.tag.val < 8 by omega,↓reduceIte,List.mem_singleton,forall_eq,exists_eq_left,hlh]
    simp only [bne_iff_ne] at h
    split at h
    · cases h
    exact ⟨hL,fun ha => (by contradiction)⟩

/-- Local conditions only depend on strictly earlier entries. -/
def Checked (profile : codec.Profile) (d : Bytes) (w : Wire) (k : Nat) :=
  ∀ i (hi : i < w.length), i < k →
    let n := w.val[i]'hi
    WordSpan d n ∧ ValidTag profile (record n) ∧ ∀ l, Extends w i l → ValidEdges l i (record n)

variable {profile : codec.Profile}

theorem Checked.set {d : Bytes} {j : Std.Usize} (old : Checked profile d w k)
    (hj : j.val = k) (hk : k < w.length) (hspan : WordSpan d n)
    (htag : ValidTag profile (record n)) (hedge : codec.check_edges w (u32 k) n = ok (.Ok ())) (hb : k < 2^32) :
    Checked profile d (w.set j n) (k+1) := by
  intro i hi he
  have ext : ∀ l, Extends (w.set j n) i l → Extends w i l := by
    intro l h x hx hlen
    have hx' : x < (w.set j n).length := by rw [Slice.set_length]; exact hlen
    simpa only [Slice.set_val_eq,List.getElem_set_ne (show j.val ≠ x by omega)] using h x hx hx'
  dsimp only
  by_cases h : i = k
  · subst i
    simp only [Slice.set_val_eq,hj,List.getElem_set_self]
    refine ⟨hspan,htag,fun l hl => ?_⟩
    have hcheck := @check_edges_sound w l (u32 k) n hedge
    rw [val32 hb] at hcheck
    exact hcheck (ext l hl)
  · have hi' : i < w.length := by omega
    simp only [Slice.set_val_eq,List.getElem_set_ne (show j.val ≠ i by omega)]
    obtain ⟨h1,h2,h3⟩ := old i hi' (by omega)
    exact ⟨h1,h2,fun l hl => h3 l (ext l hl)⟩

theorem Checked.edges {d : Bytes} (h : Checked profile d w k) (hw : k ≤ w.length) :
    ∀ i n, (records w k)[i]? = some n → ValidEdges (records w k) i n := by
  intro i n he
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  rw [records_length hw] at hi
  have hi' := hi.trans_le hw
  rw [records_extends w k i hi hi',Option.some.injEq] at he
  subst n
  exact (h i hi' hi).2.2 _ (fun j hj => records_extends w k j (hj.trans hi))

theorem Checked.spans {d : Bytes} (h : Checked profile d w k) : WordSpans d w k :=
  fun i hi he => (h i hi he).1

theorem Checked.tags {d : Bytes} (h : Checked profile d w k) (hw : k ≤ w.length) :
    ∀ n ∈ records w k, ValidTag profile n := by
  intro n hn
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hn
  have hg := (List.getElem?_eq_getElem hi).trans (congrArg some he)
  rw [records_length hw] at hi
  rw [records_extends w k i hi (hi.trans_le hw),Option.some.injEq] at hg
  rw [← hg]
  exact (h i (hi.trans_le hw) hi).2.1

end

end SimplicityCore.Verification.Codec
