/- Tag bounds, local record replay, and profile decoder soundness. -/
import SimplicityCore.Verification.CodecSpan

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

section -- CodecTags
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
end

section -- CodecRecord
def Agrees {α} (a b : Slice α) (n : Nat) :=
  ∀ j, j < n → b.val[j]? = a.val[j]?

def Replays (d : Bytes) (r s : codec.BitReader) (mode : codec.Mode) (net : codec.Profile)
    (i : Std.U32) (n : codec.WireNode) (h h' : Slice Digest) (u u' : Std.U32) : Prop :=
  u'.val ≤ u.val + 1 ∧ ∃ xs, Consumes d r xs s ∧ xs.length ≤ 2^33 ∧
    ∀ z, Agrees h' z u'.val → Agrees h z u.val ∧
      EmitsOk xs (fun w o => codec.encode_record w o d z mode net i n)

variable {d : Bytes} {r s t : codec.BitReader} {i l a u u' width : Std.U32}
  {h h' : Slice Digest} {mode : codec.Mode} {net : codec.Profile} {n : codec.WireNode}

/-- A deliberately loose bound suffices to exclude cursor overflow even
for the maximum record count. Each suffix uses fewer than 32 bits. -/
theorem nat_size (x : Std.U32) : (encodeNatural x.val).length ≤ 129 := by
  suffices ∀ k v, v < 2^32 → (encodeLevels k v).length ≤ k*32 + 1 from this 4 x.val x.hBounds
  intro k
  induction k with
  | zero => intros; simp [encodeLevels]
  | succ k ih =>
    intro v hv
    rw [encodeLevels]
    split
    · simp
    have hl := (Nat.log2_lt (n := v) (by omega)).2 hv
    have := ih v.log2 (by omega)
    rw [List.length_cons,List.length_append,field_length]; omega

set_option maxRecDepth 4096 in
private theorem jet_size (net : codec.Profile) (j : Fin (jetCount net)) :
    (jetCode net j).length ≤ 512 := by
  cases net with
  | Bitcoin | Elements => decide +revert +kernel
  | Core net =>
    have h : ∀ i : JetId, ((path i).flatMap encodeNatural).length ≤ 511 := by decide +kernel
    have hs : (selector net).length ≤ 1 := by cases net <;> decide
    change (coreJetWireCode net j).length ≤ 512
    rw [coreJetWireCode,List.length_append]; exact Nat.add_le_add hs (h j)

private theorem tag_size (a : Nat) : (tagBits a).length ≤ 5 := by
  unfold tagBits; split_ifs <;> rw [field_length] <;> decide

private theorem tagged_size {a : Nat} {xs : List Bool} (h : xs.length ≤ 2^32 + 129) :
    (tagBits a ++ xs).length ≤ 2^33 := by
  rw [List.length_append]; have := tag_size a; omega

private theorem child_consumed (he : codec.child r d i = ok (l,s)) (hs : s.error = .None) :
    ∃ x, core.num.U32.wrapping_sub i l = ok x ∧ Consumes d r (encodeNatural x.val) s := by
  obtain ⟨⟨x,z⟩,hx,he⟩ := bind_success he
  obtain ⟨y,hy,he⟩ := bind_success he
  obtain ⟨b,hb,he⟩ := bind_success he
  cases he
  split at hy
  · exact (fail_error hy hs).elim
  rename_i h
  cases hy
  have hle : x.val ≤ i.val := Nat.le_of_not_lt h
  rw [sub32 hle,ok.injEq] at hb
  have hi : i.val < 2^32 := i.hBounds
  refine ⟨x,?_,(natural_consumed hx hs).2.2⟩
  rw [← hb,sub32 (by rw [val32 (by omega)]; omega),val32 (by omega),Nat.sub_sub_self hle,
    ← eq32 (x := x) rfl]

private theorem tag5 (ha : a.val ≤ 11) : tagBits a.val = field a.val 5 := by
  rw [tagBits,if_pos (by omega)]

private theorem short_record (ha : a ≤ 7#u32)
    (ht : t.error = .None → Consumes d r (tagBits a.val) t)
    {v : codec.BitReader} (hl : codec.child t d i = ok (l,v)) {b : Std.U32}
    (hr : (if a ≤ codec.DISCONNECT then do
        let (q,z) ← codec.child v d i
        ok (z,q)
      else ok (v,0#u32)) = ok (s,b))
    (hs : s.error = .None) :
    Replays d r s mode net i ⟨a,l,b⟩ h h u u := by
  have h9 : a ≤ 9#u32 := le_trans ha (by decide)
  have h8 : a < codec.IDEN := lt_of_le_of_lt ha (by unfold codec.IDEN; decide)
  rw [tag5 (a := a) (show a.val ≤ 11 from le_trans (show a.val ≤ 7 from ha) (by decide))] at ht
  refine ⟨by omega,?_⟩
  split at hr
  · rename_i hy
    obtain ⟨⟨q,z⟩,hq,hr⟩ := bind_success hr
    cases hr
    obtain ⟨y,he,hb⟩ := child_consumed hq hs
    obtain ⟨x,hx,hc⟩ := child_consumed hl hb.clean
    refine ⟨_,(ht hc.clean).append (hc.append hb),?_,fun w hw => ⟨hw,?_⟩⟩
    · simp only [List.length_append,field_length]
      have := nat_size x
      have := nat_size y
      omega
    simp only [codec.encode_record,show 0#u32 ≤ a from Nat.zero_le _,h9,h8,hy,↓reduceIte,
      hx,he,bind_tc_ok]
    exact (emit_field a (n := 5) (by decide)).thenOk
      ((emit_nat_refines x).thenOk (emit_nat_refines y).checked)
  · rename_i hy
    cases hr
    obtain ⟨x,hx,hc⟩ := child_consumed hl hs
    refine ⟨_,(ht hc.clean).append hc,?_,fun w hw => ⟨hw,?_⟩⟩
    · rw [List.length_append,field_length]; have := nat_size x; omega
    simp only [codec.encode_record,show 0#u32 ≤ a from Nat.zero_le _,h9,h8,hy,↓reduceIte,hx,
      bind_tc_ok,Std.uncurry]
    exact (emit_field a (n := 5) (by decide)).thenOk (emit_nat_refines x).checked

private theorem span_consumed {b : Bool}
    (hres : codec.BitReader.reserve r width d = ok (b,t))
    (hpos : (if b then do
        let left ← lift (UScalar.cast .U32 t.pos)
        let step ← lift (UScalar.cast .U64 width)
        let p ← core.num.U64.wrapping_add t.pos step
        let max ← lift (UScalar.cast .U64 core.num.U32.MAX)
        let z ← if p > max then codec.BitReader.fail {t with pos := p} .Offset
          else ok {t with pos := p}
        ok (z,left)
      else ok (t,0#u32)) = ok (s,l)) (hs : s.error = .None) :
    ∃ xs, Consumes d r xs s ∧ xs.length < 2^32 ∧ EmitsOk xs (fun w o => codec.copy_span w o d l width) := by
  cases b
  · cases hpos; exact (Bool.false_ne_true (reserve_sound hres hs).1).elim
  simp only [↓reduceIte,bind_tc_ok,u64_wrap_add,lift] at hpos
  obtain ⟨rr,hend,hpos⟩ := bind_success hpos
  cases hpos
  split at hend
  · exact (fail_error hend hs).elim
  rename_i hoff
  cases hend
  obtain ⟨_,rfl,hfit,hv⟩ := reserve_sound hres hs
  rw [gt_iff_lt,UScalar.lt_equiv,U32.cast_U64_val_eq,u32_max_val,hv] at hoff
  have hlt : t.pos.val + width.val < 2^32 := by omega
  have hl : (UScalar.cast .U32 t.pos).val = t.pos.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change t.pos.val < 2^32; omega)
  let xs := List.ofFn fun j : Fin width.val => bitAt d (t.pos.val+j.val)
  have hlen : xs.length = width.val := List.length_ofFn
  have hread : Reads d t.pos.val xs := by
    refine ⟨by rw [hlen]; exact ⟨hfit,by omega⟩,fun j hj => ?_⟩
    simp [xs]
  refine ⟨xs,⟨hs,hread,?_⟩,by rw [hlen]; exact width.hBounds,copy_span_refines (by rwa [hl]) hlen⟩
  rw [hlen]
  have ep : (⟨t.pos.bv + (UScalar.cast .U64 width).bv⟩ : Std.U64) = u64 (t.pos.val+width.val) :=
    UScalar.eq_of_val_eq (hv.trans (val64 (by omega)).symm)
  change t.error = .None at hs
  unfold reader; rw [ep,hs]

private theorem hidden_record {a : Digest} (hc : Consumes d r (tagBits 12) t)
    (hd : Consumes d t (digestBits a) s) (hi : u.val < h.length) (hv : u'.val = u.val+1) :
    Replays d r s mode net i ⟨12#u32,u,0#u32⟩ h (h.set (UScalar.cast .Usize u) a) u u' := by
  refine ⟨hv.le,_,hc.append hd,tagged_size ?_,fun z hz => ⟨fun j hj => ?_,?_⟩⟩
  · rw [digest_length]; decide
  · rw [hz j (by omega),Slice.set_val_eq,List.getElem?_set,U32.cast_Usize_val_eq,if_neg (by omega)]
  · have hget := hz u.val (by omega)
    rw [Slice.set_val_eq,List.getElem?_set,U32.cast_Usize_val_eq,if_pos rfl,if_pos hi] at hget
    obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp hget
    have hge : ¬ UScalar.cast .Usize u ≥ Slice.len z := by
      rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val]; exact Nat.not_le_of_lt hj
    simp only [codec.encode_record,if_pos (show 0#u32 ≤ 12#u32 by decide),
      if_neg (show ¬12#u32 ≤ 9#u32 by decide),lift,slice_len_ok,hge,↓reduceIte,bind_tc_ok,
      slice_index_eq z (U32.cast_Usize_val_eq u) hj,he]
    exact (emit_field 6#u32 (n := 4) (by decide)).thenOk (emit_digest a)

theorem record_replay (hu : u.val < U32.max)
    (run : codec.decode_record r d mode net i h u = ok (.Ok n,s,h',u')) :
    Replays d r s mode net i n h h' u u' := by
  obtain ⟨tag,t,he,ha,ht⟩ := tag_bound r d
  simp only [codec.decode_record,he,bind_tc_ok,Std.uncurry,
    show 0#u32 ≤ tag from Nat.zero_le _,↓reduceIte] at run
  split at run
  · rename_i h7
    obtain ⟨⟨l,v⟩,hl,run⟩ := bind_success run
    obtain ⟨⟨y,b⟩,hr,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    exact short_record h7 ht hl hr (by assumption)
  rename_i h7
  split at run
  · rename_i htag
    obtain ⟨⟨res,v⟩,hj,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok id =>
      dsimp only [Std.uncurry] at run
      split at run <;> cases run
      obtain ⟨j,rfl,hc⟩ := decode_jet_sound hj
      refine ⟨by omega,_,(ht hc.clean).append hc,tagged_size ?_,fun z hz => ⟨hz,?_⟩⟩
      · exact (jet_size net j).trans (by decide)
      simp only [codec.encode_record,if_pos (show 0#u32 ≤ 24#u32 by decide),
        if_neg (show ¬24#u32 ≤ 9#u32 by decide)]
      have ej : EmitsOk (jetCode net j) (fun w o => codec.encode_jet w o net (u32 j.val)) :=
        fun _ _ => encode_jet_refines net j
      exact (emit_field 3#u32 (n := 2) (by decide)).thenOk ej
  · rename_i htag
    obtain ⟨⟨res,v⟩,hd,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok a =>
      simp only [Std.uncurry,lift,bind_tc_ok,slice_len_ok] at run
      split at run
      · rename_i hi
        rw [UScalar.lt_equiv,U32.cast_Usize_val_eq,Slice.len_val] at hi
        obtain ⟨z,hz,hv⟩ := wrapping_add_no_wrap (x := u) (y := 1#u32) hu
        simp only [Slice.index_mut_usize,slice_index_eq h (U32.cast_Usize_val_eq u) hi,
          hz,bind_tc_ok,Std.uncurry] at run
        split at run <;> cases run
        have hc := digest_consumed hd
        exact hidden_record (ht hc.clean) hc hi hv
      · cases run
  · rename_i htag
    simp only [if_neg (show 16#u32 ≠ codec.FAIL by unfold codec.FAIL; decide)] at run
    obtain ⟨⟨rr,right,width⟩,hw,run⟩ := bind_success run
    obtain ⟨⟨b,t'⟩,hres,run⟩ := bind_success run
    obtain ⟨⟨v,left⟩,hpos,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    obtain ⟨xs,hc,hxs,hcopy⟩ := span_consumed hres hpos (by assumption)
    obtain ⟨⟨x,p⟩,hx,hw⟩ := bind_success hw
    obtain ⟨y,hy,hw⟩ := bind_success hw
    obtain ⟨z,hz,hw⟩ := bind_success hw
    simp only [lift,bind_tc_ok] at hw
    obtain ⟨_,hwidth,hw⟩ := bind_success hw
    cases hw
    split at hz
    · exact (fail_error hz hc.clean).elim
    rename_i h32
    cases hz
    obtain ⟨hp,_,hn⟩ := natural_consumed hx hc.clean
    have hinc : core.num.U32.wrapping_add right 1#u32 = ok x := by
      rw [sub32 (show (1#u32).val ≤ x.val from hp),ok.injEq] at hy
      rw [← hy,u32_wrap_add]
      congr 2
      change BitVec.ofNat 32 (x.val-1) + BitVec.ofNat 32 1 = _
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel hp]
      exact congrArg UScalar.bv (eq32 (x := x) rfl).symm
    refine ⟨by omega,_,(ht hn.clean).append (hn.append hc),tagged_size ?_,fun z hz => ⟨hz,?_⟩⟩
    · rw [List.length_append]; have := nat_size x; omega
    simp only [codec.encode_record,if_pos (show 0#u32 ≤ 16#u32 by decide),
      if_neg (show ¬16#u32 ≤ 9#u32 by decide),h32,↓reduceIte,hinc,bind_tc_ok,lift,hwidth]
    exact (emit_field 2#u32 (n := 2) (by decide)).thenOk ((emit_nat_refines x).thenOk hcopy)
  · rename_i htag
    simp only [if_pos (show 10#u32 = codec.FAIL by unfold codec.FAIL; rfl)] at run
    obtain ⟨⟨rr,right,width⟩,hw,run⟩ := bind_success run
    obtain ⟨⟨b,t'⟩,hres,run⟩ := bind_success run
    obtain ⟨⟨v,left⟩,hpos,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    obtain ⟨xs,hc,hxs,hcopy⟩ := span_consumed hres hpos (by assumption)
    obtain ⟨z,hz,hw⟩ := bind_success hw
    cases hw
    cases mode
    · exact (fail_error hz hc.clean).elim
    · cases hz
      refine ⟨by omega,_,(ht hc.clean).append hc,tagged_size (by omega),fun z hz => ⟨hz,?_⟩⟩
      simp only [codec.encode_record,if_pos (show 0#u32 ≤ 10#u32 by decide),
        if_neg (show ¬10#u32 ≤ 9#u32 by decide),codec.FAIL]
      exact (emit_field 10#u32 (n := 5) (by decide)).thenOk hcopy
  · obtain ⟨_,hf,run⟩ := bind_success run
    split at run <;> cases run
    exact (fail_error hf (by assumption)).elim
  · rename_i h24 h12 h16 h10 h11
    split at run <;> cases run
    have hh : tag = 8#u32 ∨ tag = 9#u32 ∨ tag = 14#u32 := by
      have h8 : ¬ tag.val ≤ 7 := h7
      have a : tag.val ≠ 24 := fun e => h24 (UScalar.eq_of_val_eq e)
      have b : tag.val ≠ 12 := fun e => h12 (UScalar.eq_of_val_eq e)
      have c : tag.val ≠ 16 := fun e => h16 (UScalar.eq_of_val_eq e)
      have f : tag.val ≠ 10 := fun e => h10 (UScalar.eq_of_val_eq e)
      have g : tag.val ≠ 11 := fun e => h11 (UScalar.eq_of_val_eq e)
      rcases show tag.val = 8 ∨ tag.val = 9 ∨ tag.val = 14 by omega with v|v|v
      · exact .inl (UScalar.eq_of_val_eq v)
      · exact .inr (.inl (UScalar.eq_of_val_eq v))
      · exact .inr (.inr (UScalar.eq_of_val_eq v))
    refine ⟨by omega,_,ht (by assumption),le_trans (tag_size _) (by decide),fun z hz => ⟨hz,?_⟩⟩
    rcases hh with rfl|rfl|rfl
    · simp (config := {decide := true}) only [codec.encode_record,codec.IDEN,codec.DISCONNECT,
        ↓reduceIte,bind_tc_ok,Std.uncurry]
      exact (emit_field 8#u32 (n := 5) (by decide)).checked
    · simp (config := {decide := true}) only [codec.encode_record,codec.IDEN,codec.DISCONNECT,
        ↓reduceIte,bind_tc_ok,Std.uncurry]
      exact (emit_field 9#u32 (n := 5) (by decide)).checked
    · exact (emit_field 7#u32 (n := 4) (by decide)).checked
end

section -- CodecDecode
section
structure Matched (d out : Bytes) (p : Nat) : Prop where
  len : out.length = d.length
  bits : ∀ j, j < p → bitAt out j = bitAt d j

variable {d out e : Bytes} {r s : codec.BitReader} {xs : List Bool}
  {w z : Wire} {i : Std.U32} {n : codec.WireNode}

theorem Matched.room (h : Matched d out r.pos.val) (hc : Consumes d r xs s) :
    Room out r.pos.val xs.length := by
  unfold Room; rw [h.len]; exact hc.reads.room

theorem Matched.advance (h : Matched d out r.pos.val) (hc : Consumes d r xs s)
    (hw : Writes out r.pos.val xs e) : Matched d e s.pos.val := by
  refine ⟨hw.len.trans h.len,fun j hj => ?_⟩
  by_cases hlt : j < r.pos.val
  · rw [hw.frame _ (.inl hlt),h.bits j hlt]
  rw [hc.pos] at hj
  have hidx : j - r.pos.val < xs.length := by omega
  have hh := (hw.reads.bits _ hidx).trans (hc.reads.bits _ hidx).symm
  rwa [Nat.add_sub_of_le (by omega)] at hh

private theorem recheck (h : Agrees w z i.val)
    (he : codec.check_edges w i n = ok (.Ok ())) :
    codec.check_edges z i n = ok (.Ok ()) := by
  have child (c : Std.U32) (hc : ¬ c ≥ i) (hw : ¬ UScalar.cast .Usize c ≥ Slice.len w) :
      ¬ UScalar.cast .Usize c ≥ Slice.len z ∧
      Slice.index_usize w (UScalar.cast .Usize c) = Slice.index_usize z (UScalar.cast .Usize c) := by
    rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val] at hw ⊢
    have hi : c.val < w.length := Nat.lt_of_not_ge hw
    have hh := h c.val (Nat.lt_of_not_ge hc)
    rw [List.getElem?_eq_getElem hi] at hh
    obtain ⟨hz,hv⟩ := List.getElem?_eq_some_iff.mp hh
    exact ⟨Nat.not_le_of_lt hz,by
      rw [slice_index_eq w (U32.cast_Usize_val_eq c) hi,
        slice_index_eq z (U32.cast_Usize_val_eq c) hz,hv]⟩
  simp only [codec.check_edges,lift,bind_tc_ok,slice_len_ok] at he ⊢
  split at he
  · rename_i ht; rw [if_pos ht]
  rename_i ht
  split at he
  · cases he
  rename_i hl
  split at he
  · cases he
  rename_i hwl
  obtain ⟨hzl,el⟩ := child n.left hl hwl
  rw [if_neg ht,if_neg hl,if_neg hzl,← el]
  obtain ⟨a,ha,he⟩ := bind_success he
  rw [ha,bind_tc_ok]
  split at he
  · rename_i hbin
    split at he
    · cases he
    rename_i hr
    split at he
    · cases he
    rename_i hwr
    obtain ⟨hzr,er⟩ := child n.right hr hwr
    rw [if_pos hbin,if_neg hr,if_neg hzr,← er]
    exact he
  · rename_i hbin; rw [if_neg hbin]; exact he

def ReplayRows (d : Bytes) (mode : codec.Mode) (net : codec.Profile) (count left u : Std.U32)
    (w w' : Wire) (h h' : Slice Digest) (r s : codec.BitReader) : Prop :=
  s.pos.val ≤ r.pos.val + 2^33 * left.val ∧ Agrees h h' u.val ∧ ∀ z, Agrees w' z count.val →
    Agrees w z (count.val-left.val) ∧
    ∀ out, Matched d out r.pos.val → ∃ e,
      codec.encode_profile_loop z h' d mode net out count (writer r.pos.val) left =
        ok (e,writer s.pos.val,.Ok ()) ∧ Matched d e s.pos.val

theorem ReplayRows.step {mode net count left u u' w' h h' h1 t idx next}
    (hle : left.val ≤ count.val) (hn : 0 < left.val)
    (he : left - 1#u32 = ok next) (hv : next.val = left.val-1)
    (hidx : idx.val = count.val-left.val)
    (hw : idx.val < w.length)
    (hr : Replays d r t mode net (u32 (count.val-left.val)) n h h1 u u')
    (hc : codec.check_edges w (u32 (count.val-left.val)) n = ok (.Ok ()))
    (tail : ReplayRows d mode net count next u' (w.set idx n) w' h1 h' t s) :
    ReplayRows d mode net count left u w w' h h' r s := by
  obtain ⟨_,bs,hs,hbs,hh⟩ := hr
  obtain ⟨size,pref,tail⟩ := tail
  obtain ⟨hpre,emit⟩ := hh h' pref
  refine ⟨by rw [hs.pos] at size; omega,hpre,fun z hz => ?_⟩
  obtain ⟨hz',rest⟩ := tail z hz
  let k := count.val-left.val
  have hk : k < 2^32 := by have : count.val < 2^32 := count.hBounds; unfold k; omega
  have hag : Agrees w z k := by
    intro j hj
    rw [hz' _ (by unfold k at hj; omega),Slice.set_val_eq,List.getElem?_set,
      if_neg (show idx.val ≠ j by unfold k at hj; omega)]
  refine ⟨hag,fun out ho => ?_⟩
  have hget := hz' k (by unfold k; omega)
  rw [Slice.set_val_eq,List.getElem?_set,if_pos hidx,if_pos hw] at hget
  obtain ⟨hi,hni⟩ := List.getElem?_eq_some_iff.mp hget
  have hge : ¬ UScalar.cast .Usize (u32 k) ≥ Slice.len z := by
    rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,val32 hk]
    exact Nat.not_le_of_lt hi
  have hed := recheck (z := z) (by rw [val32 hk]; exact hag) hc
  have hget' : Slice.index_usize z (UScalar.cast .Usize (u32 k)) = ok n := by
    rw [slice_index_eq z ((U32.cast_Usize_val_eq _).trans (val32 hk)) hi,hni]
  obtain ⟨e,hem,hw'⟩ := emit out _ (ho.room hs)
  obtain ⟨b,hb,hm⟩ := rest e (ho.advance hs hw')
  dsimp only at hem
  rw [← hs.pos] at hem
  refine ⟨b,?_,hm⟩
  rw [codec.encode_profile_loop,loop.eq_1]
  unfold k at hget' hge
  simp only [codec.encode_profile_loop.body.eq_def z h' d mode net count out (writer r.pos.val) left,
    show left > 0#u32 from hn,↓reduceIte,sub32 hle,he,lift,slice_len_ok,bind_tc_ok,hge,
    hget',hed,hem,Std.uncurry]
  exact hb

end

section
/- Successful decoding checks every live row before advancing. -/
variable {d : Bytes} {wire wire' : Wire} {mode : codec.Mode} {network : codec.Profile}
  {hidden hidden' : Slice Digest} {r r' : codec.BitReader} {count left used used' : Std.U32}
  {stack stack' : Slice Std.U32}

private theorem decode_rows (hle : left.val ≤ count.val) (hmax : count.val ≤ U32.max)
    (hu : used.val ≤ count.val-left.val)
    (h : Checked network d wire (count.val - left.val))
    (run : codec.decode_profile_loop d mode network wire hidden r count left used =
      ok (wire',hidden',r',used')) (hr : r'.error = .None) :
    Checked network d wire' count.val ∧ ReplayRows d mode network count left used wire wire' hidden hidden' r r' := by
  induction left using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf
      generalizing wire hidden r used with
  | h left ih =>
    rw [codec.decode_profile_loop,loop.eq_1] at run
    by_cases hn : left > 0#u32
    · obtain ⟨next,he,hv⟩ := u32_sub_ok (x := left) (y := 1#u32) hn
      change next.val = left.val-1 at hv
      change 0 < left.val at hn
      let i := count.val-left.val
      have hi : i < 2^32 := by have : count.val < 2^32 := count.hBounds; unfold i; omega
      obtain ⟨⟨res,r1,hs,u⟩,hd,_⟩ := WP.spec_imp_exists (decode_record_total r d mode network (u32 i) hidden used)
      unfold i at hd
      simp only [codec.decode_profile_loop.body.eq_def d mode network count wire hidden r left used,
        show left > 0#u32 from hn,↓reduceIte,sub32 hle,he,bind_tc_ok,hd,Std.uncurry] at run
      cases res with
      | Err err =>
        obtain ⟨_,hf,_⟩ := WP.spec_imp_exists (BitReader.fail_total r1 err)
        simp only [hf,bind_tc_ok] at run; cases run; exact (fail_error hf hr).elim
      | Ok n =>
        obtain ⟨res,hc,_⟩ := WP.spec_imp_exists (check_edges_total wire (u32 i) n)
        unfold i at hc
        simp only [hc,bind_tc_ok] at run
        cases res with
        | Err err =>
          obtain ⟨_,hf,_⟩ := WP.spec_imp_exists (BitReader.fail_total r1 err)
          simp only [hf,bind_tc_ok] at run; cases run; exact (fail_error hf hr).elim
        | Ok _ =>
          simp only [lift,bind_tc_ok,slice_len_ok] at run
          let idx := UScalar.cast .Usize (u32 i)
          have hidx : idx.val = i := (U32.cast_Usize_val_eq _).trans (val32 hi)
          by_cases hbad : idx ≥ Slice.len wire
          · obtain ⟨_,hf,_⟩ := WP.spec_imp_exists (BitReader.fail_total r1 .Workspace)
            rw [if_pos hbad] at run
            simp only [hf,bind_tc_ok] at run; cases run; exact (fail_error hf hr).elim
          have hw : idx.val < wire.length := by
            rw [ge_iff_le,UScalar.le_equiv,Slice.len_val] at hbad; omega
          rw [if_neg hbad,slice_update_ok wire idx n hw,bind_tc_ok] at run
          have hh := h.set hidx (hidx.symm.trans_lt hw) (decode_record_span hd) (decode_record_tag hd) hc hi
          have hstep : count.val - left.val + 1 = count.val - next.val := by omega
          rw [hstep] at hh
          have hp := record_replay (by omega) hd
          have bound := hp.1
          obtain ⟨h1,h2⟩ := ih next (show next.val < left.val by omega) (by omega) (by omega) hh run
          exact ⟨h1,ReplayRows.step hle hn he hv hidx hw hp hc h2⟩
    · simp only [codec.decode_profile_loop.body.eq_def d mode network count wire hidden r left used,
        hn,↓reduceIte] at run
      cases run
      change ¬ 0 < left.val at hn
      rw [show count.val-left.val = count.val by omega] at h
      refine ⟨h,Nat.le_add_right ..,fun _ _ => rfl,fun z hz => ⟨?_,fun out ho => ⟨out,?_,ho⟩⟩⟩
      · rwa [show count.val-left.val = count.val by omega]
      · rw [codec.encode_profile_loop,loop.eq_1]
        simp only [codec.encode_profile_loop.body.eq_def _ _ _ _ _ _ _ _ left,
          if_neg (show ¬left > 0#u32 from hn)]

theorem decoded_rows
    (run : codec.decode_profile d mode network wire hidden stack =
      ok (.Ok (count,used),wire',hidden',stack')) :
    Checked network d wire' count.val ∧ codec.canonical wire' count stack = ok (.Ok (),stack') ∧
    ∃ r s, codec.decode_natural (reader 0) d = ok (.Ok count,r) ∧
      ReplayRows d mode network count count 0#u32 wire wire' hidden hidden' r s ∧
      codec.BitReader.close s d = ok (.Ok ()) := by
  unfold codec.decode_profile at run
  rw [show codec.BitReader.new 0#u64 = ok (reader 0) from rfl,bind_tc_ok] at run
  obtain ⟨⟨res,rr⟩,hn,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok n =>
    dsimp only [Std.uncurry] at run
    split at run
    · cases run
    split at run
    · cases run
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨⟨b,r⟩,hres,run⟩ := bind_success run
    cases b
    · cases run
    simp only [Std.uncurry,↓reduceIte,lift,slice_len_ok,bind_tc_ok] at run
    split at run
    · cases run
    split at run
    · cases run
    obtain ⟨⟨w,h,r1,u⟩,hl,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run
    · rename_i hr
      obtain ⟨⟨status,s⟩,hc,run⟩ := bind_success run
      cases status with
      | Err _ => cases run
      | Ok _ =>
        obtain ⟨status,hclose,run⟩ := bind_success run
        cases status <;> cases run
        have hp : r.error = .None := by
          simp only [codec.BitReader.reserve,lift,u64_wrap_add,bind_tc_ok] at hres
          obtain ⟨_,_,hres⟩ := bind_success hres
          split at hres <;> cases hres
          assumption
        have hs := (reserve_sound hres hp).2.1
        subst rr
        have hz : Checked network d wire (count.val-count.val) := by intro j _ hj; omega
        have h := decode_rows le_rfl (show count.val ≤ U32.max by rw [u32_max_eq]; exact Nat.le_of_lt_succ count.hBounds)
          (Nat.zero_le _) hz hl hr
        exact ⟨h.1,hc,_,_,hn,h.2,hclose⟩
    · cases run

theorem decode_profile_checked
    (run : codec.decode_profile d mode network wire hidden stack =
      ok (.Ok (count,used),wire',hidden',stack')) :
    Checked network d wire' count.val ∧ codec.canonical wire' count stack = ok (.Ok (),stack') :=
  ⟨(decoded_rows run).1,(decoded_rows run).2.1⟩

theorem decode_wire_dag_checked {net : Bool}
    (run : codec.decode_wire_dag d mode net wire hidden stack =
      ok (.Ok (count,used),wire',hidden',stack')) :
    Checked (.Core net) d wire' count.val ∧ codec.canonical wire' count stack = ok (.Ok (),stack') :=
  decode_profile_checked (network := .Core net) run

end
end

end SimplicityCore.Verification.Codec
