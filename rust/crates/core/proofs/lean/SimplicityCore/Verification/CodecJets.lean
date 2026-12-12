/- Compare the packed path permutation and every binary search decision
on a complete Core code against the independent switch labels. -/
import SimplicityCore.Verification.CodecNatural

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

private def atRow (i : Std.U32) : Std.U32 :=
  codec.PATHS.val[i.val]?.getD core.num.U32.MAX

private def row (i : JetId) :=
  atRow (UScalar.cast .U32 (codec.BY_ID.val[i.val]'(by rw [codec.BY_ID.property]; exact i.isLt)))

private def mid (lo hi : Std.U32) : Std.U32 := ⟨(lo.bv + hi.bv).ushiftRight 1⟩
private def inc (i : Std.U32) : Std.U32 := ⟨i.bv + 1⟩

private def search (key : Std.U32) : Nat → Std.U32 → Std.U32 → Std.U32
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    if lo ≥ hi then lo else
    let m := mid lo hi
    if atRow m < key then search key k (inc m) hi else search key k lo m

private def lower (key : Std.U32) := atRow (search key 9 0#u32 368#u32)
private def shift (k : Nat) : Std.U32 :=
  (⟨(u32 k).bv * (6#u32).bv + (9#u32).bv⟩ : Std.U32) &&& 31#u32
private def label (a : Std.U32) (k : Nat) : Std.U32 :=
  (⟨a.bv.ushiftRight (shift k).val⟩ : Std.U32) &&& 63#u32
private def extend (key : Std.U32) (k n : Nat) : Std.U32 :=
  key ||| (⟨(u32 n).bv.shiftLeft (shift k).val⟩ : Std.U32)

private def follows (i : JetId) : Nat → Std.U32 → List Nat → Bool
  | k+1, key, n :: ns =>
    let x := extend key k n
    let y := lower x
    0 < n && n ≤ 63 && (k != 3 || n ≤ 7) && label (row i) k == u32 n &&
      y.bv.ushiftRight (shift k).val == x.bv.ushiftRight (shift k).val &&
      if y &&& ~~~511#u32 = x then
        y &&& 511#u32 == u32 i.val && ns.isEmpty && (k == 0 || label (row i) (k-1) == 0#u32)
      else follows i k x ns
  | _, _, _ => false

private theorem path_at (i : Std.U32) : codec.path_at i = ok (atRow i) := by
  unfold codec.path_at atRow
  simp only [lift, bind_tc_ok, slice_len_ok, UScalar.lt_equiv, Slice.len_val,
    Array.to_slice, Slice.length, U32.cast_Usize_val_eq]
  split
  · rename_i hi
    have h : (UScalar.cast .Usize i).val < (368#usize).val := by
      rw [U32.cast_Usize_val_eq]; rwa [codec.PATHS.property] at hi
    rw [array_index_eq _ _ h, List.getElem?_eq_getElem hi]
    simp only [U32.cast_Usize_val_eq, Option.getD_some]
  · rename_i hi
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]; rfl

private theorem search_eq (key lo hi : Std.U32) {n : Nat} (hn : n ≤ 9) :
    codec.lower_bound_loop key lo hi (u32 n) = ok (search key n lo hi) := by
  induction n generalizing lo hi with
  | zero => rw [codec.lower_bound_loop,loop.eq_1]; rfl
  | succ n ih =>
    have hb : n+1 < 2^32 := by omega
    rw [codec.lower_bound_loop,loop.eq_1,search]
    by_cases h : lo ≥ hi
    · simp only [codec.lower_bound_loop.body, positive32 hb, ↓reduceIte, dec32 hb,
        bind_tc_ok, h]
    · have hm : (⟨(lo.bv + hi.bv).ushiftRight (1#u32).val⟩ : Std.U32) = mid lo hi := rfl
      simp only [positive32 hb, h, ↓reduceIte, dec32 hb, bind_tc_ok, u32_wrap_add,
        u32_shr_ok _ 1#u32 (by decide), hm, path_at, codec.lower_bound_loop.body.eq_def key lo hi (u32 (n+1))]
      by_cases he : atRow (mid lo hi) < key
      · simp only [he, ↓reduceIte]
        exact ih (inc (mid lo hi)) hi (by omega)
      · simp only [he, ↓reduceIte]
        exact ih lo (mid lo hi) (by omega)

private theorem lower_eq (key : Std.U32) : codec.lower_bound key = ok (lower key) := by
  rw [codec.lower_bound,show 9#u32 = u32 9 from rfl, search_eq _ _ _ (by decide),
    bind_tc_ok, path_at]
  rfl

private theorem shift_lt (k : Nat) : (shift k).val < 32 :=
  lt_of_le_of_lt (masked_lt _ _) (by decide)

private theorem encode_step (a : Std.U32) (w : codec.BitWriter) (d : Bytes)
    {k : Nat} (hk : k < 4) :
    codec.encode_core_jet_code_loop w d a (u32 (k+1)) =
      (if label a k = 0#u32 then ok (w,d) else do
        let (w,d) ← codec.emit_nat w d (label a k)
        codec.encode_core_jet_code_loop w d a (u32 k)) := by
  have hb : k+1 < 2^32 := by omega
  rw [codec.encode_core_jet_code_loop,loop.eq_1]
  have hs := u32_shr_ok a (shift k) (shift_lt k)
  unfold shift at hs
  simp only [codec.encode_core_jet_code_loop.body.eq_def a w d (u32 (k+1)),positive32 hb,↓reduceIte,dec32 hb,
    bind_tc_ok,u32_wrap_mul,u32_wrap_add,lift,hs]
  unfold label shift
  split_ifs
  · rfl
  · obtain ⟨⟨_,_⟩,e,_⟩ := WP.spec_imp_exists (emit_nat_total w d (label a k))
    unfold label shift at e
    rw [e]
    rfl

variable {p k n : Nat} {d : Bytes} {key : Std.U32} {i : JetId} {ns : List Nat}

private theorem decode_step (hk : k < 4) (h1 : 0 < n) (h2 : n ≤ 63)
    (h3 : k ≠ 3 ∨ n ≤ 7) (h : Reads d p (encodeNatural n))
    (he : (lower (extend key k n)).bv.ushiftRight (shift k).val =
      (extend key k n).bv.ushiftRight (shift k).val) :
    codec.decode_core_jet_code_loop (reader p) d key (u32 (k+1)) =
      let x := extend key k n
      let r := reader (p+(encodeNatural n).length)
      if lower x &&& ~~~511#u32 = x then ok (r, lower x &&& 511#u32)
      else codec.decode_core_jet_code_loop r d x (u32 k) := by
  have hb : k+1 < 2^32 := by omega
  have hn : (u32 n).val = n := val32 (by omega)
  have hn' : ¬ u32 n > 63#u32 := by change ¬(u32 n).val > 63; omega
  have he' : (⟨(lower (extend key k n)).bv.ushiftRight (shift k).val⟩ : Std.U32) =
      ⟨(extend key k n).bv.ushiftRight (shift k).val⟩ := by rw [he]
  have hw := shl32 (u32 n) (shift k) (shift_lt k)
  have hr (x : Std.U32) := u32_shr_ok x (shift k) (shift_lt k)
  unfold extend shift at he'
  unfold shift at hw hr
  rw [codec.decode_core_jet_code_loop,loop.eq_1]
  simp only [codec.decode_core_jet_code_loop.body.eq_def d (reader p) key (u32 (k+1)),
    positive32 hb, ↓reduceIte, dec32 hb, bind_tc_ok,Std.uncurry,natural_refines h1 (by omega) h,hn',
    u32_wrap_mul,u32_wrap_add,lift,hw,hr,lower_eq,he',bne_self_eq_false,Bool.false_eq_true,
    extend,shift]
  by_cases hK : u32 k = 3#u32
  · have h7 : ¬ u32 n > 7#u32 := by
      have : k = 3 := (val32 (n := k) (by omega)).symm.trans (congrArg UScalar.val hK)
      change ¬(u32 n).val > 7; omega
    rw [if_pos hK,if_neg h7]
    split_ifs <;> rfl
  · rw [if_neg hK]
    split_ifs <;> rfl

private theorem end_encode (a : Std.U32) (hk : k < 4)
    (h : k = 0 ∨ label a (k-1) = 0#u32) :
    Emits [] (fun w d => codec.encode_core_jet_code_loop w d a (u32 k)) := by
  intro d p hroom
  refine ⟨d,?_,Writes.nil hroom⟩
  dsimp only
  cases k with
  | zero => rw [codec.encode_core_jet_code_loop,loop.eq_1]; rfl
  | succ k =>
    rw [encode_step _ _ _ (by omega),if_pos (show label a k = 0#u32 from h.resolve_left (by omega))]
    rfl

private theorem path_refines (hk : k ≤ 4) (h : follows i k key ns = true) :
    Emits (ns.flatMap encodeNatural) (fun w d => codec.encode_core_jet_code_loop w d (row i) (u32 k)) ∧
    ∀ d p, Reads d p (ns.flatMap encodeNatural) →
      codec.decode_core_jet_code_loop (reader p) d key (u32 k) =
        ok (reader (p+(ns.flatMap encodeNatural).length),u32 i.val) := by
  induction k generalizing key ns with
  | zero => cases ns <;> contradiction
  | succ k ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      simp only [follows, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
        beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,hl⟩,he⟩,h⟩ := h
      have hn : (u32 n).val = n := val32 (by omega)
      have hn' : u32 n ≠ 0#u32 := fun e => by rw [e] at hn; change 0 = n at hn; omega
      have htail : Emits (ns.flatMap encodeNatural)
          (fun w d => codec.encode_core_jet_code_loop w d (row i) (u32 k)) := by
        split at h
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨⟨_,hh⟩,hs⟩ := h
          simp only [List.isEmpty_iff] at hh
          subst ns
          exact end_encode _ (by omega) hs
        · exact (ih (by omega) h).1
      rw [List.flatMap_cons]
      constructor
      · have ha := emit_nat_refines (u32 n)
        rw [hn] at ha
        simp only [encode_step _ _ _ (show k < 4 by omega),hl,hn',↓reduceIte]
        exact ha.seq htail
      · intro d p hread
        obtain ⟨ha,hb⟩ := hread.split
        rw [decode_step (by omega) h1 h2 h3 ha he]
        split at h
        · rename_i hx
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨⟨hj,hh⟩,_⟩ := h
          simp only [List.isEmpty_iff] at hh
          subst ns
          simp only [hx,↓reduceIte,hj,List.flatMap_nil,List.append_nil]
        · rename_i hx
          simp only [hx,↓reduceIte,List.length_append,← Nat.add_assoc]
          exact (ih (by omega) h).2 _ _ hb

private theorem selected (i : JetId) (w : codec.BitWriter) (d : Bytes) (network : Bool) :
    codec.encode_core_jet_code w d network (u32 i.val) = (do
      let (w,d) ← if network then w.put d 0#u32 1#u32 else ok (w,d)
      let (w,d) ← codec.encode_core_jet_code_loop w d (row i) 4#u32
      if w.full then ok (.Err .Workspace,w,d) else ok (.Ok (),w,d)) := by
  have h : (u32 i.val).val = i.val := val32 (lt_trans i.isLt (by decide))
  have hi : (UScalar.cast .Usize (u32 i.val)).val < (368#usize).val := by
    rw [U32.cast_Usize_val_eq,h]; exact i.isLt
  have hn : ¬ UScalar.cast .Usize (u32 i.val) ≥ Slice.len codec.BY_ID.to_slice := by
    change ¬ (Slice.len _).val ≤ _
    rw [Slice.len_val]
    exact Nat.not_le_of_lt (by
      change _ < codec.BY_ID.val.length
      rw [codec.BY_ID.property]; exact hi)
  simp only [codec.encode_core_jet_code,lift,bind_tc_ok,slice_len_ok,hn,↓reduceIte,
    array_index_eq _ _ hi, U32.cast_Usize_val_eq, h, path_at,row]

private theorem catalog : ∀ i : JetId, follows i 4 0#u32 (path i) = true := by
  decide +kernel

theorem encode_core_jet_code_refines (network : Bool) (i : JetId)
    (room : Room d p (coreJetWireCode network i).length) :
    ∃ out, codec.encode_core_jet_code (writer p) d network (u32 i.val) =
      ok (.Ok (),writer (p+(coreJetWireCode network i).length),out) ∧
      Writes d p (coreJetWireCode network i) out := by
  have hf : Emits (selector network) (fun w d =>
      if network then w.put d 0#u32 1#u32 else ok (w,d)) := by
    cases network
    · exact emit_nil
    · exact emit_bit false
  obtain ⟨out,he,hw⟩ := hf.seq (path_refines (by decide) (catalog i)).1 d p room
  refine ⟨out,?_,hw⟩
  rw [selected]
  dsimp only at he
  have eq : (u32 4) = 4#u32 := rfl
  rw [eq] at he
  cases h : (if network then (writer p).put d 0#u32 1#u32 else ok (writer p,d)) with
  | ok a =>
    obtain ⟨w',d'⟩ := a
    simp only [h,bind_tc_ok,Std.uncurry] at he ⊢
    rw [he]; rfl
  | fail | div => rw [h] at he; contradiction

theorem decode_core_jet_code_refines (network : Bool) (i : JetId)
    (h : Reads d p (coreJetWireCode network i)) :
    codec.decode_core_jet_code (reader p) d network =
      ok (.Ok (u32 i.val),reader (p+(coreJetWireCode network i).length)) := by
  obtain ⟨ha,hb⟩ := h.split
  have hr := (path_refines (by decide) (catalog i)).2 d _ hb
  rw [show u32 4 = 4#u32 from rfl] at hr
  cases network
  · change codec.decode_core_jet_code_loop (reader p) d 0#u32 4#u32 = _ at hr
    simp only [codec.decode_core_jet_code,Bool.false_eq_true,↓reduceIte,bind_tc_ok,hr]
    rfl
  · change codec.decode_core_jet_code_loop (reader (p+1)) d 0#u32 4#u32 = _ at hr
    have he := read_bit (b := false) ha
    simp only [codec.decode_core_jet_code,↓reduceIte,he,bind_tc_ok,Std.uncurry,
      show (u32 false.toNat != 0#u32) = false from rfl,Bool.false_eq_true,hr,
      coreJetWireCode,List.length_append, ← Nat.add_assoc]
    rfl

theorem core_jet_code_roundtrip (network : Bool) (i : JetId)
    (room : Room d p (coreJetWireCode network i).length) :
    ∃ out q, codec.encode_core_jet_code (writer p) d network (u32 i.val) =
      ok (.Ok (),writer q,out) ∧
      codec.decode_core_jet_code (reader p) out network = ok (.Ok (u32 i.val),reader q) := by
  obtain ⟨out,he,hw⟩ := encode_core_jet_code_refines network i room
  exact ⟨out,_,he,decode_core_jet_code_refines network i hw.reads⟩

def digit (n : Nat) := if n = 0 then [] else [n]

def labels (a : Nat) :=
  digit (a / 2^27 % 64) ++ digit (a / 2^21 % 64) ++ digit (a / 2^15 % 64) ++ digit (a / 2^9 % 64)

def RowSpec (x : Std.U32) : Prop :=
  ∃ i : JetId, (x &&& 511#u32).val = i.val ∧ labels (x &&& ~~~511#u32).val = path i

private theorem row_ids : ∀ i : Fin 368,
    let x := codec.PATHS.val[i.val]'(by rw [codec.PATHS.property]; exact i.isLt)
    if h : (x &&& 511#u32).val < Simplicity.CoreJet.count then
      labels (x &&& ~~~511#u32).val = path ⟨_,h⟩ else False := by
  decide +kernel

theorem lower_bound_row (key : Std.U32) :
    ∃ x, codec.lower_bound key = ok x ∧ (RowSpec x ∨ x = core.num.U32.MAX) := by
  refine ⟨_,lower_eq key,?_⟩
  unfold lower atRow
  generalize search key 9 0#u32 368#u32 = idx
  by_cases h : idx.val < codec.PATHS.val.length
  · rw [List.getElem?_eq_getElem h]
    have hh := row_ids ⟨_,by rw [codec.PATHS.property] at h; exact h⟩
    dsimp only at hh
    split at hh
    · rename_i hi; exact .inl ⟨⟨_,hi⟩,rfl,hh⟩
    · contradiction
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    exact .inr rfl

end SimplicityCore.Verification.Codec
