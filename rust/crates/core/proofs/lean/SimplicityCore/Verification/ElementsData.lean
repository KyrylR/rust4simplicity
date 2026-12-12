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

abbrev Script := Slice Std.U8
abbrev Data := Slice jets.elements.Datum
def bytes (s : Script) := s.val.map UScalar.bv

private theorem shift (x : Std.U8) (j : Std.U32) (hj : j.val ≤ 24) :
    ∃ z, (UScalar.cast .Usize x <<< j) = ok z ∧ z.val = x.val <<< j.val := by
  have bits : 32 ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e|e <;> omega
  let y := UScalar.cast .Usize x
  refine ⟨⟨y.bv <<< j.val⟩,?_,?_⟩
  · change UScalar.shiftLeft y j.val = _
    rw [UScalar.shiftLeft,if_pos (by omega)]; rfl
  · change (y.bv <<< j.val).toNat = _
    rw [BitVec.toNat_shiftLeft,UScalar.bv_toNat,U8.cast_Usize_val_eq]
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftLeft_eq]
    have hx : x.val < 2^8 := x.bv.isLt
    exact (Nat.mul_lt_mul_of_pos_right hx (by positivity)).trans_le
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))

private theorem or_val (x y : Std.Usize) : (x ||| y).val = x.val ||| y.val := BitVec.toNat_or _ _

private def LengthResult (s : Script) (p : Std.Usize) (o : Std.U8) :
    core.option.Option (Std.Usize × Std.Usize) → Prop
  | .None => pushLength (bytes s) p.val o.bv = none
  | .Some (i,n) => pushLength (bytes s) p.val o.bv = some (i.val,n.val)

private theorem push_length_refines (s : Script) (p : Std.Usize) (o : Std.U8) :
    push_length s p o ⦃ LengthResult s p o ⦄ := by
  simp only [push_length,lift,bind_tc_ok,slice_len_ok]
  by_cases a : o < 76#u8
  · have ha : o.bv < 76 := a
    simp only [a,↓reduceIte,WP.spec_ok,LengthResult,pushLength,ha,U8.cast_Usize_val_eq,UScalar.bv_toNat]
    rfl
  have ha : ¬o.bv < 76 := a
  rw [if_neg a]
  split
  · rename_i b
    have hb : o.bv > 96 := b
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,↓reduceIte]; rfl
  rename_i b
  have hb : ¬o.bv > 96 := b
  split
  · rename_i c
    have hc : o.bv ≥ 79 := c
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,↓reduceIte]; rfl
  rename_i c
  have hc : ¬o.bv ≥ 79 := c
  simp only [ge_iff_le,UScalar.le_equiv,Slice.len_val]
  split
  · rename_i he
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_none he]; rfl
  rename_i h
  have hp := Nat.lt_of_not_le h
  obtain ⟨q,eq,vq⟩ := size_add p 1#usize (hp.trans_le s.length_ineq)
  change q.val = p.val+1 at vq
  simp only [slice_index_usize_ok s p hp,eq,bind_tc_ok]
  by_cases d : o.bv < 77
  · have od : ¬(77#u8).val ≤ o.val := Nat.not_le_of_lt d
    have ne : o ≠ 78#u8 := by intro e; subst o; exact absurd d (by decide)
    simp only [od,ne,↓reduceIte,WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,vq,U8.cast_Usize_val_eq]
    rfl
  rw [if_pos (show (77#u8).val ≤ o.val from Nat.le_of_not_lt d)]
  split
  · rename_i he
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,← vq,List.getElem?_eq_none he]; rfl
  rename_i hq
  have hq' := Nat.lt_of_not_le hq
  obtain ⟨t,et,vt⟩ := size_add q 1#usize (hq'.trans_le s.length_ineq)
  change t.val = q.val+1 at vt
  have t2 : p.val+2 = t.val := by omega
  obtain ⟨y,ey,vy⟩ := shift s.val[q.val] 8#u32 (by decide)
  simp only [slice_index_usize_ok s q hq',ey,et,bind_tc_ok]
  split
  case isFalse =>
    rename_i ne
    have neq : o.bv ≠ 78 := mt (u8_eq_iff o 78#u8).mpr ne
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,if_pos neq,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,← vq,List.getElem?_eq_getElem hq',or_val,vy,U8.cast_Usize_val_eq,t2]
    rfl
  rename_i e
  have oe : ¬o.bv ≠ 78 := by rw [e]; decide
  split
  · rename_i he
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,oe,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,← vq,List.getElem?_eq_getElem hq',t2,List.getElem?_eq_none he]
    rfl
  rename_i ht
  have ht' := Nat.lt_of_not_le ht
  obtain ⟨u,eu,vu⟩ := size_add t 1#usize (ht'.trans_le s.length_ineq)
  change u.val = t.val+1 at vu
  have u3 : p.val+3 = u.val := by omega
  obtain ⟨z,ez,vz⟩ := shift s.val[t.val] 16#u32 (by decide)
  simp only [slice_index_usize_ok s t ht',ez,eu,bind_tc_ok]
  split
  · rename_i he
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,oe,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,← vq,List.getElem?_eq_getElem hq',t2,List.getElem?_eq_getElem ht',
      u3,List.getElem?_eq_none he]
    rfl
  rename_i hu
  have hu' := Nat.lt_of_not_le hu
  obtain ⟨v,ev,vv⟩ := size_add u 1#usize (hu'.trans_le s.length_ineq)
  change v.val = u.val+1 at vv
  obtain ⟨w,ew,vw⟩ := shift s.val[u.val] 24#u32 (by decide)
  simp only [slice_index_usize_ok s u hu',ew,ev,bind_tc_ok,WP.spec_ok,LengthResult,pushLength,
    ha,hb,hc,d,oe,↓reduceIte,bytes,List.getElem?_map,List.getElem?_eq_getElem hp,← vq,
    List.getElem?_eq_getElem hq',t2,List.getElem?_eq_getElem ht',u3,List.getElem?_eq_getElem hu',
    or_val,vy,vz,vw,U8.cast_Usize_val_eq,show p.val+4=v.val by omega]
  rfl

private theorem split_at (s : Script) (i : Std.Usize) (h : i.val ≤ s.length) :
    ∃ a b, core.slice.Slice.split_at s i = ok (a,b) ∧ a.val = s.val.take i.val ∧ b.val = s.val.drop i.val := by
  simp only [core.slice.Slice.split_at,rust_primitives.slice.slice_split_at,
    Aeneas.Std.core.slice.Slice.split_at,h,↓reduceDIte]
  exact ⟨_,_,rfl,by simp,by simp⟩

private theorem datum_refines (op : Std.U8) (s : Script) :
    jets.elements.datum op s ⦃ fun x => instruction x = Simplicity.Elements.datum op.bv (bytes s) ⦄ := by
  unfold jets.elements.datum Simplicity.Elements.datum
  by_cases a : op ≥ 79#u8
  · rw [if_pos a,if_pos (show op.bv ≥ 79 from a),WP.spec_ok,instruction,zero_hash]
  rw [if_neg a,if_neg (show ¬op.bv ≥ 79 from a)]
  have e : (if op < 76#u8 then ok 0#u8 else core.num.U8.wrapping_sub op 75#u8) =
      ok (⟨if op.bv < 76 then 0 else op.bv - 75⟩ : Std.U8) := by
    split <;> rename_i h
    · rw [if_pos (show op.bv < 76 from h)]; rfl
    · rw [if_neg (show ¬op.bv < 76 from h)]; rfl
  rw [e,bind_tc_ok]
  apply WP.spec_bind (hash_bytes _); intro _ hx
  simp only [WP.spec_ok,instruction,hx,bytes]

private def Parsed (s : Script) (p : Std.Usize) :
    core.option.Option (jets.elements.Datum × Std.Usize) → Prop
  | .None => parseDatum (bytes s) p.val = none
  | .Some (d,q) => parseDatum (bytes s) p.val = some (instruction d,q.val)

private theorem parse_datum_refines (s : Script) (p : Std.Usize) (hp : p.val < s.length) :
    parse_datum s p ⦃ Parsed s p ⦄ := by
  obtain ⟨q,eq,hq⟩ := size_add p 1#usize (hp.trans_le s.length_ineq)
  change q.val = p.val+1 at hq
  have e : (bytes s)[p.val]? = some s.val[p.val].bv := by
    rw [bytes,List.getElem?_map,List.getElem?_eq_getElem hp]; rfl
  simp only [parse_datum,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,
    not_le.mpr hp,↓reduceIte,slice_index_usize_ok s p hp,eq]
  apply WP.spec_bind (push_length_refines _ _ _); intro r hr
  cases r with
  | none =>
    dsimp only [LengthResult] at hr
    simp only [WP.spec_ok,Parsed,parseDatum,e,← hq,hr,Bind.bind,Option.bind]
  | some pair =>
    obtain ⟨i,n⟩ := pair
    dsimp only [LengthResult] at hr
    have len : (bytes s).length = s.length := List.length_map _
    simp only [uncurry,gt_iff_lt,UScalar.lt_equiv,Slice.len_val]
    split
    · rename_i h; simp only [WP.spec_ok,Parsed,parseDatum,e,← hq,hr,Bind.bind,Option.bind,len,not_le.mpr h,false_and,↓reduceIte]
    rename_i h
    obtain ⟨_,tail,es,_,ht⟩ := split_at s i (Nat.le_of_not_lt h)
    have tl : tail.length = s.length-i.val := by rw [Slice.length,ht,List.length_drop]
    simp only [es,bind_tc_ok,uncurry,tl]
    split
    · rename_i hn; simp only [WP.spec_ok,Parsed,parseDatum,e,← hq,hr,Bind.bind,Option.bind,len,not_le.mpr hn,and_false,↓reduceIte]
    rename_i hn
    obtain ⟨buf,_,eb,hb,_⟩ := split_at tail n (by omega)
    have max : s.length ≤ Usize.max := s.length_ineq
    obtain ⟨v,ev,vv⟩ := size_add i n (by omega)
    simp only [eb,bind_tc_ok,uncurry,ev]
    apply WP.spec_bind (datum_refines _ _); intro _ hd
    simp only [WP.spec_ok,Parsed,parseDatum,e,← hq,hr,Bind.bind,Option.bind,len,hd,vv,
      if_pos (show i.val ≤ s.length ∧ n.val ≤ s.length - i.val by omega)]
    simp only [bytes,hb,ht,List.map_drop,List.map_take]

abbrev Instructions := List Simplicity.Elements.Datum

private structure Saved (a b : Data) (base n : Nat) (xs : Instructions) : Prop where
  len : b.length = a.length
  prior : b.val.take base = a.val.take base
  count : xs.length = n
  stored : base+n ≤ b.length → ((b.val.drop base).take n).map instruction = xs

private theorem save {a b : Data} {base n : Std.Usize} {xs} (h : Saved a b base.val n.val xs)
    (d : jets.elements.Datum) :
    (do
      let i ← core.num.Usize.wrapping_add base n
      if i ≥ base then do
        let len ← core.slice.Slice.len b
        if i < len then Slice.update b i d else ok b
      else ok b) ⦃ fun c => Saved a c base.val (n.val+1) (xs ++ [instruction d]) ⦄ := by
  let i : Std.Usize := ⟨base.bv+n.bv⟩
  have e : core.num.Usize.wrapping_add base n = ok i := rfl
  have vi : i.val = (base.val+n.val) % (Usize.max+1) := by
    rw [size_bound]; exact BitVec.toNat_add _ _
  have cnt : (xs ++ [instruction d]).length = n.val+1 := by simp [h.count]
  simp only [e,bind_tc_ok,slice_len_ok,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,Slice.len_val]
  by_cases fit : base.val+n.val ≤ Usize.max
  · rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le fit)] at vi
    rw [if_pos (show base.val ≤ i.val by omega)]
    split
    · rename_i room
      rw [slice_update_ok _ _ _ room,WP.spec_ok]
      refine ⟨by rw [Slice.set_length,h.len],?_,cnt,fun _ => ?_⟩
      · simpa only [Slice.set,Slice.setAtNat,List.take_set_of_le (show base.val ≤ i.val by omega)] using h.prior
      have before := h.stored (by omega)
      rw [List.take_drop,← Nat.add_assoc,← vi,List.take_succ_eq_append_getElem
        (show i.val < (b.set i d).val.length by rw [← Slice.length,Slice.set_length]; exact room)]
      simp only [Slice.set,Slice.setAtNat,List.take_set_of_le (le_refl _),List.getElem_set,↓reduceIte]
      have le : base.val ≤ (b.val.take i.val).length := by
        rw [List.length_take,min_eq_left room.le]; omega
      rw [List.drop_append_of_le_length le,List.map_append,List.map_singleton,
        vi,← List.take_drop,before]
    · exact (WP.spec_ok _).mpr ⟨h.len,h.prior,cnt,by intro; omega⟩
  · have bound : n.val ≤ Usize.max := by scalar_tac
    have max : b.length ≤ Usize.max := b.length_ineq
    have lt : i.val < base.val := by
      rw [vi,Nat.mod_eq_sub_mod (by omega)]
      exact (Nat.mod_le _ _).trans_lt (by omega)
    rw [if_neg (not_le.mpr lt)]
    exact (WP.spec_ok _).mpr ⟨h.len,h.prior,cnt,by intro; omega⟩

private def DataResult (a : Data) (base : Nat) (result : Option Instructions)
    (r : core.option.Option Std.Usize × Data) : Prop :=
  match r.1 with
  | .None => result = none ∧ Saved a r.2 base 0 []
  | .Some n => ∃ xs, result = some xs ∧ Saved a r.2 base n.val xs

private theorem initial (a : Data) (b : Nat) : Saved a a b 0 [] :=
  ⟨rfl,rfl,rfl,by simp⟩

private theorem parser (s : Script) (a : Data) (b : Std.Usize) :
    parse_null_data_loop s a b 1#usize 0#usize ⦃
      DataResult a b.val (parseData (bytes s) s.length 1) ⦄ := by
  unfold parse_null_data_loop
  apply loop.spec_decr_nat (measure := fun (_,_,n) => s.length-n.val)
    (inv := fun (g,p,n) => ∃ xs, Saved a g b.val n.val xs ∧
      parseData (bytes s) s.length 1 =
        (parseData (bytes s) (s.length-n.val) p.val).map (xs ++ ·))
  · rintro ⟨g,p,n⟩ ⟨xs,h,e⟩
    simp only [parse_null_data_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,
      ge_iff_le,UScalar.le_equiv,Slice.len_val]
    split
    case isFalse =>
      rename_i stop
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt stop),parseData,Option.map_some,List.append_nil] at e
      exact (WP.spec_ok _).mpr ⟨xs,e,h⟩
    rename_i lt
    obtain ⟨m,em,vm⟩ := usize_succ_of_index s n lt
    rw [show s.length-n.val = s.length-m.val+1 by omega,parseData,
      show (bytes s).length = s.length from List.length_map _] at e
    split
    · rename_i stop
      rw [if_pos stop,Option.map_some,List.append_nil] at e
      exact (WP.spec_ok _).mpr ⟨xs,e,h⟩
    rename_i hp
    rw [if_neg hp] at e
    apply WP.spec_bind (parse_datum_refines _ _ (Nat.lt_of_not_le hp))
    intro r hr
    cases r with
    | none =>
      dsimp only [Parsed] at hr
      rw [hr] at e
      exact (WP.spec_ok _).mpr ⟨e,h.len,h.prior,rfl,by simp⟩
    | some pair =>
      obtain ⟨d,q⟩ := pair
      dsimp only [Parsed] at hr
      rw [hr] at e
      obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (save h d)
      simp only [slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,Slice.len_val] at ez
      simp only [uncurry,em,bind_tc_ok]
      have ei : core.num.Usize.wrapping_add b n = ok ⟨b.bv+n.bv⟩ := rfl
      rw [ei,bind_tc_ok] at ez
      simp only [ei,bind_tc_ok,ez,WP.spec_ok]
      refine ⟨⟨_,vm.symm ▸ hz,?_⟩,by omega⟩
      rw [e]
      dsimp only [Bind.bind,Option.bind]
      cases parseData (bytes s) (s.length-m.val) q.val <;> simp [List.append_assoc]
  · refine ⟨[],initial _ _,?_⟩
    simp only [show (0#usize).val = 0 from rfl,show (1#usize).val = 1 from rfl,
      Nat.sub_zero,List.nil_append,Option.map_id_fun',id_eq]

theorem empty_script (s : Script) : core.slice.Slice.is_empty s = ok (bytes s).isEmpty := by
  simp only [core.slice.Slice.is_empty,slice_len_ok,bind_tc_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,UScalar.eq_equiv,Slice.len_val,List.isEmpty_iff_length_eq_zero,
    bytes,List.length_map]; rfl

private theorem parse_null_data_refines (s : Script) (a : Data) (b : Std.Usize) :
    parse_null_data s a b ⦃ DataResult a b.val (nullData (bytes s)) ⦄ := by
  rw [parse_null_data,empty_script,bind_tc_ok,nullData]
  split
  · rename_i he
    have z := List.isEmpty_iff_length_eq_zero.mp he
    rw [List.getElem?_eq_none z.le,if_neg (by decide)]
    exact (WP.spec_ok _).mpr ⟨rfl,initial a _⟩
  rename_i he
  have pos : 0 < s.length := by
    simp only [List.isEmpty_iff_length_eq_zero,bytes,List.length_map] at he
    exact Nat.pos_of_ne_zero he
  have first : (bytes s)[0]? = some s.val[0].bv := by
    rw [bytes,List.getElem?_map,List.getElem?_eq_getElem pos]; rfl
  simp only [slice_index_usize_ok s 0#usize pos,bind_tc_ok,bne_iff_ne,first,Option.some.injEq]
  split
  · rename_i ne
    rw [if_neg (show s.val[0].bv ≠ 106 from mt (u8_eq_iff _ _).mpr ne)]
    exact (WP.spec_ok _).mpr ⟨rfl,initial _ _⟩
  · rename_i eq
    rw [if_pos (show s.val[0].bv = 106 from (u8_eq_iff _ _).mp (not_not.mp eq)),show (bytes s).length = s.length from List.length_map _]
    exact parser s a b

theorem explicit_asset_eq (a : jets.elements.Confidential) :
    explicit_asset a = ok (explicitAsset (confidential a)) := by cases a <;> rfl

theorem explicit_amount_eq (v : jets.elements.Amount) :
    explicit_amount v = ok (explicitAmount (value v)) := by cases v <;> rfl

private theorem blinded_asset_eq (a : jets.elements.Confidential) :
    blinded_asset a = ok (blindedAsset (confidential a)) := by cases a <;> rfl

private theorem parsed_rows (s : Script) (a : Data) (b : Std.Usize) :
    ∃ r g flag n xs, parse_null_data s a b = ok (r,g) ∧
      (match r with
      | core.option.Option.None => ok (false,0#usize)
      | core.option.Option.Some j => ok (true,j)) = (ok (flag,n) : RustM _) ∧
      nullData (bytes s) = (if flag then some xs else none) ∧ Saved a g b.val n.val xs ∧
      (nullData (bytes s)).getD [] = xs := by
  obtain ⟨⟨r,g⟩,e,h⟩ := WP.spec_imp_exists (parse_null_data_refines s a b)
  cases r with
  | none =>
    obtain ⟨eq,h⟩ := h
    exact ⟨_,_,false,0#usize,[],e,rfl,eq,h,by rw [eq]; rfl⟩
  | some n =>
    obtain ⟨xs,eq,h⟩ := h
    exact ⟨_,_,true,n,xs,e,rfl,eq,h,by rw [eq]; rfl⟩

/-- The used prefix survives even if a later script is malformed. The caller
only needs space for complete, valid null-data scripts. -/
theorem prepare_output_refines (a : jets.elements.Confidential) (v : jets.elements.Amount)
    (nonce : jets.elements.Confidential) (s range surj : Script) (ds : Data) (b : Std.Usize) :
    prepare_output a v nonce s range surj ds b ⦃ fun (r,g,u) =>
      g.length = ds.length ∧ g.val.take b.val = ds.val.take b.val ∧
      match r with
      | .Err e => e = .OutOfBounds ∧ u = b ∧ ds.length < b.val + ((nullData (bytes s)).getD []).length
      | .Ok o => u.val = b.val + ((nullData (bytes s)).getD []).length ∧ u.val ≤ g.length ∧
        o.start.val + o.count.val = u.val ∧
        output g o = prepareOutput (confidential a) (value v) (confidential nonce)
          (bytes s) (bytes range) (bytes surj) ⦄ := by
  simp only [prepare_output,slice_len_ok,bind_tc_ok,gt_iff_lt,UScalar.lt_equiv,Slice.len_val]
  split
  · rename_i big; exact (WP.spec_ok _).mpr ⟨rfl,rfl,rfl,rfl,by omega⟩
  rename_i fit
  obtain ⟨r,g,flag,n,xs,er,en,ex,h,hx⟩ := parsed_rows s ds b
  obtain ⟨d,ed,vd⟩ := size_sub g.len b (by rw [Slice.len_val,h.len]; exact Nat.le_of_not_lt fit)
  rw [Slice.len_val] at vd
  simp only [er,bind_tc_ok,uncurry,ed,hx,h.count]
  apply WP.spec_bind (Pₘ := fun y => y = (flag,n))
  · apply WP.exists_imp_spec; exact ⟨_,by cases r <;> exact en,rfl⟩
  intro y hy
  simp only [hy,uncurry]
  split
  · rename_i big
    exact (WP.spec_ok _).mpr ⟨h.len,h.prior,rfl,rfl,by have := h.len; omega⟩
  rename_i small
  have bound : b.val+n.val ≤ g.length := by have := h.len; omega
  obtain ⟨u,eu,vu⟩ := size_add b n (bound.trans g.length_ineq)
  obtain ⟨w,ew,vw⟩ := normalized v
  simp only [eu,ew,empty_script,explicit_asset_eq,explicit_amount_eq,blind,blinded_asset_eq,bind_tc_ok]
  apply WP.spec_bind (hash_bytes _); intro _ hs
  apply WP.spec_bind (proof_refines _ _); intro _ hr
  apply WP.spec_bind (proof_refines _ _); intro _ hp
  simp only [WP.spec_ok,output,prepareOutput,h.stored bound,vu,vw,ex]
  exact ⟨h.len,h.prior,trivial,bound,trivial,by rw [hs,hr,hp]; rfl⟩

theorem output_preserved {a g : Data} {n : Nat} (p : g.val.take n = a.val.take n)
    (o : ElementsOutputView) (h : o.start.val + o.count.val ≤ n) :
    output g o = output a o := by
  have eq := congrArg (List.take (o.start.val + o.count.val)) p
  simp only [List.take_take,min_eq_left h] at eq
  simp only [output,List.take_drop,eq]

end SimplicityCore.Verification.Elements
