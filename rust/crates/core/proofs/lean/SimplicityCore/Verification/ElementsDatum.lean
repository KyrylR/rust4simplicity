import SimplicityCore.Verification.ElementsCells

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Tx
open Simplicity (Ty ElementsJet CoreJet BitWidth Hash256 ctx8Ty)
open Simplicity.Tx Simplicity.Elements
open Simplicity.BitMachine (encode encode_length Cell)
open simplicity_core jets.elements jets.catalog.elements

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Cells} {r w : Std.U32} {env : ElementsRun}

/-- A write can skip padding. The following write may compute its position
relative to the original frame instead of the previous tag. -/
private theorem chain {p : Std.U32} {n m : Nat} {xs ys : List Cell} {act head : Action}
    (hw : Fits c w (n+m)) (pos : p.val = w.val+n) (len : xs.length = n)
    (h : Writes c w head n xs)
    (next : ∀ d, head = ok (.Ok (),d) → Fits d p m → Writes d p act m ys) :
    Writes c w act (n+m) (xs ++ ys) := by
  unfold Fits at *
  obtain ⟨d,ed,ld,hd,pd⟩ := h
  obtain ⟨e,ee,le,he,pe⟩ := next d ed (by omega)
  refine ⟨e,ee,le.trans ld,?_,fun i hi => by rw [pe _ (by omega),pd _ (by omega)]⟩
  exact (hd.congr_range (fun i hi => pe _ (by omega))).append (by rw [len,← pos]; exact he)

private def payload (c : Cells) (w : Std.U32) (d : jets.elements.Datum) : Action := do
  let i2 ← core.num.U32.wrapping_add w 2#u32
  let i3 ← lift (UScalar.cast_fromBool .U8 (d.code >= 79#u8))
  let (r2, cells3) ← jets.write_bit c i2 i3
  match r2 with
  | core.result.Result.Ok _ =>
    if d.code < 79#u8
    then
      let i4 ← core.num.U32.wrapping_add w 3#u32
      let (r3, cells4) ← jets.elements.write_pair cells3 i4 d.code
      match r3 with
      | core.result.Result.Ok _ =>
        let i5 ← core.num.U32.wrapping_add w 5#u32
        jets.tx.write_hash cells4 i5 d.hash
      | core.result.Result.Err _ => ok (r3, cells4)
    else
      let i4 ← core.num.U32.wrapping_add w 256#u32
      let i5 ← lift (UScalar.cast_fromBool .U8 (d.code >= 81#u8))
      let (r3, cells4) ← jets.write_bit cells3 i4 i5
      match r3 with
      | core.result.Result.Ok _ =>
        if d.code < 81#u8
        then
          let i6 ← core.num.U32.wrapping_add w 260#u32
          let i7 ←
            lift (UScalar.cast_fromBool .U8 (d.code = 80#u8))
          jets.write_bit cells4 i6 i7
        else
          let n ← core.num.U8.wrapping_sub d.code 81#u8
          let i6 ← core.num.U32.wrapping_add w 257#u32
          let i7 ← n >>> 2#u32
          let (r4, cells5) ← jets.elements.write_pair cells4 i6 i7
          match r4 with
          | core.result.Result.Ok _ =>
            let i8 ← core.num.U32.wrapping_add w 259#u32
            jets.elements.write_pair cells5 i8 n
          | core.result.Result.Err _ => ok (r4, cells5)
      | core.result.Result.Err _ => ok (r3, cells4)
  | core.result.Result.Err _ => ok (r2, cells3)

private theorem payload_refines (d : jets.elements.Datum) (w p : Std.U32)
    (vp : p.val = w.val+2) (hw : Fits c p 259) :
    Fills c p (payload c w d) (datumValue (instruction d)) := by
  unfold Fits at hw
  have ep : core.num.U32.wrapping_add w 2#u32 = ok p := by
    obtain ⟨_,e,v⟩ := wrapping_add_no_wrap (x := w) (y := 2#u32) (by change w.val+2 ≤ _; omega)
    rw [e,UScalar.eq_of_val_eq (v.trans vp.symm)]
  simp only [payload,lift,ge_iff_le,ep,bind_tc_ok,datumValue,instruction]
  by_cases h : d.code < 79#u8
  · obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := w) (y := 3#u32) (by change w.val+3 ≤ _; omega)
    obtain ⟨u,eu,vu⟩ := wrapping_add_no_wrap (x := w) (y := 5#u32) (by change w.val+5 ≤ _; omega)
    change q.val = w.val+3 at vq
    change u.val = w.val+5 at vu
    simp only [h,↓reduceIte,decide_eq_false (not_le.mpr h),if_pos (show d.code.bv < 79 from h)]
    refine chain (n := 1) (m := 258) (p := q) (ys := encode (twoBits d.code.bv) ++
      encode (CoreJet.ofHash256 (bytesToHash256 d.hash))) hw (by omega) rfl
      (padded false 0 (by unfold Fits; omega)) ?_
    intro b eb hb
    simp only [Bool.false_eq_true,↓reduceIte] at eb
    simp only [show UScalar.cast_fromBool .U8 false = 0#u8 from rfl,eb,bind_tc_ok,uncurry,eq]
    refine chain (n := 2) (m := 256) (p := u) (ys := encode (CoreJet.ofHash256 (bytesToHash256 d.hash)))
      hb (by omega) (by rw [encode_length]; rfl) (write_pair_refines d.code (by unfold Fits at *; omega)) ?_
    intro z ez hz
    simp only [ez,bind_tc_ok,uncurry,eu]
    exact write_hash_refines _ hz
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := w) (y := 256#u32) (by change w.val+256 ≤ _; omega)
  change q.val = w.val+256 at vq
  simp only [if_neg h,decide_eq_true (le_of_not_gt h),if_neg (show ¬d.code.bv < 79 from h)]
  let y : (Ty.sum (.word 0) (.word 2)).Sem :=
    if d.code.bv < 81 then .inl (CoreJet.ofBit (decide (d.code.bv = 80)))
    else .inr (twoBits ((d.code.bv-81) >>> 2),twoBits (d.code.bv-81))
  rw [← apply_ite Sum.inr]
  change Fills c p _ (A := datumTy) (.inr y)
  refine chain (n := 254) (m := 5) (p := q) (ys := encode y) hw (by omega) rfl
    (padded true 253 (by unfold Fits; omega)) ?_
  intro b eb hb
  simp only [↓reduceIte] at eb
  simp only [show UScalar.cast_fromBool .U8 true = 1#u8 from rfl,eb,bind_tc_ok,uncurry,eq,y]
  by_cases h1 : d.code < 81#u8
  · obtain ⟨u,eu,vu⟩ := wrapping_add_no_wrap (x := w) (y := 260#u32) (by change w.val+260 ≤ _; omega)
    change u.val = w.val+260 at vu
    simp only [h1,↓reduceIte,decide_eq_false (not_le.mpr h1),if_pos (show d.code.bv < 81 from h1)]
    refine chain (n := 4) (m := 1) (p := u) (ys := encode (CoreJet.ofBit (decide (d.code.bv = 80))))
      hb (by omega) rfl (padded false 3 (by unfold Fits at *; omega)) ?_
    intro z ez hz
    simp only [Bool.false_eq_true,↓reduceIte] at ez
    have same : decide (d.code = 80#u8) = decide (d.code.bv = 80) := by simp only [u8_eq_iff]; rfl
    simp only [show UScalar.cast_fromBool .U8 false = 0#u8 from rfl,ez,bind_tc_ok,uncurry,eu,same]
    exact writeBool _ hz
  obtain ⟨u,eu,vu⟩ := wrapping_add_no_wrap (x := w) (y := 257#u32) (by change w.val+257 ≤ _; omega)
  obtain ⟨t,et,vt⟩ := wrapping_add_no_wrap (x := w) (y := 259#u32) (by change w.val+259 ≤ _; omega)
  change u.val = w.val+257 at vu
  change t.val = w.val+259 at vt
  let n : Std.U8 := ⟨d.code.bv-81⟩
  have sub : core.num.U8.wrapping_sub d.code 81#u8 = ok n := rfl
  have sh : n >>> 2#u32 = ok (⟨n.bv >>> 2⟩ : Std.U8) := rfl
  simp only [if_neg h1,decide_eq_true (le_of_not_gt h1),if_neg (show ¬d.code.bv < 81 from h1)]
  refine chain (n := 1) (m := 4) (p := u) (ys := encode (twoBits (n.bv >>> 2)) ++ encode (twoBits n.bv))
    hb (by omega) rfl (padded true 0 (by unfold Fits at *; omega)) ?_
  intro z ez hz
  simp only [↓reduceIte] at ez
  simp only [show UScalar.cast_fromBool .U8 true = 1#u8 from rfl,ez,bind_tc_ok,uncurry,sub,eu,sh]
  refine chain (n := 2) (m := 2) (p := t) (ys := encode (twoBits n.bv)) hz (by omega)
    (by rw [encode_length]; rfl) (write_pair_refines ⟨n.bv >>> 2⟩ (by unfold Fits at *; omega)) ?_
  intro a ea ha
  simp only [ea,bind_tc_ok,uncurry,et]
  exact write_pair_refines _ ha

private theorem plus_one {p q : Std.U32} (h : p.val+1 ≤ U32.max)
    (e : core.num.U32.wrapping_add p 1#u32 = ok q) : q.val = p.val+1 := by
  obtain ⟨_,eq,v⟩ := wrapping_add_no_wrap (x := p) (y := 1#u32) h
  rw [e] at eq
  cases eq
  exact v

private theorem write_datum_refines (ds : Data) (o : ElementsOutputView) (j : Std.Usize)
    (ho : OutputReady ds o) (hw : Fits c w 261) :
    Fills c w (write_datum c w o ds j)
      (optional (fun xs : List Simplicity.Elements.Datum => optional datumValue xs[j.val]?)
        (output ds o).data) := by
  by_cases hn : o.null_data = true
  · simp only [output,hn,↓reduceIte,write_datum]
    obtain ⟨d,p,ed,ep,hp,next⟩ := write_some (optional datumValue
      (((ds.val.drop o.start.val).take o.count.val).map instruction)[j.val]?) hw
    apply next
    have bound := ho.1
    change o.start.val + o.count.val ≤ ds.val.length at bound
    simp only [ed,uncurry,bind_tc_ok,ge_iff_le,UScalar.le_equiv,ep]
    by_cases hj : o.count.val ≤ j.val
    · simp only [show core.num.Usize.wrapping_add o.start j = ok ⟨o.start.bv+j.bv⟩ from rfl,
        bind_tc_ok,hj,↓reduceIte,List.getElem?_eq_none (show
          (((ds.val.drop o.start.val).take o.count.val).map instruction).length ≤ j.val by
            simp only [List.length_map,List.length_take,List.length_drop]; omega)]
      exact write_none hp
    have less : o.start.val+j.val < ds.length := by change _ < ds.val.length; omega
    obtain ⟨ix,ex,vx⟩ := size_add o.start j (less.le.trans ds.length_ineq)
    have hx : ix.val < ds.length := vx.symm ▸ less
    have lookup : (((ds.val.drop o.start.val).take o.count.val).map instruction)[j.val]? =
        some (instruction ds.val[ix.val]) := by
      rw [List.getElem?_eq_getElem (by simp only [List.length_map,List.length_take,List.length_drop]; omega),
        List.getElem_map,List.getElem_take,List.getElem_drop]
      simp only [vx]
    rw [lookup]
    obtain ⟨e,q,ee,eq,hq,step⟩ := write_some (datumValue (instruction ds.val[ix.val])) hp
    apply step
    simp only [ex,bind_tc_ok,if_neg hj,slice_len_ok,Slice.len_val,if_neg (not_le.mpr hx),
      ee,uncurry,slice_index_usize_ok ds ix hx]
    have vp := plus_one (by unfold Fits at hw; omega) ep
    exact payload_refines _ w q ((plus_one (by unfold Fits at hw; omega) eq).trans (by omega)) hq
  · simp only [output,if_neg hn,write_datum]
    exact write_none hw

theorem indexed_datum (h : ElementsRunWf env) (i j : Std.Usize) (hw : Fits c w 261) :
    Fills c w (indexed 431#u32 c w env i j)
      (optional (fun xs : List Simplicity.Elements.Datum => optional datumValue xs[j.val]?)
        ((env.cache.tx.outputs.val.map (output env.cache.tx.data))[i.val]?.bind Output.data)) := by
  simp (config := { decide := true }) only [indexed,u32_wrap_add,bind_tc_ok,JET_OUTPUT_NULL_DATUM,
    slice_len_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,List.getElem?_map]
  by_cases hi : i.val < env.cache.tx.outputs.length
  · simp only [if_neg (not_le.mpr hi),slice_index_usize_ok _ _ hi,bind_tc_ok,
      List.getElem?_eq_getElem hi,Option.map_some,Option.bind_some]
    exact write_datum_refines _ _ _ (h.prepared.rows.outputs _ (List.getElem_mem _)) hw
  · simp only [if_pos (Nat.le_of_not_lt hi),List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    exact write_none hw

end SimplicityCore.Verification.Elements
