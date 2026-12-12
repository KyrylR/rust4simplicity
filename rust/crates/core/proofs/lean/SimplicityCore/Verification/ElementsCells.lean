/- Elements cell encoding, datum writes, context updates, and issuance/fee field readers. -/
import SimplicityCore.Verification.ElementsCache
import SimplicityCore.Verification.NetworkJets
import SimplicityCore.Verification.JetsTxCells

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

section -- ElementsCells
variable {c : Cells} {r w : Std.U32} {env : ElementsRun}

private theorem put_bit (n : Std.U8) (hw : Fits c w 1) :
    Fills c w (jets.write_bit c w n) (CoreJet.ofBit (n.bv.getLsbD 0)) := by
  obtain ⟨_,d,he,h⟩ := write_bit_refines c w n
  rw [if_pos (by unfold Fits at hw; omega)] at h
  obtain ⟨rfl,hl,hb,hp⟩ := h
  refine ⟨d,he,hl,(cellsMatch_bit_iff _ _ _).mpr ?_,fun q hq => hp _ (by change q < w.val ∨ w.val+1 ≤ q at hq; omega)⟩
  rw [hb,show ∀ b, CoreJet.toBit (CoreJet.ofBit b) = b by intro b; cases b <;> rfl]
  exact show (n.bv.toNat % 2 == 1) = n.bv.getLsbD 0 from
    (show ∀ x : BitVec 8, (x.toNat % 2 == 1) = x.getLsbD 0 by decide +kernel) _

theorem write_pair_refines (n : Std.U8) (hw : Fits c w 2) :
    Fills c w (write_pair c w n) (twoBits n.bv) := by
  have e : n >>> 1#u32 = ok (⟨n.bv >>> 1⟩ : Std.U8) := rfl
  rw [write_pair,e,bind_tc_ok]
  have bit : (n.bv >>> 1).getLsbD 0 = n.bv.getLsbD 1 := by simp
  unfold twoBits
  rw [← bit]
  exact write_two (fun c w => jets.write_bit c w ⟨n.bv >>> 1⟩) (fun c w => jets.write_bit c w n)
    1#u32 (n := 1) (a := encode (CoreJet.ofBit ((n.bv >>> 1).getLsbD 0)))
    (b := encode (CoreJet.ofBit (n.bv.getLsbD 0))) hw (by rw [encode_length]; rfl)
    (put_bit _ (by unfold Fits at *; omega)) (put_bit _)

theorem padded (b : Bool) (n : Nat) (hw : Fits c w (1+n)) :
    Writes c w (jets.write_bit c w (if b then 1#u8 else 0#u8)) (1+n)
      (some b :: List.replicate n none) := by
  obtain ⟨d,e,l,h,p⟩ := write_bit_of_bool (cells := c) (w := w) b (by unfold Fits at hw; omega)
  refine ⟨d,e,l,?_,fun i hi => p _ (by omega)⟩
  have bit : encode (CoreJet.ofBit b) = [some b] := by cases b <;> rfl
  rw [bit] at h
  exact h.append (.replicate_none _ _ _)

theorem write_conf_refines (a : jets.elements.Confidential) (hw : Fits c w 258) :
    Fills c w (write_conf c w a) (conf (confidential a)) := by
  unfold Fits at hw
  induction a with
  | None =>
    have h := write_two (fun c w => write_pair c w 0#u8)
      (fun c w => jets.tx.write_hash c w (Array.repeat 32#usize 0#u8)) 2#u32 (n := 256)
      hw (by rw [encode_length]; rfl) (write_pair_refines 0#u8 (by unfold Fits; omega)) (write_hash_refines _)
    rw [zero_hash] at h
    exact h
  | Explicit x =>
    exact write_two (fun c w => jets.write_bit c w 1#u8) (fun c w => jets.tx.write_hash c w x)
      2#u32 (n := 256) hw rfl (padded true 1 (by unfold Fits; omega)) (write_hash_refines _)
  | Blinded odd x =>
    have h := write_two (fun c w => write_pair c w (UScalar.cast_fromBool .U8 odd))
      (fun c w => jets.tx.write_hash c w x) 2#u32 (n := 256) hw (by rw [encode_length]; rfl)
      (write_pair_refines _ (by unfold Fits; omega)) (write_hash_refines _)
    cases odd <;> exact h

theorem write_amount_refines (a : jets.elements.Amount) (ha : a ≠ .None) (hw : Fits c w 258) :
    Fills c w (write_amount c w a) (amount (value a)) := by
  unfold Fits at hw
  induction a with
  | None => contradiction
  | Explicit n =>
    exact write_two (fun c w => jets.write_bit c w 1#u8) (fun c w => jets.word.write_uint c w 64#u32 n)
      194#u32 (n := 64) hw rfl (padded true 193 (by unfold Fits; omega)) (write64 _)
  | Blinded odd x => exact write_conf_refines (.Blinded odd x) hw

theorem write_value_refines (a : jets.elements.Confidential) (v : jets.elements.Amount) (hv : v ≠ .None)
    (hw : Fits c w 516) :
    Fills (A := valueTy) c w (write_value c w a v) (conf (confidential a),amount (value v)) :=
  write_two (fun c w => write_conf c w a) (fun c w => write_amount c w v)
    258#u32 (n := 258) hw (by rw [encode_length]; rfl)
    (write_conf_refines a (by unfold Fits at *; omega)) (write_amount_refines v hv)

theorem write_nonce_refines (ds : Data) (o : ElementsOutputView) (hw : Fits c w 259) :
    Fills c w (write_output 429#u32 c w o) (nonce (output ds o).nonce) := by
  rcases o with ⟨a,v,n,s,e,r,p,q,f,i,k⟩
  induction n
  · exact write_none (B := confTy) hw
  all_goals
    simp only [write_output,output,nonce,confidential]
    first
      | rename_i x
        obtain ⟨d,z,ed,ez,hz,next⟩ := write_some (conf (confidential (.Explicit x))) hw
        simp only [ed,uncurry,bind_tc_ok,ez]
        exact next _ (write_conf_refines _ hz)
      | rename_i b x
        obtain ⟨d,z,ed,ez,hz,next⟩ := write_some (conf (confidential (.Blinded b x))) hw
        simp only [ed,uncurry,bind_tc_ok,ez]
        exact next _ (write_conf_refines _ hz)

theorem write_fee_refines (ds : Data) (o : ElementsOutputView) (hw : Fits c w 1) :
    Fills c w (write_output 432#u32 c w o) (CoreJet.ofBit (isFee (output ds o))) := by
  simp only [write_output,explicit_asset_eq,explicit_amount_eq,bind_tc_ok,lift,isFee,output]
  split_ifs <;> simp_all only [Bool.and_self,Bool.false_and,Bool.true_and,Bool.not_eq_true,
    bind_tc_ok] <;> exact writeBool _ hw
end

section -- ElementsDatum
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
end

section -- ElementsContext
variable {c : Cells} {r w : Std.U32} {env : ElementsRun}

open Simplicity (ctx8Decode ctx8Ty_bitSize)

private theorem blinded {b : (Ty.word 0).Sem} {x : (Ty.word 8).Sem}
    (hr : Fits c r 258) (hin : CellsMatch c r.val ([some false] ++ (encode b ++ encode x))) :
    ∃ a, read_conf c r = ok (.Ok (.Blinded (CoreJet.toBit b) a)) ∧
      read_amount c r = ok (.Ok (.Blinded (CoreJet.toBit b) a)) ∧
      bytesToHash256 a = CoreJet.toHash256 x := by
  unfold Fits at hr
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32) (by change r.val+1 ≤ _; omega)
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := r) (y := 2#u32) (by change r.val+2 ≤ _; omega)
  change p.val = r.val+1 at vp
  change q.val = r.val+2 at vq
  have tag : bitAt c r.val = false := hin 0 (by simp) false rfl
  have rest := hin.append_right
  rw [show r.val+[some false].length = p.val from vp.symm] at rest
  have bit := (cellsMatch_bit_iff _ _ _).mp rest.append_left
  have tail := rest.append_right
  rw [encode_length,Ty.word_bitSize,show p.val+2^0 = q.val by omega] at tail
  obtain ⟨a,ea,ha⟩ := read_hash_refines (r := q) (by unfold Fits; omega) tail
  have parity : ∀ t : Bool, ((if t then 1#u8 else 0#u8) != 0#u8) = t := by intro t; cases t <;> decide
  refine ⟨a,?_,?_,ha⟩ <;>
    simp only [read_conf,read_amount,read_bit_refines,if_pos (show r.val < 8*c.length by omega),
      if_pos (show p.val < 8*c.length by omega),bind_tc_ok,ep,eq,ea,bit,tag,parity,
      Bool.false_eq_true,↓reduceIte,show (0#u8 != 0#u8) = false by decide]

private theorem read_conf_refines (x : confTy.Sem) (hr : Fits c r 258)
    (hin : CellsMatch c r.val (encode x)) :
    ∃ a, read_conf c r = ok (.Ok a) ∧ confidential a = readConf x := by
  cases x with
  | inl t =>
    obtain ⟨a,ea,_,ha⟩ := blinded (b := t.1) (x := t.2) hr hin
    exact ⟨_,ea,by simp only [confidential,readConf,ha]⟩
  | inr x =>
    unfold Fits at hr
    obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32) (by change r.val+1 ≤ _; omega)
    obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := r) (y := 2#u32) (by change r.val+2 ≤ _; omega)
    change p.val = r.val+1 at vp
    change q.val = r.val+2 at vq
    change CellsMatch c r.val ([some true,none] ++ encode x) at hin
    have tag : bitAt c r.val = true := hin 0 (by simp) true rfl
    have tail := hin.append_right
    rw [show r.val+[some true,none].length = q.val from vq.symm] at tail
    obtain ⟨a,ea,ha⟩ := read_hash_refines (r := q) (by unfold Fits; omega) tail
    refine ⟨.Explicit a,?_,by simp only [confidential,readConf,ha]⟩
    simp only [read_conf,read_bit_refines,if_pos (show r.val < 8*c.length by omega),
      if_pos (show p.val < 8*c.length by omega),bind_tc_ok,ep,eq,ea,tag,↓reduceIte,
      show (1#u8 != 0#u8) = true by decide]

private theorem read_amount_refines (x : amountTy.Sem) (hr : Fits c r 258)
    (hin : CellsMatch c r.val (encode x)) :
    ∃ v, read_amount c r = ok (.Ok v) ∧ value v = readAmount x := by
  cases x with
  | inl t =>
    obtain ⟨a,_,ea,ha⟩ := blinded (b := t.1) (x := t.2) hr hin
    exact ⟨_,ea,by simp only [value,readAmount,ha]⟩
  | inr n =>
    unfold Fits at hr
    obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 194#u32) (by change r.val+194 ≤ _; omega)
    change p.val = r.val+194 at vp
    change CellsMatch c r.val ((some true :: List.replicate 193 none) ++ encode n) at hin
    have tag : bitAt c r.val = true := hin 0 (by simp) true rfl
    have tail := hin.append_right
    rw [show r.val+(some true :: List.replicate 193 none).length = p.val from vp.symm] at tail
    have en := read_uint_refines .w64 n (r := p) (by change p.val+64 ≤ _; omega) tail
    refine ⟨.Explicit (widen (BitWidth.w64.read n)),?_,?_⟩
    · simp only [read_amount,read_bit_refines,if_pos (show r.val < 8*c.length by omega),
        bind_tc_ok,ep,tag,↓reduceIte,show (1#u8 != 0#u8) = true by decide]
      rw [show 64#u32 = width .w64 from rfl,en,bind_tc_ok]
    · exact congrArg Simplicity.Elements.Amount.explicit (BitVec.eq_of_toNat_eq (widen_val _))

/-- Even an absent peg-in has 256 readable padding cells. No bit of that
padding contributes to the digest. -/
private theorem word_at (c : Cells) (k n : Nat) :
    ∃ x : (Ty.word n).Sem, CellsMatch c k (encode x) := by
  induction n generalizing k with
  | zero =>
    refine ⟨CoreJet.ofBit (bitAt c k),(cellsMatch_bit_iff ..).mpr ?_⟩
    cases bitAt c k <;> rfl
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih k
    obtain ⟨b,hb⟩ := ih (k+(encode a).length)
    exact ⟨(a,b),ha.append hb⟩

private theorem pegin (x : (opt (.word 8)).Sem) (hr : Fits c r 257)
    (hin : CellsMatch c r.val (encode x)) :
    ∃ b p a, jets.read_bit c r = ok (.Ok b) ∧ core.num.U32.wrapping_add r 1#u32 = ok p ∧
      jets.tx.read_hash c p = ok (.Ok a) ∧ optHash ⟨b != 0#u8,a⟩ = readOptHash x := by
  unfold Fits at hr
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32) (by change r.val+1 ≤ _; omega)
  change p.val = r.val+1 at vp
  rw [read_bit_refines,if_pos (show r.val < 8*c.length by omega)]
  cases x with
  | inl _ =>
    have tag : bitAt c r.val = false := hin 0 (by rw [encode_length]; decide) false rfl
    obtain ⟨y,hy⟩ := word_at c p.val 8
    obtain ⟨a,ea,_⟩ := read_hash_refines (r := p) (by unfold Fits; omega) hy
    rw [tag]
    exact ⟨_,_,_,rfl,ep,ea,rfl⟩
  | inr y =>
    change CellsMatch c r.val ([some true] ++ encode y) at hin
    have tag : bitAt c r.val = true := hin 0 (by simp) true rfl
    have tail := hin.append_right
    rw [show r.val+[some true].length = p.val from vp.symm] at tail
    obtain ⟨a,ea,ha⟩ := read_hash_refines (r := p) (by unfold Fits; omega) tail
    rw [tag]
    exact ⟨_,_,_,rfl,ep,ea,congrArg some ha⟩

theorem point_context (x : ctx8Ty.Sem) (a : (opt (.word 8)).Sem) (t : (Ty.word 8).Sem)
    (v : (Ty.word 5).Sem) (hr : Fits c r 1375) (hw : Fits c w 830)
    (hin : CellsMatch c r.val (encode x ++ (encode a ++ (encode t ++ encode v)))) :
    JetResult c w (update_context 396#u32 c r w)
      (extend x (optBytes (readOptHash a) ++ outpointBytes (CoreJet.toHash256 t) (CoreJet.toU32 v))) := by
  unfold Fits at hr
  have h := read_ctx8_refines x (by omega) hin.append_left
  unfold update_context extend
  cases e : ctx8Decode x <;> rw [e] at h
  · rw [h,bind_tc_ok]; rfl
  obtain ⟨ctx,ec,hc⟩ := h
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 830#u32) (by change r.val+830 ≤ _; omega)
  change p.val = r.val+830 at vp
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := p) (y := 257#u32) (by change p.val+257 ≤ _; omega)
  obtain ⟨u,eu,vu⟩ := wrapping_add_no_wrap (x := p) (y := 513#u32) (by change p.val+513 ≤ _; omega)
  change q.val = p.val+257 at vq
  change u.val = p.val+513 at vu
  have tail := hin.append_right
  rw [encode_length,ctx8Ty_bitSize,← vp] at tail
  obtain ⟨b,s,d,eb,es,ed,hd⟩ := pegin a (by unfold Fits; omega) tail.append_left
  have pt := tail.append_right
  rw [encode_length,show (opt (.word 8)).bitSize = 257 from rfl,← vq] at pt
  obtain ⟨t',et,ht⟩ := read_hash_refines (r := q) (by unfold Fits; omega) pt.append_left
  have num := pt.append_right
  rw [encode_length,Ty.word_bitSize,show q.val+2^8 = u.val by omega] at num
  obtain ⟨n,en,hn⟩ := read32 (r := u) (by unfold Fits; omega) num
  obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_opt_refines (start hc) ⟨b != 0#u8,d⟩)
  obtain ⟨k,ek,hk⟩ := WP.spec_imp_exists (append_outpoint_refines hz t' n)
  rw [← append_bytes,hd,ht,hn] at hk
  simp only [ec,ep,eb,es,ed,eq,et,eu,en,ez,ek,bind_tc_ok,Option.bind_some]
  refine publish hc.valid ?_ hk hw
  cases readOptHash a <;> simp only [optBytes,outpointBytes,List.length_append,List.length_cons,
    List.length_nil,Hash256.toBytes_length,Hash256.wordToBytes] <;> decide

theorem value_context (x : ctx8Ty.Sem) (a : confTy.Sem) (v : amountTy.Sem)
    (hr : Fits c r 1346) (hw : Fits c w 830)
    (hin : CellsMatch c r.val (encode x ++ (encode a ++ encode v))) :
    JetResult c w (update_context 397#u32 c r w) (extend x (valueBytes (readConf a) (readAmount v))) := by
  unfold Fits at hr
  have h := read_ctx8_refines x (by omega) hin.append_left
  unfold update_context extend
  cases e : ctx8Decode x <;> rw [e] at h
  · rw [h,bind_tc_ok]; rfl
  obtain ⟨ctx,ec,hc⟩ := h
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 830#u32) (by change r.val+830 ≤ _; omega)
  change p.val = r.val+830 at vp
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := p) (y := 258#u32) (by change p.val+258 ≤ _; omega)
  change q.val = p.val+258 at vq
  have tail := hin.append_right
  rw [encode_length,ctx8Ty_bitSize,← vp] at tail
  obtain ⟨a',ea,ha⟩ := read_conf_refines a (by unfold Fits; omega) tail.append_left
  have rest := tail.append_right
  rw [encode_length,show confTy.bitSize = 258 from rfl,← vq] at rest
  obtain ⟨v',ev,hv⟩ := read_amount_refines v (r := q) (by unfold Fits; omega) rest
  obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_value_refines (start hc) a' v')
  rw [ha,hv] at hz
  simp only [ec,ep,ea,eq,ev,ez,bind_tc_ok,Option.bind_some]
  refine publish hc.valid ?_ hz hw
  cases readConf a <;> cases readAmount v <;>
    simp [valueBytes,amountBytes,confBytes,Hash256.toBytes_length,Simplicity.SHA256.u64ToBeBytes]

theorem nonce_context (x : ctx8Ty.Sem) (a : (opt confTy).Sem)
    (hr : Fits c r 1089) (hw : Fits c w 830)
    (hin : CellsMatch c r.val (encode x ++ encode a)) :
    JetResult c w (update_context 398#u32 c r w) (extend x (confBytes 2 (readNonce a))) := by
  unfold Fits at hr
  have h := read_ctx8_refines x (by omega) hin.append_left
  unfold update_context extend
  cases e : ctx8Decode x <;> rw [e] at h
  · rw [h,bind_tc_ok]; rfl
  obtain ⟨ctx,ec,hc⟩ := h
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 830#u32) (by change r.val+830 ≤ _; omega)
  change p.val = r.val+830 at vp
  have tail := hin.append_right
  rw [encode_length,ctx8Ty_bitSize,← vp] at tail
  simp only [ec,ep,bind_tc_ok,read_bit_refines,if_pos (show p.val < 8*c.length by omega),
    Option.bind_some]
  cases a with
  | inl _ =>
    have tag : bitAt c p.val = false := tail 0 (by rw [encode_length]; decide) false rfl
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_conf_refines (start hc) .None 2#u8)
    simp only [tag,Bool.false_eq_true,↓reduceIte,ez,bind_tc_ok]
    exact publish hc.valid (by change 1 ≤ 69; decide) hz hw
  | inr a =>
    change CellsMatch c p.val ([some true] ++ encode a) at tail
    have tag : bitAt c p.val = true := tail 0 (by simp) true rfl
    obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := p) (y := 1#u32) (by change p.val+1 ≤ _; omega)
    change q.val = p.val+1 at vq
    have bits := tail.append_right
    rw [show p.val+[some true].length = q.val from vq.symm] at bits
    obtain ⟨a',ea,ha⟩ := read_conf_refines a (r := q) (by unfold Fits; omega) bits
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_conf_refines (start hc) a' 2#u8)
    rw [ha] at hz
    simp only [tag,↓reduceIte,show (1#u8 = 0#u8) = False by decide,eq,ea,ez,bind_tc_ok]
    refine publish hc.valid ?_ hz hw
    cases readNonce (.inr a) <;> simp [confBytes,Hash256.toBytes_length]
end

section -- ElementsFields
variable {c : Cells} {r w : Std.U32} {env : ElementsRun}

private def tagged (present : Bool) (c : Cells) (w : Std.U32) (k : Cells → Std.U32 → Action) : Action := do
  if present then
    let (res,d) ← jets.write_bit c w 1#u8
    match res with
    | .Ok _ => do let p ← core.num.U32.wrapping_add w 1#u32; k d p
    | .Err _ => ok (res,d)
  else jets.write_bit c w 0#u8

private theorem tagged_refines {B : Ty} (present : Bool) (x : B.Sem) (k : Cells → Std.U32 → Action)
    (hw : Fits c w (1+B.bitSize)) (hk : ∀ d p, Fits d p B.bitSize → Fills d p (k d p) x) :
    Fills c w (tagged present c w k) (ElementsJet.whenPresent present x) := by
  cases present
  · exact write_none hw
  · obtain ⟨d,p,ed,ep,hp,next⟩ := write_some x hw
    simp only [tagged,↓reduceIte,ed,uncurry,bind_tc_ok,ep]; exact next _ (hk _ _ hp)

private theorem tagged_hash (p : Bool) (h : Hash) (hw : Fits c w 257) :
    Fills c w (tagged p c w fun d q => jets.tx.write_hash d q h)
      (ElementsJet.whenPresent p (CoreJet.ofHash256 (bytesToHash256 h))) :=
  tagged_refines p _ _ hw (fun _ _ => write_hash_refines _)

private theorem tagged_amt (p : Bool) (a : jets.elements.Amount) (ha : a ≠ .None) (hw : Fits c w 259) :
    Fills c w (tagged p c w fun d q => write_amount d q a)
      (ElementsJet.whenPresent p (amount (value a))) :=
  tagged_refines p _ _ hw (fun _ _ => write_amount_refines _ ha)

theorem issuance_flag (x : jets.elements.Issuance) (hw : Fits c w 2) :
    Fills c w (write_issuance 412#u32 c w x) (ElementsJet.whenPresent x.present (CoreJet.ofBit (issue x).reissue)) :=
  tagged_refines x.present _ (fun d p => jets.write_bit d p (UScalar.cast_fromBool .U8 x.reissue)) hw (fun _ _ => writeBool _)

theorem issuance_asset (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 413#u32 c w x) (ElementsJet.whenPresent x.present (CoreJet.ofHash256 (issue x).assetId)) :=
  tagged_hash x.present x.asset_id hw

theorem issuance_token (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 414#u32 c w x) (ElementsJet.whenPresent x.present (CoreJet.ofHash256 (issue x).tokenId)) :=
  tagged_hash x.present x.token_id hw

theorem issuance_entropy (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 415#u32 c w x) (ElementsJet.whenPresent x.present (CoreJet.ofHash256 (issue x).entropy)) :=
  tagged_hash x.present x.entropy hw

theorem blinding_nonce (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 459#u32 c w x) (ElementsJet.whenPresent x.reissue (CoreJet.ofHash256 (issue x).nonce)) :=
  tagged_hash x.reissue x.nonce hw

theorem issuance_contract (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 460#u32 c w x) (ElementsJet.whenPresent (x.present && !x.reissue) (CoreJet.ofHash256 (issue x).field)) := by
  have present : (if x.present then ok (decide (¬ x.reissue = true)) else ok false) = ok (x.present && !x.reissue) := by
    cases x.present <;> cases x.reissue <;> rfl
  simp only [write_issuance,present]; exact tagged_hash _ x.field hw

theorem reissuance_entropy (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 461#u32 c w x) (ElementsJet.whenPresent x.reissue (CoreJet.ofHash256 (issue x).field)) :=
  tagged_hash x.reissue x.field hw

theorem issued_asset (x : jets.elements.Issuance) (hv : x.asset ≠ .None) (hw : Fits c w 259) :
    Fills c w (write_issuance 462#u32 c w x) (ElementsJet.whenPresent x.present (amount (issue x).asset)) :=
  tagged_amt x.present x.asset hv hw

theorem issued_token (x : jets.elements.Issuance) (hv : x.token ≠ .None) (hw : Fits c w 259) :
    Fills c w (write_issuance 463#u32 c w x) (ElementsJet.whenPresent x.present (amount (issue x).token)) :=
  tagged_amt x.present x.token hv hw

theorem datum_result (d : jets.catalog.Extension) (h : ElementsRunWf env)
    (x y : (Ty.word 5).Sem) (hr : Fits c r 64) (hw : Fits c w 261)
    (hin : CellsMatch c r.val (encode x ++ encode y)) :
    JetResult c w (execute 431#u32 d c r w env) (ElementsJet.eval (runView env) .outputNullDatum (x,y)) := by
  unfold Fits at hr
  obtain ⟨i,ei,hi⟩ := read32 (by omega) hin.append_left
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 32#u32) (by change r.val+32 ≤ _; omega)
  have tail := hin.append_right; rw [encode_length,Ty.word_bitSize,← show p.val = r.val+2^5 from vp] at tail
  change p.val = r.val+32 at vp; obtain ⟨j,ej,hj⟩ := read32 (r := p) (by unfold Fits; omega) tail
  have datum := indexed_datum h (UScalar.cast .Usize i) (UScalar.cast .Usize j) hw
  rw [U32.cast_Usize_val_eq,U32.cast_Usize_val_eq,
    show i.val = (CoreJet.toU32 x).toNat from congrArg BitVec.toNat hi,
    show j.val = (CoreJet.toU32 y).toNat from congrArg BitVec.toNat hj] at datum
  simp (config := { decide := true }) only [execute,jets.catalog.in_group,ei,ep,ej,bind_tc_ok,lift,↓reduceIte,
    JET_OUTPOINT_HASH,JET_NONCE_HASH,JET_ANNEX_HASH,JET_BUILD_TAPLEAF_SIMPLICITY,
    JET_BUILD_TAPTWEAK,JET_CALCULATE_ISSUANCE_ENTROPY,JET_CALCULATE_CONFIDENTIAL_TOKEN,
    JET_TOTAL_FEE,JET_CHECK_LOCK_HEIGHT,
    JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DURATION,JET_TX_LOCK_HEIGHT,JET_TX_IS_FINAL,JET_CURRENT_INDEX,
    JET_LOCK_TIME,JET_TAPLEAF_VERSION,JET_VERSION,JET_OUTPUT_NULL_DATUM,JET_CURRENT_PEGIN]
  exact datum

theorem fee_result (d : jets.catalog.Extension) (h : ElementsRunWf env)
    (x : (Ty.word 8).Sem) (hr : Fits c r 256) (hw : Fits c w 64) (hin : CellsMatch c r.val (encode x)) :
    JetResult c w (execute 435#u32 d c r w env) (ElementsJet.eval (runView env) .totalFee x) := by
  obtain ⟨a,ea,ha⟩ := read_hash_refines hr hin
  obtain ⟨v,ev,hv⟩ := WP.spec_imp_exists (total_fee_refines _ _ a _ h.prepared.capacity h.prepared.table)
  rw [ha] at hv; have out := write64 v hw; rw [hv] at out
  simp (config := { decide := true }) only [execute,jets.catalog.in_group,ea,ev,bind_tc_ok,↓reduceIte,
    JET_OUTPOINT_HASH,JET_NONCE_HASH,JET_ANNEX_HASH,JET_BUILD_TAPLEAF_SIMPLICITY,
    JET_BUILD_TAPTWEAK,JET_CALCULATE_ISSUANCE_ENTROPY,JET_CALCULATE_CONFIDENTIAL_TOKEN,
    JET_TOTAL_FEE]
  exact out

theorem entropy_result (t : (Ty.word 8).Sem) (v : (Ty.word 5).Sem) (b : (Ty.word 8).Sem)
    (hr : Fits c r 544) (hw : Fits c w 256) (hin : CellsMatch c r.val ((encode t ++ encode v) ++ encode b)) :
    JetResult c w (writeTap c w (build_hash 416#u32 c r))
      (ElementsJet.eval (runView env) .calculateIssuanceEntropy ((t,v),b)) := by
  unfold Fits at hr
  obtain ⟨a,ea,ha⟩ := read_hash_refines (by omega) hin.append_left.append_left
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 256#u32) (by change r.val+256 ≤ _; omega)
  change p.val = r.val+256 at vp
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := p) (y := 32#u32) (by change p.val+32 ≤ _; omega)
  change q.val = p.val+32 at vq
  have mid := hin.append_left.append_right; rw [encode_length,Ty.word_bitSize,← show p.val = r.val+2^8 from vp] at mid
  obtain ⟨n,en,hn⟩ := read32 (r := p) (by unfold Fits; omega) mid
  have tail := hin.append_right
  rw [List.length_append,encode_length,encode_length,Ty.word_bitSize,Ty.word_bitSize,show r.val+(2^8+2^5) = q.val by omega] at tail
  obtain ⟨u,eu,hu⟩ := read_hash_refines (r := q) (by unfold Fits; omega) tail
  obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (entropy_refines a n u); rw [ha,hn,hu] at hz
  simp only [writeTap,build_hash,ea,ep,en,eq,eu,ez,bind_tc_ok,ElementsJet.eval,← hz]
  exact write_hash_refines z hw
end

end SimplicityCore.Verification.Elements
