import SimplicityCore.Verification.JetsTx

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Jets
open Simplicity Simplicity.Tx
open Simplicity.BitMachine (encode encode_length Cell)
open simplicity_core jets.tx jets.ctx8

namespace SimplicityCore.Verification.Tx

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

abbrev Cells := Slice Std.U8
abbrev Action := RustM (core.result.Result Unit jets.JetError × Cells)
abbrev Fits (c : Cells) (p : Std.U32) (n : Nat) := p.val+n ≤ min (8*c.length) U32.max
abbrev Fills {A : Ty} (c : Cells) (w : Std.U32) (act : Action) (x : A.Sem) :=
  Writes c w act A.bitSize (encode x)

variable {c : Cells} {r w : Std.U32}

theorem read_hash_refines {x : (Ty.word 8).Sem} (hr : Fits c r 256)
    (hin : CellsMatch c r.val (encode x)) :
    ∃ a, read_hash c r = ok (.Ok a) ∧ bytesToHash256 a = CoreJet.toHash256 x := by
  obtain ⟨t,et,ht⟩ := read_u32s_8_of_match hr hin
  obtain ⟨a,ea,ha⟩ := state_to_bytes_refines t
  exact ⟨a,by simp only [read_hash,et,ea,bind_tc_ok],(bytesToHash256_of_toBytesList ha).trans ht⟩

theorem write_hash_refines (x : Hash) (hw : Fits c w 256) :
    Fills c w (write_hash c w x) (CoreJet.ofHash256 (bytesToHash256 x)) := by
  obtain ⟨t,et,ht⟩ := bytes_state x
  rw [write_hash,et,bind_tc_ok,← ht]; exact write_u32s_8_of_arr t hw

theorem write32 (x : Std.U32) (hw : Fits c w 32) :
    Fills c w (jets.write_u32 c w x) (CoreJet.ofU32 x.bv) := by
  obtain ⟨_,d,he,h⟩ := write_u32_refines c w x
  rw [if_pos hw] at h
  obtain ⟨rfl,hl,hb,hp⟩ := h
  exact ⟨d,he,hl,(cellsMatch_word_iff d w.val 5 x.bv).mpr hb,hp⟩

theorem write64 (x : Std.U64) (hw : Fits c w 64) :
    Fills c w (jets.word.write_uint c w 64#u32 x) (BitWidth.w64.write x.bv) := by
  have h := write_uint_refines .w64 x hw
  rw [show x.bv.setWidth BitWidth.w64.bits = x.bv from BitVec.setWidth_eq ..] at h
  exact h

theorem writeBool (b : Bool) (hw : Fits c w 1) :
    Fills c w (jets.write_bit c w (UScalar.cast_fromBool .U8 b)) (CoreJet.ofBit b) := by
  cases b <;> exact write_bit_of_bool _ hw

theorem write_none {B : Ty} (hw : Fits c w (1+B.bitSize)) :
    Fills c w (jets.write_bit c w 0#u8) (A := opt B) (.inl ()) := by
  obtain ⟨d,he,hl,hb,hp⟩ := write_bit_of_bool (w := w) (cells := c) false
    (by unfold Fits at hw; omega)
  refine ⟨d,he,hl,?_,fun i hi => hp _ (by simp only [Ty.bitSize] at hi; omega)⟩
  simp only [encode,Ty.padL,Ty.bitSize,Nat.zero_max,Nat.sub_zero,List.append_nil]
  exact CellsMatch.append (cs₁ := [some false]) hb (.replicate_none _ _ _)

theorem write_some {B : Ty} (b : B.Sem) (hw : Fits c w (1+B.bitSize)) :
    ∃ d p, jets.write_bit c w 1#u8 = ok (.Ok (),d) ∧ core.num.U32.wrapping_add w 1#u32 = ok p ∧
      Fits d p B.bitSize ∧ ∀ act, Fills d p act b → Fills c w act (A := opt B) (.inr b) := by
  unfold Fits at hw
  obtain ⟨d,he,hl,hb,hp⟩ := write_bit_of_bool (w := w) (cells := c) true (by omega)
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := w) (y := 1#u32)
    (by change w.val+1 ≤ _; omega)
  change p.val = w.val+1 at vp
  refine ⟨d,p,he,ep,by unfold Fits; omega,?_⟩
  rintro act ⟨e,ee,le,be,pe⟩
  refine ⟨e,ee,le.trans hl,?_,fun i hi => ?_⟩
  · simp only [encode,Ty.padR,Ty.bitSize,Nat.zero_max,Nat.sub_self,List.replicate_zero,
      List.cons_append,List.nil_append]
    change CellsMatch d w.val [some true] at hb
    exact CellsMatch.append (hb.congr_range (fun i hi => pe _ (by simp at hi; omega))) (by
      rw [vp] at be; exact be)
  · simp only [Ty.bitSize] at hi
    rw [pe _ (by omega),hp _ (by omega)]

theorem write_opt_refines (a : OptHash) (hw : Fits c w 257) :
    Fills c w (write_opt c w a) (optional CoreJet.ofHash256 (optHash a)) := by
  rcases a with ⟨_|_,x⟩
  · obtain ⟨d,he,h⟩ := write_none (B := .word 8) hw
    refine ⟨d,?_,h⟩
    simp only [write_opt,lift,bind_tc_ok,show UScalar.cast_fromBool .U8 false = 0#u8 from rfl,
      he,uncurry,Bool.false_eq_true,↓reduceIte]
  · obtain ⟨d,p,he,ep,hp,next⟩ := write_some (CoreJet.ofHash256 (bytesToHash256 x)) hw
    simp only [write_opt,lift,bind_tc_ok,show UScalar.cast_fromBool .U8 true = 1#u8 from rfl,
      he,uncurry,↓reduceIte,ep]
    exact next _ (write_hash_refines x hp)


theorem write_outpoint (x : BaseInputView) (hw : Fits c w 288) :
    Fills c w (do
      let (res,d) ← write_hash c w x.prev_txid
      match res with
      | .Ok _ => do
        let p ← core.num.U32.wrapping_add w 256#u32
        jets.write_u32 d p x.vout
      | .Err _ => ok (res,d)) (outpoint (baseInput x)) := by
  unfold Fits at hw
  obtain ⟨d,ed,ld,bd,pd⟩ := write_hash_refines (c := c) (w := w) x.prev_txid (by unfold Fits; omega)
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := w) (y := 256#u32) (by change w.val+256 ≤ _; omega)
  change p.val = w.val+256 at vp
  obtain ⟨e,ee,le,be,pe⟩ := write32 (c := d) (w := p) x.vout (by unfold Fits; omega)
  refine ⟨e,by simp only [ed,ep,ee,bind_tc_ok,uncurry],le.trans ld,?_,fun i hi => ?_⟩
  · refine CellsMatch.append (bd.congr_range (fun i hi => pe _ ?_)) ?_
    · rw [encode_length,Ty.word_bitSize] at hi; omega
    · rw [encode_length,Ty.word_bitSize,← show p.val = w.val + 2^8 from vp]; exact be
  · change i < w.val ∨ w.val + 288 ≤ i at hi
    change ∀ k, k < w.val ∨ w.val+256 ≤ k → _ at pd
    change ∀ k, k < p.val ∨ p.val+32 ≤ k → _ at pe
    rw [pe _ (by omega),pd _ (by omega)]

/-- Indexed rows use a tag followed by the payload, or a single absent tag.
The row can be fetched on either side of the tag write. -/
theorem write_indexed {α β : Type} {B : Ty} (rows : Slice α) (view : α → β)
    (f : β → B.Sem) (i : Std.Usize) (act : Action) (hw : Fits c w (1+B.bitSize))
    (miss : rows.length ≤ i.val → act = jets.write_bit c w 0#u8)
    (hit : ∀ (h : i.val < rows.length) d p, jets.write_bit c w 1#u8 = ok (.Ok (),d) →
      core.num.U32.wrapping_add w 1#u32 = ok p → Fits d p B.bitSize →
      Fills d p act (f (view rows.val[i.val]))) :
    Fills c w act (optional f ((rows.val.map view)[i.val]?)) := by
  rw [List.getElem?_map]
  by_cases h : i.val < rows.length
  · rw [List.getElem?_eq_getElem h]
    obtain ⟨d,p,ed,ep,hp,next⟩ := write_some (f (view rows.val[i.val])) hw
    exact next _ (hit h d p ed ep hp)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h),miss (Nat.le_of_not_lt h)]
    exact write_none hw

theorem start {s : Ctx8State} {ctx : Sha256Ctx8} (h : Matches ctx s) : Rep s ctx :=
  ⟨h.valid.1,h.hash,h.count.trans (Nat.mod_eq_of_lt (by have := h.valid.2; omega)).symm,h.block⟩

private theorem publish_state {s : Ctx8State} {ctx : Sha256Ctx8} (h : Rep s ctx)
    (hc : ctx.bytes.val = s.bytes) (hw : Fits c w 830) :
    JetResult c w (publish_ctx8 c w ctx)
      (if s.bytes < 2^61 then some (ctx8Encode s) else none) := by
  have hs : (1#u64 <<< 61#i32) = ok (2305843009213693952#u64) := rfl
  simp only [publish_ctx8,hs,
    bind_tc_ok,ge_iff_le,UScalar.le_equiv,hc]
  rw [show (2305843009213693952#u64).val = 2^61 by rfl]
  by_cases big : 2^61 ≤ s.bytes
  · rw [if_pos big,if_neg (not_lt.mpr big)]; rfl
  · rw [if_neg big,if_pos (Nat.lt_of_not_ge big)]
    exact write_ctx8_refines (ctx := ctx) (s := s)
      ⟨⟨h.off,Nat.lt_of_not_ge big⟩,h.hash,hc,h.block⟩ hw

theorem publish {s : Ctx8State} {ctx : Sha256Ctx8} (hs : s.Valid)
    {xs : Ctx8.Bytes} (hx : xs.length ≤ 69) (h : Rep (ctx8AppendBytes s xs) ctx)
    (hw : Fits c w 830) :
    JetResult c w (publish_ctx8 c w ctx) ((ctx8Add s xs).map ctx8Encode) := by
  have hb := hs.2
  have hc : ctx.bytes.val = (ctx8AppendBytes s xs).bytes :=
    h.count.trans (Nat.mod_eq_of_lt (by rw [ctx8AppendBytes,Ctx8State.fold_bytes]; omega))
  have hp := publish_state h hc hw
  rw [ctx8AppendBytes,Ctx8State.fold_bytes] at hp
  unfold ctx8Add
  split <;> rename_i hg <;> simp only [hg,↓reduceIte] at hp <;> exact hp

theorem read32 {v : (Ty.word 5).Sem} (hr : Fits c r 32)
    (bits : CellsMatch c r.val (encode v)) :
    ∃ n, jets.read_u32 c r = ok (.Ok n) ∧ n.bv = CoreJet.toU32 v := by
  obtain ⟨_,ev,hv⟩ := read_u32_refines c r
  rw [if_pos hr] at hv
  obtain ⟨n,rfl,hn⟩ := hv
  have vn : n.bv = CoreJet.toU32 v := by
    have m := (cellsMatch_word_iff c r.val 5 (CoreJet.toU32 v)).mp (by
      rwa [CoreJet.toU32,(Ty.wordEquiv _).left_inv])
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change k < 32 at hk
    have g := (hn (31-k) (by omega)).trans (m (31-k) (by omega))
    change n.bv.getLsbD (31-(31-k)) = (CoreJet.toU32 v).getLsbD (31-(31-k)) at g
    rwa [show 31-(31-k) = k by omega] at g
  exact ⟨n,ev,vn⟩

theorem outpoint_hash_refines (x : ctx8Ty.Sem) (a : (Ty.word 8).Sem) (v : (Ty.word 5).Sem)
    (hr : Fits c r 1118) (hw : Fits c w 830)
    (hin : CellsMatch c r.val (encode x ++ (encode a ++ encode v))) :
    JetResult c w (outpoint_hash c r w) (outpointHash x (CoreJet.toHash256 a) (CoreJet.toU32 v)) := by
  unfold Fits at hr
  have h := read_ctx8_refines x (by omega) hin.append_left
  unfold outpoint_hash outpointHash extend
  cases e : ctx8Decode x <;> rw [e] at h
  · rw [h,bind_tc_ok]; rfl
  obtain ⟨ctx,ec,hc⟩ := h
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 830#u32) (by change r.val+830 ≤ _; omega)
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := r) (y := 1086#u32) (by change r.val+1086 ≤ _; omega)
  change p.val = r.val+830 at vp
  change q.val = r.val+1086 at vq
  have tail := hin.append_right
  rw [encode_length,ctx8Ty_bitSize,← vp] at tail
  obtain ⟨d,ed,hd⟩ := read_hash_refines (r := p) (by unfold Fits; omega) tail.append_left
  have bits := tail.append_right
  rw [encode_length,Ty.word_bitSize,show p.val+2^8 = q.val by omega] at bits
  obtain ⟨n,ev,vn⟩ := read32 (r := q) (by unfold Fits; omega) bits
  obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_outpoint_refines (start hc) d n)
  rw [hd,vn] at hz
  simp only [ec,ep,ed,eq,ev,ez,bind_tc_ok,Option.bind_some]
  exact publish hc.valid (by rw [outpointBytes,List.length_append,Hash256.toBytes_length]; change 32 + 4 ≤ 69; decide) hz hw

theorem annex_hash_refines (x : ctx8Ty.Sem) (a : (opt (.word 8)).Sem)
    (hr : Fits c r 1087) (hw : Fits c w 830)
    (hin : CellsMatch c r.val (encode x ++ encode a)) :
    JetResult c w (annex_hash c r w) (annexHash x (readOptHash a)) := by
  unfold Fits at hr
  have h := read_ctx8_refines x (by omega) hin.append_left
  unfold annex_hash annexHash extend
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
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_opt_refines (start hc)
      ⟨false,Array.repeat 32#usize 0#u8⟩)
    simp only [tag,Bool.false_eq_true,↓reduceIte,show (0#u8 != 0#u8) = false by decide,ez,bind_tc_ok]
    exact publish hc.valid (by change 1 ≤ 69; decide) hz hw
  | inr a =>
    change CellsMatch c p.val ([some true] ++ encode a) at tail
    have tag : bitAt c p.val = true := tail 0 (by simp) true rfl
    obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := r) (y := 831#u32) (by change r.val+831 ≤ _; omega)
    change q.val = r.val+831 at vq
    have bits := tail.append_right
    rw [show p.val + [some true].length = q.val by simp; omega] at bits
    obtain ⟨d,ed,hd⟩ := read_hash_refines (r := q) (by unfold Fits; omega) bits
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_opt_refines (start hc) ⟨true,d⟩)
    simp only [tag,↓reduceIte,show (1#u8 != 0#u8) = true by decide,eq,ed,ez,bind_tc_ok,
      readOptHash,← hd]
    exact publish hc.valid (by change 33 ≤ 69; decide) hz hw

theorem lock (x : Option Unit) :
    JetResult (B := .unit) c w (ok (lockResult x,c)) x := by
  cases x
  · rfl
  · exact ⟨c,rfl,rfl,(fun i hi => by cases hi) ,fun _ _ => rfl⟩

theorem narrow (v : BitWidth) (x : v.Vec) :
    (UScalar.cast .U32 (widen x)).bv = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_toNat,UScalar.cast_val_eq,widen_val]; exact (BitVec.toNat_setWidth _ _).symm

theorem write_small (v : BitWidth) {t : UScalarTy} (x : UScalar t)
    (h : v.bits ≤ 64) (hw : Fits c w v.bits) :
    Fills c w (jets.word.write_uint c w (width v) (UScalar.cast .U64 x))
      (v.write (x.bv.setWidth v.bits)) := by
  have e : (UScalar.cast .U64 x).bv.setWidth v.bits = x.bv.setWidth v.bits := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,UScalar.bv_toNat,UScalar.cast_val_eq]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)
  have g := write_uint_refines v (UScalar.cast .U64 x) hw
  rw [e] at g; cases v <;> exact g

theorem write_count {α} (s : Slice α) (hw : Fits c w 32) :
    Fills c w (jets.write_u32 c w (UScalar.cast .U32 s.len))
      (CoreJet.ofU32 (BitVec.ofNat 32 s.length)) := by
  have e : (UScalar.cast .U32 s.len).bv = BitVec.ofNat 32 s.length := by
    apply BitVec.eq_of_toNat_eq
    rw [UScalar.bv_toNat,UScalar.cast_val_eq,Slice.len_val]; exact (BitVec.toNat_ofNat _ _).symm
  rw [← e]; exact write32 _ hw

theorem index_val (v : BitWidth) (x : v.Vec) (hv : v.bits ≤ 32) :
    (UScalar.cast .Usize (widen x)).val = x.toNat := by
  rw [UScalar.cast_val_eq,widen_val]
  apply Nat.mod_eq_of_lt
  have := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (n := 2) (by decide) hv)
  cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]; omega

theorem read_pair {x y : (Ty.word 8).Sem} (hr : Fits c r 512)
    (hin : CellsMatch c r.val (encode x ++ encode y)) :
    ∃ a b p, jets.tx.read_hash c r = ok (.Ok a) ∧
      core.num.U32.wrapping_add r 256#u32 = ok p ∧ jets.tx.read_hash c p = ok (.Ok b) ∧
      bytesToHash256 a = CoreJet.toHash256 x ∧ bytesToHash256 b = CoreJet.toHash256 y := by
  unfold Fits at hr
  obtain ⟨a,ea,ha⟩ := read_hash_refines (by omega) hin.append_left
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 256#u32) (by change r.val+256 ≤ _; omega)
  have tail := hin.append_right
  rw [encode_length,Ty.word_bitSize,← show p.val = r.val + 2^8 from vp] at tail
  change p.val = r.val+256 at vp
  obtain ⟨b,eb,hb⟩ := read_hash_refines (r := p) (by unfold Fits; omega) tail
  exact ⟨a,b,p,ea,ep,eb,ha,hb⟩

theorem hashed {x : Simplicity.Hash256} {a : RustM Hash}
    (h : a ⦃ fun z => bytesToHash256 z = x ⦄) (hw : Fits c w 256) :
    Fills c w (do
      let z ← a
      jets.tx.write_hash c w z) (CoreJet.ofHash256 x) := by
  obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists h
  rw [ez,bind_tc_ok,← hz]; exact write_hash_refines _ hw

def withWord (c : Cells) (r n : Std.U32) (k : Std.U64 → Action) : Action := do
  let res ← jets.word.read_uint c r n
  match res with
  | .Ok a => k a
  | .Err e => ok (.Err e,c)

theorem withWord_eq (v : BitWidth) (x : v.word.Sem) {n : Std.U32}
    (hd : n.val = v.bits) (hr : Fits c r v.bits) (hin : CellsMatch c r.val (encode x))
    (k : Std.U64 → Action) :
    withWord c r n k = k (widen (v.read x)) := by
  rw [withWord,show n = width v from UScalar.eq_of_val_eq hd,read_uint_refines v x hr hin,bind_tc_ok]

def writeTap (c : Cells) (w : Std.U32)
    (a : RustM (core.result.Result Hash jets.JetError)) : Action := do
  let res ← a
  match res with
  | .Ok z => jets.tx.write_hash c w z
  | .Err e => ok (.Err e,c)

end SimplicityCore.Verification.Tx
