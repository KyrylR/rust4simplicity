/- Bit-exact span copying and unaligned hidden digests. -/
import SimplicityCore.Verification.CodecJetInput
import SimplicityCore.Verification.CodecHash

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

open SimplicityCore.Verification.Sha256
open Simplicity.Merkle

abbrev WriteResult := codec.BitWriter → Bytes →
  RustM (core.result.Result Unit codec.CodecError × codec.BitWriter × Bytes)

def EmitsOk (xs : List Bool) (f : WriteResult) : Prop :=
  ∀ d p, Room d p xs.length →
    ∃ out, f (writer p) d = ok (.Ok (),writer (p+xs.length),out) ∧ Writes d p xs out

variable {d : Bytes} {r s : codec.BitReader} {p k : Nat} {xs ys : List Bool}
  {f : Put} {g : WriteResult}

theorem Emits.thenOk (h : Emits xs f) (hh : EmitsOk ys g) :
    EmitsOk (xs ++ ys) (fun w d => do
      let (w,d) ← f w d
      g w d) := by
  intro d p room
  rw [List.length_append] at room
  unfold Room at room
  obtain ⟨e,he,we⟩ := h d p ⟨by omega,by omega⟩
  obtain ⟨out,ho,wo⟩ := hh e (p+xs.length) (by unfold Room; rw [we.len]; constructor <;> omega)
  refine ⟨out,?_,we.append wo⟩
  dsimp only
  rw [he,bind_tc_ok,List.length_append,← Nat.add_assoc]
  exact ho

theorem Emits.checked (h : Emits xs f) :
    EmitsOk xs (fun w d => do
      let (w,d) ← f w d
      if w.full then ok (.Err .Workspace,w,d) else ok (.Ok (),w,d)) := by
  intro d p room
  obtain ⟨out,he,hw⟩ := h d p room
  refine ⟨out,?_,hw⟩
  dsimp only; rw [he]; rfl

private theorem copy_loop (h : Reads d p xs) (hx : xs.length < 2^32) :
    Emits xs (fun w o => codec.copy_span_loop w o d (u32 xs.length) (reader p)) := by
  induction xs generalizing p with
  | nil =>
    intro out q hq
    refine ⟨out,?_,Writes.nil hq⟩
    dsimp only; rw [codec.copy_span_loop,loop.eq_1]; rfl
  | cons b xs ih =>
    obtain ⟨hb,ht⟩ := Reads.split (xs := [b]) (ys := xs) h
    intro out q room
    have step := (emit_bit b).seq (ih ht (by simp only [List.length_cons] at hx; omega))
    obtain ⟨e,he,hw⟩ := step out q room
    refine ⟨e,?_,hw⟩
    obtain ⟨z,hz,_⟩ := emit_bit b out q (by
      simp only [Room,List.length_cons] at room; exact ⟨by change q+1 ≤ 8*out.length; omega,by change q+1 < 2^64; omega⟩)
    dsimp only at hz he ⊢
    rw [hz,bind_tc_ok] at he
    rw [codec.copy_span_loop,loop.eq_1]
    simp only [List.length_cons,codec.copy_span_loop.body.eq_def d (writer q) out _ (reader p),
      positive32 hx,↓reduceIte,dec32 hx,bind_tc_ok,read_bit hb,Std.uncurry,hz]
    exact he

theorem copy_span_refines {pos width : Std.U32} (h : Reads d pos.val xs) (hx : xs.length = width.val) :
    EmitsOk xs (fun w o => codec.copy_span w o d pos width) := by
  intro out q room
  obtain ⟨e,he,hw⟩ := copy_loop h (hx ▸ width.hBounds) out q room
  have hr := reserve_ok (w := width) (by rw [← hx]; exact h.room : Room d pos.val width.val)
  have hp : UScalar.cast .U64 pos = u64 pos.val := UScalar.eq_of_val_eq
    ((U32.cast_U64_val_eq _).trans (val64 (lt_trans pos.hBounds (by decide))).symm)
  refine ⟨e,?_,hw⟩
  dsimp only at he ⊢
  rw [hx,← eq32 (x := width) rfl] at he
  simp only [codec.copy_span,lift,bind_tc_ok,hp,
    show codec.BitReader.new (u64 pos.val) = ok (reader pos.val) from rfl,hr,Std.uncurry,↓reduceIte,he,hx]
  rfl

def digestBits (a : Digest) := (toBytesList a).flatMap byteToBits

theorem digest_length (a : Digest) : (digestBits a).length = 256 := by
  simp only [digestBits,List.length_flatMap,show (fun x => (byteToBits x).length) = fun _ => 8 from rfl,
    List.map_const',toBytesList_length,List.sum_replicate]
  rfl

theorem emit_digest (a : Digest) :
    EmitsOk (digestBits a) (fun w out => codec.copy_span w out a.to_slice 0#u32 256#u32) := by
  apply copy_span_refines _ (digest_length a)
  refine ⟨?_,fun i hi => ?_⟩
  · rw [digest_length]
    change Room a.to_slice 0 256
    simp only [Room,Array.to_slice,Slice.length,a.property]; constructor <;> decide
  have hh := unpack_get (toBytesList a) i
  change (digestBits a)[i]? = _ at hh
  rw [List.getElem?_eq_getElem hi] at hh
  rw [digest_length] at hi
  have hv : i/8 < a.val.length := by rw [a.property]; change i/8 < 32; omega
  simp only [toBytesList,List.getElem?_map,List.getElem?_eq_getElem hv,Option.map_some,
    Option.some.injEq] at hh
  change bitAt a.to_slice (0+i) = _
  simp only [bitAt,Nat.zero_add,Array.to_slice,Slice.length,hv,↓reduceDIte]
  exact hh.symm

private theorem digest_loop {a b : Digest} (hk : k ≤ 32)
    (run : codec.digest_loop r d a (u32 k) = ok (s,b)) (hs : s.error = .None) :
    r.error = .None ∧ (∀ j, j < 32-k → (toBytesList b)[j]? = (toBytesList a)[j]?) ∧
      ((k = 0 → r.pos.val ≤ 8*d.length) →
      Consumes d r (((toBytesList b).drop (32-k)).flatMap byteToBits) s) := by
  induction k generalizing a r with
  | zero =>
    rw [codec.digest_loop,loop.eq_1] at run
    cases run
    refine ⟨hs,fun _ _ => rfl,fun h => ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [toBytesList_length]; exact le_rfl),List.flatMap_nil]
    exact ⟨hs,⟨⟨h rfl,s.pos.hBounds⟩,by simp⟩,(clean_reader hs).symm⟩
  | succ k ih =>
    let i := UScalar.cast .Usize (u32 (31-k))
    have hv : i.val = 31-k := (U32.cast_Usize_val_eq _).trans (val32 (by omega))
    have hi : i.val < 32 := by omega
    have hb : k+1 < 2^32 := by omega
    have hn : (u32 k).val = k := val32 (by omega)
    have hsub : core.num.U32.wrapping_sub 31#u32 (u32 k) = ok (u32 (31-k)) := by
      rw [sub32 (show (u32 k).val ≤ 31 by omega),hn]; rfl
    obtain ⟨⟨x,t⟩,hx,_⟩ := WP.spec_imp_exists (BitReader.bits_total r d 8#u32)
    rw [codec.digest_loop,loop.eq_1] at run
    have lt : i < 32#usize := hi
    have up := array_update_eq a i (UScalar.cast .U8 x) hi
    unfold i at lt up
    simp only [codec.digest_loop.body.eq_def d r a (u32 (k+1)),positive32 hb,↓reduceIte,dec32 hb,
      bind_tc_ok,hsub,lift,lt,hx,Std.uncurry,up] at run
    obtain ⟨ht,hpre,hh⟩ := ih (by omega) run
    obtain ⟨hu,hc⟩ := bits_consumed hx ht (by intro h; contradiction)
    have he : byteToBits (UScalar.cast .U8 x).bv = field x.val 8 := by
      change x.val < 256 at hu
      have h : ∀ v : Fin 256, byteToBits (UScalar.cast .U8 (u32 v.val)).bv = field v.val 8 := by decide +kernel
      have h' := h ⟨_,hu⟩
      dsimp only at h'
      rwa [← eq32 (x := x) rfl] at h'
    refine ⟨hc.clean,fun j hj => ?_,fun _ => ?_⟩
    · rw [hpre j (by omega),toBytesList_set,List.getElem?_set,if_neg (show i.val ≠ j by omega)]
    · have hget := hpre (31-k) (by omega)
      have hj : 31-k < (toBytesList b).length := by rw [toBytesList_length]; change 31-k < 32; omega
      rw [toBytesList_set,List.getElem?_set,if_pos hv,if_pos (by rw [toBytesList_length]; exact hi),
        List.getElem?_eq_getElem hj,Option.some.injEq] at hget
      rw [show 32-(k+1) = 31-k by omega,List.drop_eq_getElem_cons hj,hget,List.flatMap_cons,he,
        show 31-k+1 = 32-k by omega]
      exact hc.append (hh (fun _ => hc.pos.trans_le hc.reads.room.1))

theorem digest_consumed {a : Digest} (he : codec.digest r d = ok (.Ok a,s)) :
    Consumes d r (digestBits a) s := by
  obtain ⟨⟨t,b⟩,hl,he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  split at he <;> cases he
  exact (digest_loop (k := 32) le_rfl hl (by assumption)).2.2 (by intro h; contradiction)

end SimplicityCore.Verification.Codec
