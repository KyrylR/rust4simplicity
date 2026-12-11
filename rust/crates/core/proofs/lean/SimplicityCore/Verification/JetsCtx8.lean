/- Streaming SHA-256. A local context owns its partial block until the entire
input has been consumed, so failures and overlapping frames need no special case. -/
import SimplicityCore.Verification.JetsCodec

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open Simplicity (Ty CoreJet Ctx8State Ctx8AddSize byteWord bufferTy ctx8Ty buffer511Ty
  ctx8Encode ctx8Decode ctx8Add ctx8Finalize)
open Simplicity.Ctx8
open Simplicity.BitMachine (Cell encode encode_length)

namespace SimplicityCore.Verification.Jets

open simplicity_core jets.ctx8 jets.catalog

def addSize (size : Ctx8AddSize) : Std.U32 := UScalar.ofNat (2^size.ctorIdx) (by cases size <;> decide)

variable {cells : Slice Std.U8} {r w : Std.U32} {ctx : Sha256Ctx8} {s : Ctx8State}

private def byteCells (xs : Bytes) := xs.flatMap fun x => encode ((Ty.wordEquiv 3).invFun x)

private theorem byteCells_length (xs : Bytes) : (byteCells xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [byteCells, List.flatMap_cons, List.length_append, encode_length, Ty.word_bitSize]
    unfold byteCells at ih
    rw [ih, List.length_cons]; omega

private theorem encode_word (k : Nat) (x : (byteWord k).Sem) :
    encode x = byteCells (wordBytes k x) := by
  induction k with
  | zero => simp only [wordBytes, byteCells, List.flatMap_singleton, (Ty.wordEquiv 3).left_inv]
  | succ k ih =>
    rcases x with ⟨l, r⟩
    change encode l ++ encode r = _
    rw [wordBytes, ih, ih, byteCells, byteCells, byteCells, List.flatMap_append]

-- Cell encodings for the loop inductions. An absent chunk consumes its entire width.
private def chunkCells (k : Nat) (xs : Bytes) : List Cell :=
  if 2^k ≤ xs.length then [some true] ++ byteCells (xs.take (2^k))
  else [some false] ++ List.replicate (8 * 2^k) none

private def bufferCells : Nat → Bytes → List Cell
  | 0, _ => []
  | k + 1, xs => chunkCells k xs ++ bufferCells k (remaining k xs)

private theorem encode_chunk (k : Nat) (xs : Bytes) :
    encode (bytesChunk k xs) = chunkCells k xs := by
  unfold bytesChunk chunkCells
  split
  · rw [encode, encode_word, wordBytes_bytesWord _ _ (by simp; omega)]
    simp [Ty.padR]
  · simp [encode, Ty.padL, byteWord, Ty.word_bitSize, Nat.pow_add]

private theorem encode_buffer (k : Nat) (xs : Bytes) :
    encode (bytesBuffer k xs) = bufferCells (k+1) xs := by
  induction k generalizing xs with
  | zero => rw [bufferCells, bufferCells, List.append_nil]; exact encode_chunk 0 xs
  | succ k ih =>
    change encode (bytesChunk (k+1) xs) ++ encode (bytesBuffer k (remaining (k+1) xs)) = _
    rw [encode_chunk, ih]; rfl

private theorem read_byte (x : BitVec 8)
    (hr : r.val + 8 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode ((Ty.wordEquiv 3).invFun x))) :
    ∃ v, jets.read_be cells r 8#u32 = ok (core.result.Result.Ok v) ∧
      (UScalar.cast .U8 v).bv = x := by
  obtain ⟨_, he, hs⟩ := read_be_refines cells r 8#u32 (by decide)
  rw [show (8#u32).val = 8 by rfl, if_pos hr] at hs
  obtain ⟨v, rfl, hv⟩ := hs
  refine ⟨v, he, ?_⟩
  have hh := (cellsMatch_word_iff cells r.val 3 x).mp hin
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change (v.bv.setWidth 8).getLsbD j = _
  change j < 8 at hj
  rw [BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and, hv j (by omega), if_pos hj]
  have h := hh (7-j) (by omega)
  change bitAt cells (r.val + (7-j)) = x.getLsbD (7-(7-j)) at h
  rw [show 7-(7-j) = j by omega, show r.val + (7-j) = r.val + 8 - 1 - j by omega] at h
  exact h

-- The extracted block is always zero beyond the pending suffix.
private structure Matches (ctx : Sha256Ctx8) (s : Ctx8State) : Prop where
  valid : s.Valid
  hash : toHash256 ctx.h = s.h
  count : ctx.bytes.val = s.bytes
  block : toBytesList ctx.block = s.pending ++ List.replicate (64 - s.pending.length) 0#8

private theorem add_step (x : BitVec 8) (n : Std.U32) (hn : 0 < n.val)
    (hm : Matches ctx s) (hlt : s.bytes + 1 < 2^61)
    (hr : r.val + 8 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode ((Ty.wordEquiv 3).invFun x))) :
    ∃ h b len p j, add_n_loop.body cells ctx.h ctx.block ctx.bytes r n =
      ok (ControlFlow.cont (h, b, len, p, j)) ∧ Matches ⟨h, b, len⟩ (s.push x) ∧
      p.val = r.val + 8 ∧ j.val = n.val - 1 := by
  obtain ⟨v, hv, hx⟩ := read_byte x hr hin
  obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := r) (y := 8#u32) (le_min_iff.mp hr).2
  obtain ⟨j, hj, hj'⟩ := u32_sub_ok (x := n) (y := 1#u32) hn
  have ht := hm.valid.1
  have hc : (ctx.bytes.bv + (1#u64).bv).toNat = s.bytes + 1 := by
    rw [BitVec.toNat_add, UScalar.bv_toNat, hm.count]
    exact Nat.mod_eq_of_lt (by change s.bytes + 1 < 2^64; omega)
  obtain ⟨off, hoff, he⟩ := WP.spec_imp_exists (block_index ctx.bytes)
  rw [hm.count, ← ht] at he
  obtain ⟨⟨_, back⟩, hi, hb⟩ := WP.spec_imp_exists
    (show Array.index_mut_usize ctx.block off ⦃ fun (_, back) => back = ctx.block.set off ⦄ from by
      unfold Array.index_mut_usize; step)
  dsimp only at hb; subst back
  unfold add_n_loop.body
  simp only [if_pos (show n > 0#u32 from hn), hv, bind_tc_ok, show lift (UScalar.cast .U8 v) = ok _ from rfl]
  rw [← bind_assoc, hoff, bind_tc_ok, hi, bind_tc_ok]
  simp only [uncurry, u64_wrap_add, hp, hj, bind_tc_ok]
  have hfill : toBytesList (ctx.block.set off (UScalar.cast .U8 v)) =
      (s.pending ++ [x]) ++ List.replicate (63 - s.pending.length) 0#8 := by
    change U8.bv (UScalar.cast .U8 v) = x at hx
    rw [toBytesList_set, hm.block, he, hx, fill_byte _ _ (by omega)]
  by_cases hf : off = 63#usize
  · have h63 : s.pending.length = 63 := he.symm.trans (congrArg UScalar.val hf)
    obtain ⟨out, ho, ho'⟩ := compress_refines ctx.h (ctx.block.set off (UScalar.cast .U8 v))
    simp only [if_pos hf, ho, bind_tc_ok, uncurry, Ctx8State.push, if_pos h63]
    refine ⟨_, _, _, _, _, rfl, ⟨⟨?_, hlt⟩, ?_, hc, ?_⟩, hp', hj'⟩
    · change 0 = (s.bytes + 1) % 64; omega
    · simp only [ho', hm.hash, hfill, h63, Nat.sub_self, List.replicate_zero, List.append_nil]
    · rw [toBytesList_repeat]; rfl
  · have h63 : s.pending.length ≠ 63 := fun h => hf (UScalar.eq_of_val_eq (he.trans h))
    simp only [if_neg hf, bind_tc_ok, uncurry, Ctx8State.push, if_neg h63]
    refine ⟨_, _, _, _, _, rfl, ⟨⟨?_, hlt⟩, hm.hash, hc, ?_⟩, hp', hj'⟩
    · simp; omega
    · simpa using hfill

private theorem add_loop (xs : Bytes) (n : Std.U32) (hn : n.val = xs.length)
    (hm : Matches ctx s) (hlt : s.bytes + xs.length < 2^61)
    (hr : r.val + 8 * xs.length ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (byteCells xs)) :
    ∃ h b len, add_n_loop ctx.h ctx.block ctx.bytes cells r n =
      ok (core.result.Result.Ok (), h, b, len) ∧ Matches ⟨h, b, len⟩ (xs.foldl Ctx8State.push s) := by
  induction xs generalizing n r ctx s with
  | nil =>
    have hz : n = 0#u32 := UScalar.eq_of_val_eq hn
    unfold add_n_loop
    rw [loop.eq_def, hz]
    exact ⟨_, _, _, rfl, hm⟩
  | cons x xs ih =>
    rw [List.length_cons] at hn hlt hr
    rw [byteCells, List.flatMap_cons] at hin
    obtain ⟨h, b, len, p, j, he, hm', hp, hj⟩ :=
      add_step x n (by omega) hm (by omega) (by omega) hin.append_left
    have ht := hin.append_right
    rw [encode_length] at ht
    change CellsMatch cells (r.val + 8) (byteCells xs) at ht
    rw [← hp] at ht
    unfold add_n_loop
    rw [loop.eq_def]
    simp only [he, List.foldl_cons]
    exact ih (ctx := ⟨h, b, len⟩) j (by omega) hm'
      (by unfold Ctx8State.push; split <;> simp <;> omega) (by omega) ht

private abbrev AddRun := RustM (core.result.Result Unit jets.JetError × Sha256Ctx8)

private def Adds (act : AddRun) : Option Ctx8State → Prop
  | none => ∃ c, act = ok (core.result.Result.Err jets.JetError.Failed, c)
  | some t => ∃ c, act = ok (core.result.Result.Ok (), c) ∧ Matches c t

private theorem add_n_refines (xs : Bytes) (n : Std.U32) (hn : n.val = xs.length)
    (hm : Matches ctx s) (hr : r.val + 8 * xs.length ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (byteCells xs)) :
    Adds (add_n ctx cells r n) (ctx8Add s xs) := by
  let len : Std.U64 := ⟨ctx.bytes.bv + (UScalar.cast .U64 n).bv⟩
  have hv : len.val = s.bytes + xs.length := by
    have := hm.valid.2
    change (ctx.bytes.bv + (UScalar.cast .U64 n).bv).toNat = _
    rw [BitVec.toNat_add, UScalar.bv_toNat, UScalar.bv_toNat,
      UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide), hm.count, hn]
    apply Nat.mod_eq_of_lt
    have h := u32_val_le_max n
    rw [u32_max_eq] at h
    change _ < 2^64; omega
  have hs : (1#u64 <<< 61#i32) = ok (2305843009213693952#u64) := rfl
  simp only [add_n, lift, u64_wrap_add, hs, bind_tc_ok, ctx8Add]
  split
  · rename_i hg
    have h : 2^61 ≤ len.val := hg
    rw [if_neg (by omega : ¬ s.bytes + xs.length < 2^61)]
    exact ⟨ctx, rfl⟩
  · rename_i hg
    have h : len.val < 2^61 := Nat.lt_of_not_ge hg
    rw [if_pos (by omega : s.bytes + xs.length < 2^61)]
    obtain ⟨a, b, c, he, hm'⟩ := add_loop xs n hn hm (by omega) hr hin
    simp only [he, bind_tc_ok, uncurry]
    exact ⟨_, rfl, hm'⟩

private def chunkSize : Nat → Nat
  | 0 => 0
  | k+1 => 2^k

private def bufferBits : Nat → Nat
  | 0 => 0
  | k+1 => 1 + 8 * 2^k + bufferBits k

private theorem advance (k : Nat) (p n : Std.U32) (hn : n.val = 2^k)
    (h : p.val + 8 * 2^k ≤ U32.max) :
    ∃ width q half, (n <<< 3#u32) = ok width ∧
      core.num.U32.wrapping_add p width = ok q ∧ (n / 2#u32) = ok half ∧
      q.val = p.val + 8 * 2^k ∧ half.val = chunkSize k := by
  let width : Std.U32 := ⟨n.bv.shiftLeft 3⟩
  have hw : width.val = 8 * 2^k := by
    change (n.bv <<< 3).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalar.bv_toNat, hn, Nat.mul_comm]
    rw [u32_max_eq] at h
    exact Nat.mod_eq_of_lt (by change 8 * 2^k < 2^32; omega)
  obtain ⟨q, hq, hq'⟩ := wrapping_add_no_wrap (x := p) (y := width) (by omega)
  obtain ⟨half, hd, hd'⟩ := u32_div_ok n (y := 2#u32) (by decide)
  refine ⟨width, q, half, rfl, hq, hd, by omega, ?_⟩
  change half.val = n.val / 2 at hd'
  rw [hd', hn]
  cases k with
  | zero => rfl
  | succ k => rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]; rfl

private theorem add_buffer_refines (k : Nat) (xs : Bytes) (hx : xs.length < 2^k)
    (n : Std.U32) (hn : n.val = chunkSize k) (hm : Matches ctx s)
    (hr : r.val + bufferBits k ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (bufferCells k xs)) :
    Adds (add_buffer ctx cells r n) (ctx8Add s xs) := by
  induction k generalizing xs ctx s r n with
  | zero =>
    have hz : n = 0#u32 := UScalar.eq_of_val_eq hn
    have hx' : xs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hx', ctx8Add, if_pos (show s.bytes + [].length < 2^61 from hm.valid.2)]
    unfold add_buffer add_buffer_loop
    rw [loop.eq_def, hz]
    exact ⟨ctx, rfl, hm⟩
  | succ k ih =>
    rw [bufferBits] at hr
    rw [bufferCells] at hin
    change n.val = 2^k at hn
    have hn' : n > 0#u32 := show 0 < n.val from hn.symm ▸ Nat.two_pow_pos k
    obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32)
      (by change r.val + 1 ≤ U32.max; omega)
    change p.val = r.val + 1 at hp'
    obtain ⟨width, q, half, hw, hq, hd, hq', hd'⟩ := advance k p n hn (by omega)
    have hc := hin.append_left
    have ht := hin.append_right
    have hlen : (chunkCells k xs).length = 1 + 8 * 2^k := by
      unfold chunkCells
      split <;> simp only [List.length_append, List.length_singleton, byteCells_length,
        List.length_take, List.length_replicate]
      omega
    rw [hlen, ← Nat.add_assoc, ← hp', ← hq'] at ht
    have hi := fun {c t} (m : Matches c t) =>
      ih (remaining k xs) (by rw [remaining_length _ _ hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
        half hd' m (by omega) ht
    unfold add_buffer add_buffer_loop
    rw [loop.eq_def]
    dsimp only
    rw [add_buffer_loop.body]
    simp only [if_pos hn', read_bit_refines,
      if_pos (by omega : r.val < 8 * cells.length), hp, hw, hq, hd, bind_tc_ok]
    unfold chunkCells at hc
    split at hc
    · rename_i h
      have hbit := hc 0 (by simp) true rfl
      have hm' := hc.append_right
      rw [List.length_singleton, ← hp'] at hm'
      have ha := add_n_refines (xs.take (2^k)) n (by simp; omega) hm
        (by rw [List.length_take]; omega) hm'
      have he := Simplicity.ctx8Add_append s (xs.take (2^k)) (xs.drop (2^k))
      rw [List.take_append_drop] at he
      rw [he]
      simp only [remaining, if_pos h] at hi
      cases ht' : ctx8Add s (xs.take (2^k)) with
      | none =>
        rw [ht'] at ha
        obtain ⟨_, he⟩ := ha
        simp only [Nat.add_zero] at hbit
        simp only [hbit, he, bind_tc_ok, uncurry]
        exact ⟨_, rfl⟩
      | some t =>
        rw [ht'] at ha
        obtain ⟨_, he, m⟩ := ha
        simp only [Nat.add_zero] at hbit
        simp only [hbit, he, bind_tc_ok, uncurry]
        exact hi m
    · rename_i h
      have hbit := hc 0 (by simp) false rfl
      simp only [Nat.add_zero] at hbit
      simp only [remaining, if_neg h] at hi
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, show ((0#u8 : Std.U8) != 0#u8) = false by decide]
      exact hi hm

private theorem read_ctx8_refines (x : ctx8Ty.Sem)
    (hr : r.val + 830 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x)) :
    match ctx8Decode x with
    | none => read_ctx8 cells r = ok (core.result.Result.Err jets.JetError.Failed)
    | some t => ∃ c, read_ctx8 cells r = ok (core.result.Result.Ok c) ∧ Matches c t := by
  rcases x with ⟨buf, blocks, digest⟩
  obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := r) (y := 510#u32)
    (by change r.val + 510 ≤ U32.max; omega)
  obtain ⟨q, hq, hq'⟩ := wrapping_add_no_wrap (x := r) (y := 574#u32)
    (by change r.val + 574 ≤ U32.max; omega)
  change p.val = r.val + 510 at hp'
  change q.val = r.val + 574 at hq'
  change CellsMatch _ _ (encode buf ++ (encode blocks ++ encode digest)) at hin
  have ht := hin.append_right
  rw [encode_length] at ht
  change CellsMatch _ (r.val + 510) _ at ht
  rw [← hp'] at ht
  have hh := ht.append_right
  rw [encode_length, Ty.word_bitSize, show p.val + 2^6 = q.val by omega] at hh
  obtain ⟨state, he, hd⟩ := read_u32s_8_of_match (r := q) (by omega) hh
  let n : Std.U64 := ⟨(Ty.wordEquiv 6).toFun blocks⟩
  have hw : jets.word.read_uint cells p 64#u32 = ok (core.result.Result.Ok n) := by
    have h := read_uint_refines .w64 blocks (r := p)
      (by change p.val + 64 ≤ _; omega) ht.append_left
    exact h
  have h55 : (1#u64 <<< 55#i32) = ok (36028797018963968#u64) := rfl
  simp only [read_ctx8, hp, hw, h55, hq, he, bind_tc_ok, ctx8Decode]
  by_cases h : n ≥ 36028797018963968#u64
  · have hn : 2^55 ≤ ((Ty.wordEquiv 6).toFun blocks).toNat := h
    rw [if_neg (Nat.not_lt.mpr hn), if_pos h]
  · have hn : n.val < 2^55 := Nat.lt_of_not_ge h
    rw [if_pos (show ((Ty.wordEquiv 6).toFun blocks).toNat < 2^55 from hn), if_neg h]
    let c : Sha256Ctx8 := ⟨state, Array.repeat 64#usize 0#u8, ⟨n.bv.shiftLeft (6#u32).val⟩⟩
    let t : Ctx8State := ⟨CoreJet.toHash256 digest, [], n.val * 64⟩
    have hm : Matches c t := by
      refine ⟨⟨by simp [t], by dsimp [t]; omega⟩, hd, ?_, ?_⟩
      · change (n.bv <<< 6).toNat = n.val * 64
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalar.bv_toNat]
        exact Nat.mod_eq_of_lt (by change n.val * 64 < 2^64; omega)
      · simp only [c, toBytesList_repeat]; rfl
    have hx := bufferBytes_lt 5 buf
    have hb := hin.append_left
    rw [← bytesBuffer_bufferBytes 5 buf, encode_buffer] at hb
    have ha := add_buffer_refines 6 (bufferBytes 5 buf) hx 32#u32 rfl hm
      (by change r.val + 510 ≤ _; omega) hb
    rw [ctx8Add, if_pos (by dsimp [t]; omega), Ctx8State.fold_short _ _ (by dsimp [t]; omega)] at ha
    obtain ⟨ctx, hrun, hm'⟩ := ha
    simp only [u64_shl_ok _ 6#u32 (by decide), bind_tc_ok]
    unfold c at hrun
    simp only [hrun, bind_tc_ok, uncurry]
    exact ⟨_, rfl, hm'⟩

/-- A write to a contiguous range, including its frame condition. -/
private structure Written (src dst : Slice Std.U8) (start n : Nat) (cs : List Cell) : Prop where
  len : dst.length = src.length
  data : CellsMatch dst start cs
  frame : ∀ q, (q < start ∨ start + n ≤ q) → bitAt dst q = bitAt src q

private theorem Written.append {src mid dst : Slice Std.U8} {p q m n : Nat} {a b : List Cell}
    (h : Written src mid p m a) (g : Written mid dst q n b) (hq : q = p + m) (ha : a.length = m) :
    Written src dst p (m+n) (a ++ b) := by
  refine ⟨g.len.trans h.len, ?_, fun i hi => by rw [g.frame _ (by omega), h.frame _ (by omega)]⟩
  exact (h.data.congr_range (fun i hi => g.frame _ (by omega))).append (by rw [ha, ← hq]; exact g.data)

private theorem write_chunk_refines (block : Array Std.U8 64#usize) (off n : Std.U32)
    (xs : Bytes) (hn : n.val = xs.length)
    (hx : ((toBytesList block).drop off.val).take xs.length = xs)
    (hw : w.val + 8 * xs.length ≤ min (8 * cells.length) U32.max) :
    ∃ dst, write_chunk cells w block off n = ok (core.result.Result.Ok (), dst) ∧
      Written cells dst w.val (8 * xs.length) (byteCells xs) := by
  induction xs generalizing cells w off n with
  | nil =>
    have hz : n = 0#u32 := UScalar.eq_of_val_eq hn
    unfold write_chunk write_chunk_loop
    rw [loop.eq_def, hz]
    exact ⟨cells, rfl, rfl, CellsMatch.nil _ _, fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at hn hw hx
    have hlen := congrArg List.length hx
    simp only [List.length_take, List.length_drop, toBytesList_length, List.length_cons] at hlen
    change min _ (64 - off.val) = _ at hlen
    have ho : off.val < 64 := by omega
    obtain ⟨i, hi, hi'⟩ := u32_rem_ok off (y := 64#u32) (by decide)
    change i.val = off.val % 64 at hi'
    rw [Nat.mod_eq_of_lt ho] at hi'
    have hc : (UScalar.cast .Usize i).val = off.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
        cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega), hi']
    have hidx : (UScalar.cast .Usize i).val < block.val.length := by rw [hc, block.property]; exact ho
    let y := block.val[(UScalar.cast .Usize i).val]'hidx
    have hy : Array.index_usize block (UScalar.cast .Usize i) = ok y :=
      array_index_eq _ _ (by rw [hc]; exact ho)
    have hb := congrArg (fun l => l[0]?) hx
    simp only [List.getElem?_take_of_lt (Nat.zero_lt_succ _), List.getElem?_drop, Nat.add_zero,
      toBytesList, List.getElem?_map, ← hc, List.getElem?_eq_getElem hidx, Option.map_some,
      List.getElem?_cons_zero, Option.some.injEq] at hb
    have he : (UScalar.cast .U64 y).bv.setWidth 8 = x := by
      change (y.bv.setWidth 64).setWidth 8 = _
      simpa using (show y.bv = x from hb)
    obtain ⟨mid, hmid, hl, hm, hf⟩ := write_uint_refines .w8 (UScalar.cast .U64 y)
      (cells := cells) (w := w) (by change w.val + 8 ≤ _; omega)
    rw [show width .w8 = 8#u32 by rfl] at hmid
    change CellsMatch mid w.val (encode ((Ty.wordEquiv 3).invFun ((UScalar.cast .U64 y).bv.setWidth 8))) at hm
    rw [he] at hm
    have ha : Written cells mid w.val 8 (encode ((Ty.wordEquiv 3).invFun x)) := ⟨hl, hm, hf⟩
    obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := w) (y := 8#u32)
      (by change w.val + 8 ≤ U32.max; omega)
    obtain ⟨j, hj, hj'⟩ := wrapping_add_no_wrap (x := off) (y := 1#u32)
      (by rw [u32_max_eq]; change off.val + 1 ≤ _; omega)
    obtain ⟨m, hsub, hm'⟩ := u32_sub_ok (x := n) (y := 1#u32) (by change 1 ≤ n.val; omega)
    change p.val = w.val + 8 at hp'
    change j.val = off.val + 1 at hj'
    change m.val = n.val - 1 at hm'
    have hrest := congrArg (List.drop 1) hx
    rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero,
      ← hj'] at hrest
    obtain ⟨dst, hd, hdst⟩ := ih (cells := mid) (w := p) j m (by omega) hrest (by omega)
    unfold write_chunk write_chunk_loop
    rw [loop.eq_def]
    dsimp only
    rw [write_chunk_loop.body]
    simp only [if_pos (show n > 0#u32 from show 0 < n.val by omega), hi, lift, hy, hmid,
      bind_tc_ok, uncurry, hp, hj, hsub]
    rw [show 8 * (x :: xs).length = 8 + 8 * xs.length by simp; omega]
    exact ⟨dst, hd, ha.append hdst hp' (by rw [encode_length]; rfl)⟩

private def trailer (s : Ctx8State) : List Cell :=
  encode ((Ty.wordEquiv 6).invFun (BitVec.ofNat 64 (s.bytes / 64))) ++ encode (CoreJet.ofHash256 s.h)

private theorem write_trailer (hm : Matches ctx s)
    (hw : w.val + 320 ≤ min (8 * cells.length) U32.max) :
    ∃ dst, write_ctx8_loop cells ctx w 0#u32 0#u32 = ok (core.result.Result.Ok (), dst) ∧
      Written cells dst w.val 320 (trailer s) := by
  let blocks : Std.U64 := ⟨ctx.bytes.bv.ushiftRight (6#u32).val⟩
  have he : blocks.bv.setWidth 64 = BitVec.ofNat 64 (s.bytes / 64) := by
    rw [BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    change (ctx.bytes.bv >>> 6).toNat = _
    rw [BitVec.toNat_ushiftRight, UScalar.bv_toNat, hm.count, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hm.valid.2; omega)]
  obtain ⟨mid, hm', hl, hc, hf⟩ := write_uint_refines .w64 blocks (cells := cells) (w := w)
    (by change w.val + 64 ≤ _; omega)
  rw [show width .w64 = 64#u32 by rfl] at hm'
  change CellsMatch mid w.val (encode ((Ty.wordEquiv 6).invFun (blocks.bv.setWidth 64))) at hc
  rw [he] at hc
  obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := w) (y := 64#u32)
    (by change w.val + 64 ≤ U32.max; omega)
  change p.val = w.val + 64 at hp'
  obtain ⟨dst, hd, hdlen, hdc, hdf⟩ := write_u32s_8_of_arr (cells := mid) (w := p) ctx.h (by omega)
  rw [hm.hash] at hdc
  unfold write_ctx8_loop
  rw [loop.eq_def]
  dsimp only
  rw [write_ctx8_loop.body]
  unfold blocks at hm'
  simp only [if_neg (show ¬ (0#u32 : Std.U32) > 0#u32 by decide), u64_shr_ok _ 6#u32 (by decide),
    bind_tc_ok, hm', uncurry, hp, hd]
  exact ⟨dst, rfl, Written.append (m := 64) (n := 256) ⟨hl, hc, hf⟩ ⟨hdlen, hdc, hdf⟩ hp'
    (by rw [encode_length]; rfl)⟩

private theorem chunk_present (len : Std.U64) (n : Std.U32) (k : Nat) (hn : n.val = 2^k) :
    (len &&& UScalar.cast .U64 n != 0#u64) = true ↔ 2^k ≤ len.val % 2^(k+1) := by
  have hval : (len &&& UScalar.cast .U64 n).val = len.val &&& 2^k := by
    change (len.bv &&& (UScalar.cast .U64 n).bv).toNat = _
    rw [BitVec.toNat_and, UScalar.bv_toNat, UScalar.bv_toNat,
      UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide), hn]
  rw [bne_iff_ne, ne_eq, show (len &&& UScalar.cast .U64 n) = 0#u64 ↔
      (len &&& UScalar.cast .U64 n).val = 0 from
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩, hval,
    Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.mod_mul_right_div_self]
  have hlt := Nat.mod_lt len.val (Nat.mul_pos (Nat.two_pow_pos k) (by decide : 0 < 2))
  by_cases h : 2^k ≤ len.val % (2^k * 2)
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    simp [h]
  · rw [Nat.div_eq_of_lt (by omega)]
    simp [h]

private theorem write_buffer (k : Nat) (off n : Std.U32) (hn : n.val = chunkSize k)
    (hm : Matches ctx s) (xs : Bytes) (hx : xs = s.pending.drop off.val)
    (hlen : xs.length = ctx.bytes.val % 2^k)
    (hw : w.val + (bufferBits k + 320) ≤ min (8 * cells.length) U32.max) :
    ∃ dst, write_ctx8_loop cells ctx w off n = ok (core.result.Result.Ok (), dst) ∧
      Written cells dst w.val (bufferBits k + 320) (bufferCells k xs ++ trailer s) := by
  induction k generalizing cells w off n xs with
  | zero =>
    have hz : n = 0#u32 := UScalar.eq_of_val_eq hn
    obtain ⟨dst, he, hw'⟩ := write_trailer hm (cells := cells) (w := w) hw
    refine ⟨dst, ?_, hw'⟩
    unfold write_ctx8_loop at he ⊢
    rw [loop.eq_def] at he ⊢
    rw [hz]
    exact he
  | succ k ih =>
    rw [bufferBits, Nat.add_assoc (1 + _), bufferCells, List.append_assoc]
    rw [bufferBits] at hw
    change n.val = 2^k at hn
    have hn' : n > 0#u32 := show 0 < n.val from hn.symm ▸ Nat.two_pow_pos k
    have hpresent := chunk_present ctx.bytes n k hn
    rw [← hlen] at hpresent
    have hrem : (remaining k xs).length = ctx.bytes.val % 2^k := by
      rw [remaining_length _ _ (by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos _)), hlen,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ k))]
    obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := w) (y := 1#u32)
      (by change w.val + 1 ≤ U32.max; omega)
    change p.val = w.val + 1 at hp'
    obtain ⟨width, q, half, hwidth, hq, hd, hq', hd'⟩ := advance k p n hn (by omega)
    have hwq : q.val + (bufferBits k + 320) ≤ min (8 * cells.length) U32.max := by
      simpa only [hq', hp', Nat.add_assoc] using hw
    unfold write_ctx8_loop
    rw [loop.eq_def]
    dsimp only
    rw [write_ctx8_loop.body]
    simp only [if_pos hn', lift, hpresent, hp, hwidth, hq, hd, bind_tc_ok, chunkCells]
    by_cases h : 2^k ≤ xs.length
    · simp only [if_pos h]
      obtain ⟨mid, he, hl, hc, hf⟩ := write_bit_of_bool (cells := cells) (w := w) true (by omega)
      change jets.write_bit cells w 1#u8 = _ at he
      have ha : Written cells mid w.val 1 [some true] := ⟨hl, hc, hf⟩
      have ht : (xs.take (2^k)).length = 2^k := by simp [h]
      have hlen' := hm.valid.1
      have hbound : off.val + 2^k ≤ s.pending.length := by
        rw [hx, List.length_drop] at h
        have := Nat.two_pow_pos k
        omega
      obtain ⟨j, hj, hj'⟩ := wrapping_add_no_wrap (x := off) (y := n) (by rw [u32_max_eq]; omega)
      obtain ⟨mid', he', hb⟩ := write_chunk_refines (cells := mid) (w := p) ctx.block off n
        (xs.take (2^k)) (by omega) (by
          rw [ht, hm.block, List.drop_append_of_le_length (by omega), hx,
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]) (by omega)
      rw [ht] at hb
      have hl' := hb.len
      obtain ⟨dst, hr, hw'⟩ := ih (cells := mid') (w := q) j half hd' (remaining k xs)
        (by rw [remaining, if_pos h, hx, List.drop_drop, hj', hn]) hrem (by rwa [hl', hl])
      simp only [he, he', hj, bind_tc_ok, uncurry]
      exact ⟨dst, hr, (ha.append hb hp' rfl).append hw' (by omega)
        (by rw [List.length_append, byteCells_length, ht]; rfl)⟩
    · simp only [if_neg h]
      obtain ⟨mid, he, hl, hc, hf⟩ := write_bit_of_bool (cells := cells) (w := w) false (by omega)
      change jets.write_bit cells w 0#u8 = _ at he
      have ha : Written cells mid w.val 1 [some false] := ⟨hl, hc, hf⟩
      have hb : Written mid mid p.val (8 * 2^k) (List.replicate (8 * 2^k) none) :=
        ⟨rfl, CellsMatch.replicate_none _ _ _, fun _ _ => rfl⟩
      obtain ⟨dst, hr, hw'⟩ := ih (cells := mid) (w := q) off half hd' (remaining k xs)
        (by rw [remaining, if_neg h, hx]) hrem (by rwa [hl])
      simp only [he, bind_tc_ok, uncurry]
      exact ⟨dst, hr, (ha.append hb hp' rfl).append hw' (by omega) (by rw [List.length_append, List.length_replicate]; rfl)⟩

private theorem write_ctx8_refines (hm : Matches ctx s)
    (hw : w.val + 830 ≤ min (8 * cells.length) U32.max) :
    Writes cells w (write_ctx8 cells w ctx) 830 (encode (ctx8Encode s)) := by
  obtain ⟨dst, he, h⟩ := write_buffer (cells := cells) (w := w) 6 0#u32 32#u32 rfl hm
    s.pending rfl (by rw [hm.count]; exact hm.valid.1) hw
  refine ⟨dst, he, h.len, ?_, h.frame⟩
  change CellsMatch dst w.val (encode (bytesBuffer 5 s.pending) ++ trailer s)
  rw [encode_buffer]; exact h.data

/-- On failure the caller's cells are returned unchanged, even when a local
addition has already consumed some of the input. -/
def Ctx8Result {B : Ty} (cells : Slice Std.U8) (w : Std.U32)
    (act : RustM (core.result.Result Unit jets.JetError × Slice Std.U8)) : Option B.Sem → Prop
  | none => act = ok (core.result.Result.Err jets.JetError.Failed, cells)
  | some b => Writes cells w act B.bitSize (encode b)

private theorem exec_add {A : Ty} (x : ctx8Ty.Sem) (a : A.Sem) (xs : Bytes)
    (add : Sha256Ctx8 → Std.U32 → AddRun)
    (ha : ∀ {c t} {p : Std.U32}, Matches c t → p.val + A.bitSize ≤ min (8 * cells.length) U32.max →
      CellsMatch cells p.val (encode a) → Adds (add c p) (ctx8Add t xs))
    (hr : r.val + (830 + A.bitSize) ≤ min (8 * cells.length) U32.max)
    (hw : w.val + 830 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x ++ encode a)) :
    Ctx8Result cells w (do
      let res ← read_ctx8 cells r
      match res with
      | .Ok c =>
        let p ← core.num.U32.wrapping_add r 830#u32
        let (res, c') ← add c p
        match res with
        | .Ok _ => write_ctx8 cells w c'
        | .Err _ => ok (res, cells)
      | .Err e => ok (core.result.Result.Err e, cells))
      (((ctx8Decode x).bind fun t => ctx8Add t xs).map ctx8Encode) := by
  have he := read_ctx8_refines x (by omega) hin.append_left
  cases h : ctx8Decode x <;> rw [h] at he
  · rw [he, bind_tc_ok]; rfl
  obtain ⟨c, hc, hm⟩ := he
  obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := r) (y := 830#u32)
    (by change r.val + 830 ≤ U32.max; omega)
  change p.val = r.val + 830 at hp'
  have ht := hin.append_right
  rw [encode_length, Simplicity.ctx8Ty_bitSize, ← hp'] at ht
  have ho := ha (p := p) hm (by omega) ht
  simp only [hc, bind_tc_ok, hp, Option.bind_some]
  rename_i t
  cases e : ctx8Add t xs <;> rw [e] at ho
  · obtain ⟨_, hrun⟩ := ho
    rw [hrun, bind_tc_ok]; rfl
  · obtain ⟨_, hrun, hm'⟩ := ho
    rw [hrun, bind_tc_ok]
    exact write_ctx8_refines hm' hw

/-- One streaming-addition theorem for the entire 1 to 512 byte family. -/
theorem exec_ctx8_add_refines (size : Ctx8AddSize) (x : ctx8Ty.Sem) (a : (byteWord size.ctorIdx).Sem)
    (hr : r.val + (830 + (byteWord size.ctorIdx).bitSize) ≤ min (8 * cells.length) U32.max)
    (hw : w.val + 830 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x ++ encode a)) :
    Ctx8Result cells w (exec_ctx8 (.Add (addSize size)) cells r w)
      ((CoreJet.sha256Ctx8Add size).eval (x, a)) := by
  simp only [exec_ctx8, CoreJet.eval]
  refine exec_add (cells := cells) (r := r) (w := w) x a (wordBytes size.ctorIdx a) (fun c p => add_n c cells p (addSize size))
    ?_ hr hw hin
  intro c t p hm h hcm
  rw [byteWord, Ty.word_bitSize, Nat.pow_add] at h
  rw [encode_word] at hcm
  exact add_n_refines _ _ (wordBytes_length _ a).symm hm (by rw [wordBytes_length]; exact h) hcm

theorem exec_ctx8_buffer_refines (x : ctx8Ty.Sem) (a : buffer511Ty.Sem)
    (hr : r.val + 4927 ≤ min (8 * cells.length) U32.max)
    (hw : w.val + 830 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x ++ encode a)) :
    Ctx8Result cells w (exec_ctx8 .AddBuffer511 cells r w) (CoreJet.sha256Ctx8AddBuffer511.eval (x, a)) := by
  simp only [exec_ctx8, CoreJet.eval]
  refine exec_add (cells := cells) (r := r) (w := w) x a (bufferBytes 8 a) (fun c p => add_buffer c cells p 256#u32) ?_ hr hw hin
  intro c t p hm h hcm
  rw [← bytesBuffer_bufferBytes 8 a, encode_buffer] at hcm
  exact add_buffer_refines 9 _ (bufferBytes_lt 8 a) _ rfl hm h hcm

theorem exec_ctx8_finalize_refines (x : ctx8Ty.Sem)
    (hr : r.val + 830 ≤ min (8 * cells.length) U32.max)
    (hw : w.val + 256 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x)) :
    Ctx8Result cells w (exec_ctx8 .Finalize cells r w) (CoreJet.sha256Ctx8Finalize.eval x) := by
  have he := read_ctx8_refines x hr hin
  simp only [exec_ctx8, CoreJet.eval]
  cases h : ctx8Decode x <;> rw [h] at he
  · rw [he, bind_tc_ok]; rfl
  obtain ⟨c, hc, hm⟩ := he
  obtain ⟨out, hf, hs⟩ := finalize_refines c.h c.block c.bytes _ (by rw [hm.count]; exact hm.valid.1) hm.block
  rw [hm.count, hm.hash] at hs
  obtain ⟨dst, hd, hl, hcm, hp⟩ := write_u32s_8_of_arr out hw
  rw [hs] at hcm
  simp only [hc, u32_wrap_add, hf, bind_tc_ok]
  exact ⟨dst, hd, hl, hcm, hp⟩

theorem exec_ctx8_init_refines (r : Std.U32)
    (hw : w.val + 830 ≤ min (8 * cells.length) U32.max) :
    Ctx8Result cells w (exec_ctx8 .Init cells r w) (CoreJet.sha256Ctx8Init.eval ()) :=
  write_ctx8_refines (ctx := ⟨sha256.IV, Array.repeat 64#usize 0#u8, 0#u64⟩)
    (s := Simplicity.ctx8Init) ⟨⟨rfl, by decide⟩, iv_refines, rfl, by rw [toBytesList_repeat]; rfl⟩ hw

theorem exec_tapdata_init_refines (r : Std.U32)
    (hw : w.val + 830 ≤ min (8 * cells.length) U32.max) :
    Ctx8Result cells w (exec_ctx8 .TapdataInit cells r w) (CoreJet.tapdataInit.eval ()) := by
  simp only [exec_ctx8, lift, bind_tc_ok]
  let tag := Array.to_slice (Array.make 7#usize [84#u8, 97#u8, 112#u8, 68#u8, 97#u8, 116#u8, 97#u8])
  obtain ⟨state, he, hs⟩ := bip340_tag_refines tag
  unfold tag at he
  rw [he, bind_tc_ok]
  exact write_ctx8_refines (ctx := ⟨state, Array.repeat 64#usize 0#u8, 64#u64⟩)
    (s := Simplicity.tapdataInit) ⟨⟨rfl, by decide⟩, hs, rfl, by rw [toBytesList_repeat]; rfl⟩ hw

end SimplicityCore.Verification.Jets
