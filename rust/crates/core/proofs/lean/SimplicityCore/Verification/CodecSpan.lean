import SimplicityCore.Verification.CodecJets

/-! Bit-granular SHA-256, span copying, and unaligned hidden digests. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Jets
open Simplicity.Codec
open simplicity_core

namespace SimplicityCore.Verification.Codec

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-! ### Bit-granular hashing -/

section
open SimplicityCore.Verification.Sha256
open Simplicity.Merkle Simplicity.SHA256

private abbrev Block := Array Std.U8 64#usize
private def unpack (b : Block) := (toBytesList b).flatMap byteToBits

theorem unpack_get (xs : List (BitVec 8)) (i : Nat) :
    (xs.flatMap byteToBits)[i]? = xs[i/8]?.map (·.getLsbD (7-i%8)) := by
  induction xs generalizing i with
  | nil => simp

  | cons b bs ih =>
    by_cases h : i < 8
    · match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

    · rw [List.flatMap_cons, List.getElem?_append_right (by
        change 8 ≤ i
        omega)]
      change (bs.flatMap byteToBits)[i-8]? = _
      rw [ih, show i/8 = (i-8)/8+1 by omega, List.getElem?_cons_succ, show (i-8)%8=i%8 by omega]

private theorem unpack_empty : unpack (Array.repeat 64#usize 0#u8) = List.replicate 512 false := by
  rw [unpack, toBytesList_repeat]
  rfl

private theorem fill (b : Block) (xs : List Bool) (h : xs.length < 512)
    (hb : unpack b = xs ++ List.replicate (512-xs.length) false)
    (i : Std.Usize) (hi : i.val = xs.length / 8) (hidx : i.val < b.val.length) :
    unpack (b.set i (b.val[i.val]'hidx ||| mask xs.length)) = (xs ++ [true]) ++ List.replicate (511-xs.length) false := by
  rw [show (xs ++ [true]) ++ List.replicate (511-xs.length) false = (unpack b).set xs.length true by
    rw [hb, List.set_append_right _ _ le_rfl, Nat.sub_self, show 512-xs.length=511-xs.length+1 by omega, List.replicate_succ]
    simp]

  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set, hb, List.length_append, List.length_replicate, ← hb, unpack, unpack, toBytesList_set, unpack_get, unpack_get,
      List.getElem?_set]
  have hlen : i.val < (toBytesList b).length := by
    simp
    omega
  rw [if_pos hlen]

  by_cases he : i.val = j/8
  · rw [if_pos he, ← he, List.getElem?_eq_getElem hlen, Option.map_some, Option.map_some]
    have hm : (mask xs.length).bv.getLsbD (7-j%8) = decide (j = xs.length) :=
      ((by decide +kernel : ∀ a b : Fin 8, (128#8 >>> a.val).getLsbD (7-b.val) = decide (a.val = b.val))
        ⟨xs.length%8, by omega⟩ ⟨j%8, by omega⟩).trans (by
          simp
          omega)

    simp only [toBytesList, List.getElem_map]
    change some (((b.val[i.val]'hidx).bv ||| (mask xs.length).bv).getLsbD (7-j%8)) = _
    rw [BitVec.getLsbD_or, hm, if_pos (show xs.length < xs.length+(512-xs.length) by omega)]
    by_cases hj : xs.length = j
    · rw [if_pos hj, decide_eq_true hj.symm, Bool.or_true]
    · rw [if_neg hj, decide_eq_false (Ne.symm hj), Bool.or_false]

  · rw [if_neg he, if_neg (by omega)]

def Buffered (bits : List Bool) (h : codec.BitHash) : Prop :=
  h.len.val = bits.length ∧ ∃ xs : List Bool, xs.length = bits.length%512 ∧
    unpack h.block = xs ++ List.replicate (512-xs.length) false ∧
    ∀ more suffix, absorb iv (bitsToBytes (bits ++ more) ++ suffix) = absorb (toHash256 h.state) (bitsToBytes (xs ++ more) ++ suffix)

theorem buffered_empty : Buffered [] ⟨sha256.IV, Array.repeat 64#usize 0#u8, 0#u32⟩ :=
  ⟨rfl, [], rfl, unpack_empty, fun _ _ => by rw [iv_refines]⟩

private def index (n : Std.U32) := UScalar.cast .Usize ((⟨n.bv.ushiftRight (3#u32).val⟩ : Std.U32) &&& 63#u32)

private theorem index_val (n : Std.U32) : (index n).val = n.val%512/8 := by
  rw [index, U32.cast_Usize_val_eq, UScalar.val_and]
  change (n.bv >>> 3).toNat &&& (2^6-1) = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat, Nat.and_two_pow_sub_one_eq_mod]
  omega

private def bufferedByte (b : Block) (n : Std.U32) (bit : Std.U32) := do
  if bit != 0#u32 then
    if index n < 64#usize then
      let m ← codec.mask (UScalar.cast .U64 n)
      let x ← Array.index_usize b (index n)
      Array.update b (index n) (x ||| m)
    else ok b
  else ok b

private theorem push_byte (b : Block) (n : Std.U32) (bit : Bool) (xs : List Bool)
    (hx : xs.length = n.val%512) (hb : unpack b = xs ++ List.replicate (512-xs.length) false) :
    ∃ out, bufferedByte b n (u32 bit.toNat) = ok out ∧ unpack out = (xs ++ [bit]) ++ List.replicate (511-xs.length) false := by
  have hl : xs.length < 512 := by omega
  cases bit
  · exact ⟨b, rfl, by
      rw [hb, show 512-xs.length=511-xs.length+1 by omega, List.replicate_succ]
      simp⟩

  · have hi : index n < 64#usize := show (index n).val < 64 by
      rw [index_val]
      omega
    have hm : mask n.val = mask xs.length := by
      unfold mask
      rw [show n.val%8 = xs.length%8 by omega]

    unfold bufferedByte
    simp only [show (u32 true.toNat != 0#u32) = true from rfl, ↓reduceIte, hi, cast64,
      mask_ok, bind_tc_ok, array_index_eq _ _ hi, array_update_eq _ _ _ hi, hm]
    exact ⟨_, rfl, fill b xs hl hb _ (by rw [index_val, hx]) _⟩

private theorem low9 (x : Std.U32) : (x &&& 511#u32).val = x.val%512 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 9

variable {bits : List Bool} {h : codec.BitHash}

theorem Buffered.push (hbuf : Buffered bits h) (bit : Bool) (hl : bits.length+1 < 2^32) :
    ∃ out, codec.BitHash.push h (u32 bit.toNat) = ok out ∧ Buffered (bits ++ [bit]) out := by
  obtain ⟨hlen, xs, hx, hb, ha⟩ := hbuf
  obtain ⟨b, hb', hf⟩ := push_byte h.block h.len bit xs (by rw [hlen, hx]) hb
  have hn : (u32 (h.len.val + 1)).val = bits.length + 1 := by rw [hlen, val32 hl]
  have hlen' : (u32 (h.len.val + 1)).val = (bits ++ [bit]).length := by simpa only [List.length_append, List.length_singleton] using hn
  have hm (more suffix) : absorb iv (bitsToBytes (bits ++ [bit] ++ more) ++ suffix) =
      absorb (toHash256 h.state) (bitsToBytes (xs ++ [bit] ++ more) ++ suffix) := by
    rw [List.append_assoc, List.append_assoc xs, ha]

  unfold bufferedByte index at hb'
  simp only [codec.BitHash.push, u32_shr_ok _ 3#u32 (by decide), lift, bind_tc_ok, hb', inc32]

  split
  · rename_i he
    have hz : (bits.length+1)%512 = 0 := by
      have := congrArg UScalar.val he
      rwa [low9, hn] at this
    rw [show 511-xs.length = 0 by omega, List.replicate_zero, List.append_nil] at hf
    obtain ⟨s, hs, hs'⟩ := compress_refines h.state b
    rw [hs, bind_tc_ok]
    refine ⟨_, rfl, hlen', [], by simpa using hz.symm, unpack_empty, fun more suffix => ?_⟩
    rw [hm, ← hf, unpack, bitsToBytes_flatMap_append, List.append_assoc, absorb_block _ _ _ (by simp), hs', List.nil_append]

  · rename_i he
    have hz : (bits.length+1)%512 ≠ 0 := fun e => he (UScalar.eq_of_val_eq (by
      rw [low9, hn, e]
      rfl))
    refine ⟨_, rfl, hlen', xs ++ [bit], ?_, ?_, hm⟩
    · simp
      omega
    · rw [hf, List.length_append, List.length_singleton, show 512-(xs.length+1) = 511-xs.length by omega]

private theorem pack_suffix (bs : List Bool) (h : bs.length%8 = 0) (zs : List Bool) :
    bitsToBytes (bs ++ zs) = bitsToBytes bs ++ bitsToBytes zs := by
  induction bs using bitsToBytes.induct with
  | case1 _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons] at h
    simp only [List.cons_append, bitsToBytes, ih (by omega)]

  | case2 bs hn =>
    match bs with
    | [] => rfl
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => simp at h
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl (hn _ _ _ _ _ _ _ _ _)

private theorem pack_zeros (n : Nat) (h : n%8 = 0) : bitsToBytes (List.replicate n false) = List.replicate (n/8) 0#8 := by
  suffices ∀ k, bitsToBytes (List.replicate (8*k) false) = List.replicate k 0#8 by
    simpa only [show 8*(n/8) = n by omega] using this (n/8)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, List.replicate_add, List.replicate_succ]
    exact congrArg (List.cons 0#8) ih

private theorem pad_block (b : Block) (xs : List Bool) (r : Nat) (hl : xs.length+r ≤ 512) (ha : (xs.length+r)%8=0)
    (hb : unpack b = xs ++ List.replicate (512-xs.length) false) :
    let ys := bitsToBytes (xs ++ List.replicate r false)
    toBytesList b = ys ++ List.replicate (64-ys.length) 0#8 := by
  have h := bitsToBytes_flatMap_append (toBytesList b) []
  rw [List.append_nil, show bitsToBytes [] = [] from rfl, List.append_nil] at h
  change bitsToBytes (unpack b) = _ at h
  rw [hb, show 512-xs.length = r+(512-(xs.length+r)) by omega, List.replicate_add, ← List.append_assoc,
    pack_suffix _ (by simpa), pack_zeros _ (by omega)] at h

  dsimp only
  rw [show 64-(bitsToBytes (xs ++ List.replicate r false)).length = (512-(xs.length+r))/8 by
    rw [bitsToBytes_length, List.length_append, List.length_replicate]
    omega]
  exact h.symm

private theorem length_bytes (n : Std.U32) :
    u64ToBeBytes (BitVec.ofNat 64 n.val) = List.replicate 4 0#8 ++ Simplicity.Hash256.wordToBytes n.bv := by
  have he (k : Nat) (hk : 32 ≤ k) : (BitVec.ofNat 64 n.val).extractLsb' k 8 = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hn : n.val < 2^(k+j) := lt_of_lt_of_le n.hBounds (Nat.pow_le_pow_right (by decide) (show 32 ≤ k+j by omega))
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hn, Bool.and_false]
    simp

  have hlo (k : Nat) (hk : k ≤ 24) : (BitVec.ofNat 64 n.val).extractLsb' k 8 = n.bv.extractLsb' k 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, decide_eq_true (show k+j < 64 by omega), Bool.true_and]
    rfl

  rw [u64ToBeBytes, he 56 (by decide), he 48 (by decide), he 40 (by decide), he 32 (by decide),
    hlo 24 (by decide), hlo 16 (by decide), hlo 8 (by decide), hlo 0 (by decide)]
  rfl

private def flush (h : codec.BitHash) (n : Std.U32) : RustM codec.BitHash := do
  if n &&& 511#u32 ≥ 448#u32 then
    if n &&& 511#u32 != 511#u32 then
      let s ← sha256.compress h.state h.block
      ok {h with state := s, block := Array.repeat 64#usize 0#u8}
    else ok h
  else ok h

private theorem finish_padding (n : Std.U32) (hn : n.val = bits.length) (hb : Buffered (bits ++ [true]) h) :
    ∃ f, flush h n = ok f ∧ hashBits bits =
      absorb (toHash256 f.state) ((toBytesList f.block).take 60 ++ Simplicity.Hash256.wordToBytes n.bv) := by
  obtain ⟨_, xs, hx, hb, ha⟩ := hb
  rw [List.length_append, List.length_singleton] at hx
  let r := 7 - bits.length % 8
  let ys := bitsToBytes (xs ++ List.replicate r false)
  have hy : ys.length = (xs.length + (7 - bits.length % 8))/8 := by
    unfold ys r
    rw [bitsToBytes_length, List.length_append, List.length_replicate]
  have hblock := pad_block h.block xs r (by omega)
    (by omega) hb

  have he : hashBits bits = absorb (toHash256 h.state)
      (ys ++ List.replicate ((119-bits.length/8%64)%64+4) 0#8 ++ Simplicity.Hash256.wordToBytes n.bv) := by
    change absorb iv (padBits bits) = _
    dsimp only [padBits]
    rw [← hn, length_bytes, hn, List.replicate_add, List.append_assoc, ha]
    simp only [List.append_assoc, ys, r]

  have hlow : (n &&& 511#u32).val = bits.length % 512 := by rw [low9, hn]
  have hge_iff : (n &&& 511#u32 ≥ 448#u32) ↔ 448 ≤ bits.length % 512 := by
    rw [ge_iff_le, UScalar.le_equiv, hlow]
    rfl
  have hne_iff : ((n &&& 511#u32 != 511#u32) = true) ↔ bits.length % 512 ≠ 511 := by
    rw [bne_iff_ne, ne_eq, u32_eq_iff, hlow]
    rfl

  rw [he, flush]
  by_cases hg : 448 ≤ bits.length % 512 ∧ bits.length % 512 ≠ 511
  · obtain ⟨hl, hx'⟩ := hg
    rw [if_pos (hge_iff.mpr hl), if_pos (hne_iff.mpr hx')]
    obtain ⟨s, hs, hs'⟩ := compress_refines h.state h.block
    rw [hs, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [show (119-bits.length/8%64)%64+4 = (64-ys.length)+60 by omega, List.replicate_add, ← List.append_assoc,
      ← hblock, List.append_assoc, absorb_block _ _ _ (by simp), hs', toBytesList_repeat, List.take_replicate]
    rfl

  · have hrem : bits.length % 512 < 448 ∨ bits.length % 512 = 511 := by omega
    refine ⟨h, by split_ifs <;> first | rfl | exact absurd ⟨hge_iff.mp ‹_›, hne_iff.mp ‹_›⟩ hg, ?_⟩
    rw [hblock, List.take_append, List.take_of_length_le (show ys.length ≤ 60 by omega), List.take_replicate,
      show min (60-ys.length) (64-ys.length) = (119-bits.length/8%64)%64+4 by omega]

private theorem trailer (a : Block) (b : Array Std.U8 4#usize) :
    (do
        let i ← Array.index_usize b 0#usize
        let a ← Array.update a 60#usize i
        let i ← Array.index_usize b 1#usize
        let a ← Array.update a 61#usize i
        let i ← Array.index_usize b 2#usize
        let a ← Array.update a 62#usize i
        let i ← Array.index_usize b 3#usize
        Array.update a 63#usize i)
    ⦃ out => toBytesList out = (toBytesList a).take 60 ++ toBytesList b ⦄ := by
  simp (disch := decide) only [array_index_eq, array_update_eq, bind_tc_ok, WP.spec_ok, toBytesList_set]
  apply List.ext_getElem (by simp)
  intro j hj _

  by_cases h : j < 60
  · rw [List.getElem_append_left (by
      simp
      exact h), List.getElem_take]
    simp only [List.getElem_set]
    split_ifs <;> first | rfl | scalar_tac

  · have hj' : j < 64 := by simpa using hj
    rw [List.getElem_append_right (by
      simp
      omega)]
    simp only [List.getElem_set, List.length_take, toBytesList_length]
    rcases (show j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 by omega) with rfl | rfl | rfl | rfl <;> simp [toBytesList]

theorem Buffered.finish (hbuf : Buffered bits h) (hl : bits.length+1 < 2^32) :
    ∃ out, codec.BitHash.finish h = ok out ∧ toBytesList out = (hashBits bits).toBytes := by
  obtain ⟨v, hv, hv'⟩ := hbuf.push true hl
  obtain ⟨f, hf, ha⟩ := finish_padding h.len hbuf.1 hv'
  obtain ⟨b, hb, hb'⟩ := to_be_bytes_bv h.len
  rw [show u32 true.toNat = 1#u32 from rfl] at hv
  unfold flush at hf

  apply WP.spec_imp_exists
  simp only [codec.BitHash.finish, hv, bind_tc_ok, lift, hf, hb]
  suffices ∀ m : RustM Block, m ⦃ out => toBytesList out = (toBytesList f.block).take 60 ++ toBytesList b ⦄ →
      (do
        let block ← m
        let a ← sha256.compress f.state block
        sha256.state_to_bytes a)
        ⦃ out => toBytesList out = (hashBits bits).toBytes ⦄ by simpa only [bind_assoc_eq] using this _ (trailer f.block b)

  intro m hm
  sbind hm => block hblock
  step as ⟨s, hs⟩
  step as ⟨out, ho⟩
  rw [ho, hs, ha, ← hb', ← hblock, ← List.append_nil (toBytesList block), absorb_block _ _ _ (by simp), List.append_nil]
  rfl
end

/-! ### Span copying and hidden digests -/

section
open SimplicityCore.Verification.Sha256
open Simplicity.Merkle

abbrev WriteResult := codec.BitWriter → Bytes → RustM (core.result.Result Unit codec.CodecError × codec.BitWriter × Bytes)
def EmitsOk (xs : List Bool) (f : WriteResult) : Prop :=
  ∀ d p, Room d p xs.length → ∃ out, f (writer p) d = ok (.Ok (), writer (p+xs.length), out) ∧ Writes d p xs out

variable {d : Bytes} {r s : codec.BitReader} {p k : Nat} {xs ys : List Bool} {f : Put} {g : WriteResult}

theorem Emits.thenOk (h : Emits xs f) (hh : EmitsOk ys g) : EmitsOk (xs ++ ys) (fun w d => do
  let (w, d) ← f w d
  g w d) := by
  intro d p room
  rw [Room, List.length_append] at room
  obtain ⟨e, he, we⟩ := h d p ⟨by omega, by omega⟩
  obtain ⟨out, ho, wo⟩ := hh e (p+xs.length) ⟨by
    rw [we.len]
    omega, by omega⟩

  refine ⟨out, ?_, we.append wo⟩
  dsimp only
  rwa [he, bind_tc_ok, List.length_append, ← Nat.add_assoc]

theorem Emits.checked (h : Emits xs f) :
    EmitsOk xs (fun w d => do
      let (w, d) ← f w d
      if w.full then ok (.Err .Workspace, w, d) else ok (.Ok (), w, d)) := fun d p room =>
  let ⟨out, he, hw⟩ := h d p room
  ⟨out, by
    simp only [he, bind_tc_ok]
    rfl, hw⟩

private theorem copy_loop (h : Reads d p xs) (hx : xs.length < 2^32) :
    Emits xs (fun w o => codec.copy_span_loop w o d (u32 xs.length) (reader p)) := by
  induction xs generalizing p with
  | nil =>
    intro out q hq
    refine ⟨out, ?_, Writes.nil hq⟩
    dsimp only
    rw [codec.copy_span_loop, loop.eq_1]
    rfl

  | cons b xs ih =>
    obtain ⟨hb, ht⟩ := Reads.split (xs := [b]) (ys := xs) h
    intro out q room
    rw [Room, List.length_cons] at room
    obtain ⟨z, hz, hw1⟩ := emit_bit b out q (show Room out q 1 from ⟨by omega, by omega⟩)
    obtain ⟨e, he, hw2⟩ := ih ht (Nat.lt_of_succ_lt hx) z (q+1) ⟨by
      rw [hw1.len]
      omega, by omega⟩

    refine ⟨e, ?_, hw1.append hw2⟩
    dsimp only at hz he ⊢
    rw [List.length_singleton] at hz he
    rw [Nat.add_assoc, Nat.add_comm 1] at he
    rw [codec.copy_span_loop, loop.eq_1]
    simp only [List.length_cons, codec.copy_span_loop.body.eq_def d (writer q) out _ (reader p),
      positive32 hx, ↓reduceIte, dec32 hx, bind_tc_ok, read_bit hb, Std.uncurry, hz]
    exact he

theorem copy_span_refines {pos width : Std.U32} (h : Reads d pos.val xs) (hx : xs.length = width.val) :
    EmitsOk xs (fun w o => codec.copy_span w o d pos width) := by
  intro out q room
  obtain ⟨e, he, hw⟩ := copy_loop h (hx ▸ width.hBounds) out q room
  have hr := reserve_ok (w := width) (by
    rw [← hx]
    exact h.room : Room d pos.val width.val)
  have hp : UScalar.cast .U64 pos = u64 pos.val :=
    UScalar.eq_of_val_eq ((U32.cast_U64_val_eq _).trans (val64 (lt_trans pos.hBounds (by decide))).symm)

  dsimp only at he ⊢
  rw [hx, ← eq32 (x := width) rfl] at he
  refine ⟨e, ?_, hw⟩
  simp only [codec.copy_span, lift, bind_tc_ok, hp, show codec.BitReader.new (u64 pos.val) = ok (reader pos.val) from rfl,
    hr, Std.uncurry, ↓reduceIte, he, hx]
  rfl

def digestBits (a : Digest) := (toBytesList a).flatMap byteToBits

theorem digest_length (a : Digest) : (digestBits a).length = 256 := by
  simp only [digestBits, List.length_flatMap, show (fun x => (byteToBits x).length) = fun _ => 8 from rfl,
    List.map_const', toBytesList_length, List.sum_replicate]
  rfl

theorem emit_digest (a : Digest) : EmitsOk (digestBits a) (fun w out => codec.copy_span w out a.to_slice 0#u32 256#u32) := by
  apply copy_span_refines _ (digest_length a)
  constructor
  · rw [digest_length]
    simp only [Room, Array.to_slice, Slice.length, a.property]
    constructor <;> decide

  intro i hi
  have hh := unpack_get (toBytesList a) i
  change (digestBits a)[i]? = _ at hh
  rw [List.getElem?_eq_getElem hi] at hh
  rw [digest_length] at hi
  have hv : i/8 < a.val.length := by
    rw [a.property]
    exact show i/8 < 32 by omega

  simp only [toBytesList, List.getElem?_map, List.getElem?_eq_getElem hv, Option.map_some, Option.some.injEq] at hh
  change bitAt a.to_slice (0+i) = _
  simpa only [bitAt, Nat.zero_add, Array.to_slice, Slice.length, hv, ↓reduceDIte] using hh.symm

private theorem digest_loop {a b : Digest} (hk : k ≤ 32) (run : codec.digest_loop r d a (u32 k) = ok (s, b)) (hs : s.error = .None) :
    r.error = .None ∧ (∀ j, j < 32-k → (toBytesList b)[j]? = (toBytesList a)[j]?) ∧
      ((k = 0 → r.pos.val ≤ 8*d.length) → Consumes d r (((toBytesList b).drop (32-k)).flatMap byteToBits) s) := by
  induction k generalizing a r with
  | zero =>
    rw [codec.digest_loop, loop.eq_1] at run
    cases run
    refine ⟨hs, fun _ _ => rfl, fun h => ?_⟩
    rw [List.drop_eq_nil_of_le (by
      rw [toBytesList_length]
      exact le_rfl), List.flatMap_nil]
    exact ⟨hs, ⟨⟨h rfl, s.pos.hBounds⟩, by simp⟩, (clean_reader hs).symm⟩

  | succ k ih =>
    let i := UScalar.cast .Usize (u32 (31-k))
    have hv : i.val = 31-k := (U32.cast_Usize_val_eq _).trans (val32 (by omega))
    have hi : i.val < 32 := by omega
    have hb : k+1 < 2^32 := by omega
    have hn : (u32 k).val = k := val32 (by omega)
    have hsub : core.num.U32.wrapping_sub 31#u32 (u32 k) = ok (u32 (31-k)) := by
      rw [sub32 (show (u32 k).val ≤ 31 by omega), hn]
      rfl

    obtain ⟨⟨x, t⟩, hx, _⟩ := WP.spec_imp_exists (BitReader.bits_total r d 8#u32)
    rw [codec.digest_loop, loop.eq_1] at run
    have lt : i < 32#usize := hi
    have up := array_update_eq a i (UScalar.cast .U8 x) hi
    unfold i at lt up
    simp only [codec.digest_loop.body.eq_def d r a (u32 (k+1)), positive32 hb, ↓reduceIte, dec32 hb,
      bind_tc_ok, hsub, lift, lt, hx, Std.uncurry, up] at run

    obtain ⟨ht, hpre, hh⟩ := ih (by omega) run
    obtain ⟨hu, hc⟩ := bits_consumed hx ht (by grind)
    have he : byteToBits (UScalar.cast .U8 x).bv = field x.val 8 := by
      change x.val < 256 at hu
      have h' := (by decide +kernel : ∀ v : Fin 256, byteToBits (UScalar.cast .U8 (u32 v.val)).bv = field v.val 8) ⟨_, hu⟩
      dsimp only at h'
      rwa [← eq32 (x := x) rfl] at h'

    refine ⟨hc.clean,
      fun j hj => by rw [hpre j (by omega), toBytesList_set, List.getElem?_set, if_neg (show i.val ≠ j by omega)], fun _ => ?_⟩
    have hget := hpre (31-k) (by omega)
    have hj : 31-k < (toBytesList b).length := by
      rw [toBytesList_length]
      exact show 31-k < 32 by omega

    rw [toBytesList_set, List.getElem?_set, if_pos hv,
        if_pos (by
          rw [toBytesList_length]
          exact hi), List.getElem?_eq_getElem hj, Option.some.injEq] at hget
    rw [show 32-(k+1) = 31-k by omega, List.drop_eq_getElem_cons hj, hget, List.flatMap_cons, he, show 31-k+1 = 32-k by omega]
    exact hc.append (hh (fun _ => hc.pos.trans_le hc.reads.room.1))

theorem digest_consumed {a : Digest} (he : codec.digest r d = ok (.Ok a, s)) : Consumes d r (digestBits a) s := by
  obtain ⟨⟨t, b⟩, hl, he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  split at he <;> cases he
  exact (digest_loop (k := 32) le_rfl hl (by assumption)).2.2 (by grind)
end

end SimplicityCore.Verification.Codec
