/- Bit-granular SHA-256. The continuation invariant permits arbitrary
additional bits and bytes, including the final length trailer. -/
import SimplicityCore.Verification.CodecWord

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
    · rw [List.flatMap_cons,List.getElem?_append_right (by change 8 ≤ i; omega)]
      change (bs.flatMap byteToBits)[i-8]? = _
      rw [ih,show i/8 = (i-8)/8+1 by omega,List.getElem?_cons_succ,show (i-8)%8=i%8 by omega]

private theorem unpack_empty : unpack (Array.repeat 64#usize 0#u8) = List.replicate 512 false := by
  rw [unpack,toBytesList_repeat]; rfl

private theorem fill (b : Block) (xs : List Bool) (h : xs.length < 512)
    (hb : unpack b = xs ++ List.replicate (512-xs.length) false)
    (i : Std.Usize) (hi : i.val = xs.length / 8) (hidx : i.val < b.val.length) :
    unpack (b.set i (b.val[i.val]'hidx ||| mask xs.length)) =
      (xs ++ [true]) ++ List.replicate (511-xs.length) false := by
  have hy : (xs ++ [true]) ++ List.replicate (511-xs.length) false =
      (unpack b).set xs.length true := by
    rw [hb,List.set_append_right _ _ (le_refl _),Nat.sub_self,
      show 512-xs.length=511-xs.length+1 by omega,List.replicate_succ]
    simp
  rw [hy]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set, hb,List.length_append,List.length_replicate]
  rw [← hb,unpack,unpack,toBytesList_set,unpack_get,unpack_get,List.getElem?_set]
  have hlen : i.val < (toBytesList b).length := by rw [toBytesList_length]; change i.val < 64; omega
  rw [if_pos hlen]
  by_cases he : i.val = j/8
  · rw [if_pos he, ← he,List.getElem?_eq_getElem hlen,Option.map_some,Option.map_some]
    have hm : (mask xs.length).bv.getLsbD (7-j%8) = decide (j = xs.length) := by
      have aux : ∀ a b : Fin 8,
          (128#8 >>> a.val).getLsbD (7-b.val) = decide (a.val = b.val) := by decide +kernel
      exact (aux ⟨xs.length%8,by omega⟩ ⟨j%8,by omega⟩).trans (by simp; omega)
    simp only [toBytesList,List.getElem_map]
    change some (((b.val[i.val]'hidx).bv ||| (mask xs.length).bv).getLsbD (7-j%8)) = _
    rw [BitVec.getLsbD_or,hm,if_pos (show xs.length < xs.length+(512-xs.length) by omega)]
    by_cases hj : xs.length = j
    · rw [if_pos hj,decide_eq_true hj.symm,Bool.or_true]
    · rw [if_neg hj,decide_eq_false (Ne.symm hj),Bool.or_false]
  · rw [if_neg he,if_neg (by omega)]

def Buffered (bits : List Bool) (h : codec.BitHash) : Prop :=
  h.len.val = bits.length ∧ ∃ xs : List Bool, xs.length = bits.length%512 ∧
    unpack h.block = xs ++ List.replicate (512-xs.length) false ∧
    ∀ more suffix, absorb iv (bitsToBytes (bits ++ more) ++ suffix) =
      absorb (toHash256 h.state) (bitsToBytes (xs ++ more) ++ suffix)

theorem buffered_empty : Buffered [] ⟨sha256.IV,Array.repeat 64#usize 0#u8,0#u32⟩ := by
  refine ⟨rfl,[],rfl,unpack_empty,fun more suffix => ?_⟩
  rw [iv_refines]

private def index (n : Std.U32) := UScalar.cast .Usize
  ((⟨n.bv.ushiftRight (3#u32).val⟩ : Std.U32) &&& 63#u32)

private theorem index_val (n : Std.U32) : (index n).val = n.val%512/8 := by
  rw [index,U32.cast_Usize_val_eq,UScalar.val_and]
  change (n.bv >>> 3).toNat &&& (2^6-1) = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,UScalar.bv_toNat,
      Nat.and_two_pow_sub_one_eq_mod]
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
    ∃ out, bufferedByte b n (u32 bit.toNat) = ok out ∧
      unpack out = (xs ++ [bit]) ++ List.replicate (511-xs.length) false := by
  have hl : xs.length < 512 := by omega
  cases bit
  · refine ⟨b,rfl,?_⟩
    rw [hb,show 512-xs.length=511-xs.length+1 by omega,List.replicate_succ]; simp
  · have hi : index n < 64#usize := by
      change (index n).val < 64; rw [index_val]; omega
    have hm : mask n.val = mask xs.length := by unfold mask; rw [show n.val%8 = xs.length%8 by omega]
    unfold bufferedByte
    simp only [show (u32 true.toNat != 0#u32) = true from rfl,↓reduceIte,hi,cast64,
      mask_ok,bind_tc_ok,array_index_eq _ _ hi,array_update_eq _ _ _ hi,hm]
    exact ⟨_, rfl,fill b xs hl hb _ (by rw [index_val,hx]) _⟩

private theorem low9 (x : Std.U32) : (x &&& 511#u32).val = x.val%512 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 9

variable {bits : List Bool} {h : codec.BitHash}

theorem Buffered.push (hbuf : Buffered bits h) (bit : Bool) (hl : bits.length+1 < 2^32) :
    ∃ out, codec.BitHash.push h (u32 bit.toNat) = ok out ∧ Buffered (bits ++ [bit]) out := by
  obtain ⟨hlen,xs,hx,hb,ha⟩ := hbuf
  obtain ⟨b,hb',hf⟩ := push_byte h.block h.len bit xs (by rw [hlen,hx]) hb
  have hn : (⟨h.len.bv+(1#u32).bv⟩ : Std.U32).val = bits.length + 1 := by
    change (h.len.bv+(1#u32).bv).toNat = _
    rw [BitVec.toNat_add,UScalar.bv_toNat,hlen]
    exact Nat.mod_eq_of_lt hl
  have hm (more suffix) : absorb iv (bitsToBytes (bits ++ [bit] ++ more) ++ suffix) =
      absorb (toHash256 h.state) (bitsToBytes (xs ++ [bit] ++ more) ++ suffix) := by
    rw [List.append_assoc,List.append_assoc xs,ha]
  unfold bufferedByte index at hb'
  simp only [codec.BitHash.push,u32_shr_ok _ 3#u32 (by decide),lift,bind_tc_ok,hb',u32_wrap_add]
  split
  · rename_i he
    have hz := congrArg UScalar.val he
    rw [low9,hn] at hz
    change (bits.length+1)%512 = 0 at hz
    rw [show 511-xs.length = 0 by omega,List.replicate_zero,List.append_nil] at hf
    obtain ⟨s,hs,hs'⟩ := compress_refines h.state b
    rw [hs,bind_tc_ok]
    refine ⟨_,rfl,by rw [List.length_append]; exact hn,[],by rw [List.length_append]; exact hz.symm,unpack_empty,fun more suffix => ?_⟩
    rw [hm, ← hf, unpack, bitsToBytes_flatMap_append,List.append_assoc,
      absorb_block _ _ _ (by simp), hs',List.nil_append]
  · rename_i he
    have hz : (bits.length+1)%512 ≠ 0 := by
      intro e; apply he; apply UScalar.eq_of_val_eq; rw [low9,hn,e]; rfl
    refine ⟨_, rfl,by rw [List.length_append]; exact hn,xs ++ [bit],?_,?_,hm⟩
    · simp only [List.length_append,List.length_singleton]; omega
    · rw [hf,List.length_append,List.length_singleton,show 512-(xs.length+1) = 511-xs.length by omega]

private theorem pack_suffix (bs : List Bool) (h : bs.length%8 = 0) (zs : List Bool) :
    bitsToBytes (bs ++ zs) = bitsToBytes bs ++ bitsToBytes zs := by
  induction bs using bitsToBytes.induct with
  | case1 _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons] at h
    simp only [List.cons_append,bitsToBytes,ih (by omega)]
  | case2 bs hn =>
    match bs with
    | [] => rfl
    | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] =>
      simp at h
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl (hn _ _ _ _ _ _ _ _ _)

private theorem pack_zeros (n : Nat) (h : n%8 = 0) :
    bitsToBytes (List.replicate n false) = List.replicate (n/8) 0#8 := by
  suffices ∀ k, bitsToBytes (List.replicate (8*k) false) = List.replicate k 0#8 by
    simpa only [show 8*(n/8) = n by omega] using this (n/8)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,List.replicate_add,List.replicate_succ]
    exact congrArg (List.cons 0#8) ih

private theorem pad_block (b : Block) (xs : List Bool) (r : Nat)
    (hl : xs.length+r ≤ 512) (ha : (xs.length+r)%8=0)
    (hb : unpack b = xs ++ List.replicate (512-xs.length) false) :
    let ys := bitsToBytes (xs ++ List.replicate r false)
    toBytesList b = ys ++ List.replicate (64-ys.length) 0#8 := by
  have h := bitsToBytes_flatMap_append (toBytesList b) []
  rw [List.append_nil,show bitsToBytes [] = [] from rfl,List.append_nil] at h
  change bitsToBytes (unpack b) = _ at h
  rw [hb,show 512-xs.length = r+(512-(xs.length+r)) by omega,List.replicate_add,
    ← List.append_assoc,pack_suffix _ (by simpa),pack_zeros _ (by omega)] at h
  dsimp only
  rw [show 64-(bitsToBytes (xs ++ List.replicate r false)).length = (512-(xs.length+r))/8 by
    rw [bitsToBytes_length,List.length_append,List.length_replicate]; omega]
  exact h.symm

private theorem length_bytes (n : Std.U32) :
    u64ToBeBytes (BitVec.ofNat 64 n.val) =
      List.replicate 4 0#8 ++ Simplicity.Hash256.wordToBytes n.bv := by
  have he (k : Nat) (hk : 32 ≤ k) :
      (BitVec.ofNat 64 n.val).extractLsb' k 8 = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hn : n.val < 2^(k+j) := lt_of_lt_of_le n.hBounds
      (Nat.pow_le_pow_right (by decide) (show 32 ≤ k+j by omega))
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofNat,Nat.testBit_lt_two_pow hn,Bool.and_false]
    simp
  have hlo (k : Nat) (hk : k ≤ 24) :
      (BitVec.ofNat 64 n.val).extractLsb' k 8 = n.bv.extractLsb' k 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofNat,
      decide_eq_true (show k+j < 64 by omega),Bool.true_and]
    rfl
  rw [u64ToBeBytes,he 56 (by decide),he 48 (by decide),he 40 (by decide),he 32 (by decide),
    hlo 24 (by decide),hlo 16 (by decide),hlo 8 (by decide),hlo 0 (by decide)]
  rfl

private def flush (h : codec.BitHash) (n : Std.U32) : RustM codec.BitHash := do
  if n &&& 511#u32 ≥ 448#u32 then
    if n &&& 511#u32 != 511#u32 then
      let s ← sha256.compress h.state h.block
      ok {h with state := s, block := Array.repeat 64#usize 0#u8}
    else ok h
  else ok h

private theorem finish_padding (n : Std.U32) (hn : n.val = bits.length)
    (hb : Buffered (bits ++ [true]) h) :
    ∃ f, flush h n = ok f ∧ hashBits bits =
      absorb (toHash256 f.state) ((toBytesList f.block).take 60 ++ Simplicity.Hash256.wordToBytes n.bv) := by
  obtain ⟨_,xs,hx,hb,ha⟩ := hb
  rw [List.length_append,List.length_singleton] at hx
  let r := 7 - bits.length % 8
  let ys := bitsToBytes (xs ++ List.replicate r false)
  have hy : ys.length = (xs.length + (7 - bits.length % 8))/8 := by
    unfold ys r; rw [bitsToBytes_length,List.length_append,List.length_replicate]
  have hblock : toBytesList h.block = ys ++ List.replicate (64-ys.length) 0#8 :=
    pad_block h.block xs r (by unfold r; omega) (by unfold r; omega) hb
  have he : hashBits bits = absorb (toHash256 h.state)
      (ys ++ List.replicate ((119-bits.length/8%64)%64+4) 0#8 ++ Simplicity.Hash256.wordToBytes n.bv) := by
    change absorb iv (padBits bits) = _
    unfold padBits
    dsimp only
    rw [← hn,length_bytes,hn,List.replicate_add,List.append_assoc,ha]
    simp only [List.append_assoc,ys,r]
  rw [he,flush]
  by_cases hg : n &&& 511#u32 ≥ 448#u32 ∧ n &&& 511#u32 ≠ 511#u32
  · obtain ⟨hle,hne⟩ := hg
    rw [if_pos hle,if_pos (bne_iff_ne.mpr hne)]
    have hl : 448 ≤ bits.length%512 := by rw [← hn,← low9]; exact hle
    have hx' : bits.length%512 ≠ 511 := by
      intro e; apply hne; apply UScalar.eq_of_val_eq; rw [low9,hn,e]; rfl
    obtain ⟨s,hs,hs'⟩ := compress_refines h.state h.block
    rw [hs,bind_tc_ok]
    refine ⟨_,rfl,?_⟩
    have hz : (119-bits.length/8%64)%64+4 = (64-ys.length)+60 := by omega
    rw [hz,List.replicate_add,← List.append_assoc,← hblock,List.append_assoc,
      absorb_block _ _ _ (by simp),hs',toBytesList_repeat,List.take_replicate]
    rfl
  · have hrem : bits.length%512 < 448 ∨ bits.length%512 = 511 := by
      by_cases hlt : bits.length%512 < 448
      · exact .inl hlt
      right
      have hge : n &&& 511#u32 ≥ 448#u32 := by
        change 448 ≤ (n &&& 511#u32).val; rw [low9,hn]; omega
      have hEq := Classical.byContradiction (fun ne => hg ⟨hge,ne⟩)
      rw [← hn,← low9,hEq]; rfl
    refine ⟨h,?_,?_⟩
    · split_ifs <;> first | rfl | exact absurd ⟨by assumption,bne_iff_ne.mp (by assumption)⟩ hg
    · have hle : ys.length ≤ 60 := by omega
      rw [hblock,List.take_append,List.take_of_length_le hle,List.take_replicate,
        show min (60-ys.length) (64-ys.length) = (119-bits.length/8%64)%64+4 by
          omega]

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
  simp only [array_index_eq b 0#usize (by decide),array_index_eq b 1#usize (by decide),
    array_index_eq b 2#usize (by decide),array_index_eq b 3#usize (by decide),
    array_update_eq (n := 64#usize) _ 60#usize _ (by decide),
    array_update_eq (n := 64#usize) _ 61#usize _ (by decide),
    array_update_eq (n := 64#usize) _ 62#usize _ (by decide),
    array_update_eq (n := 64#usize) _ 63#usize _ (by decide),bind_tc_ok,WP.spec_ok,toBytesList_set]
  apply List.ext_getElem (by simp)
  intro j hj _
  by_cases h : j < 60
  · rw [List.getElem_append_left (by simp; exact h), List.getElem_take]
    simp only [List.getElem_set]
    split_ifs <;> first | rfl | scalar_tac
  · have hj' : j < 64 := by simpa using hj
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_set,List.length_take,toBytesList_length]
    have : j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [toBytesList]

theorem Buffered.finish (hbuf : Buffered bits h) (hl : bits.length+1 < 2^32) :
    ∃ out, codec.BitHash.finish h = ok out ∧ toBytesList out = (hashBits bits).toBytes := by
  obtain ⟨v,hv,hv'⟩ := hbuf.push true hl
  obtain ⟨f,hf,ha⟩ := finish_padding h.len hbuf.1 hv'
  obtain ⟨b,hb,hb'⟩ := to_be_bytes_bv h.len
  rw [show u32 true.toNat = 1#u32 from rfl] at hv
  unfold flush at hf
  apply WP.spec_imp_exists
  simp only [codec.BitHash.finish,hv,bind_tc_ok,lift,hf,hb]
  suffices ∀ m : RustM Block, m ⦃ out => toBytesList out = (toBytesList f.block).take 60 ++ toBytesList b ⦄ →
      (do let block ← m; let a ← sha256.compress f.state block; sha256.state_to_bytes a)
        ⦃ out => toBytesList out = (hashBits bits).toBytes ⦄ by
    simpa only [bind_assoc_eq] using this _ (trailer f.block b)
  intro m hm
  apply WP.spec_bind hm
  intro block hblock
  step as ⟨s,hs⟩
  step as ⟨out,ho⟩
  rw [ho,hs,ha,← hb',← hblock,← List.append_nil (toBytesList block),
    absorb_block _ _ _ (by simp),List.append_nil]
  rfl

end SimplicityCore.Verification.Codec
