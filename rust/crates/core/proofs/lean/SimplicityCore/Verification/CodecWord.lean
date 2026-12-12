/- The streaming scribe accumulator holds one completed subtree for
each set bit of the number of bits consumed. -/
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

open SimplicityCore.Verification.Merkle
open SimplicityCore.Verification.Sha256
open Simplicity (Hash256 Ty)
open Simplicity.Merkle

theorem fits_iff {n : Std.Usize} {p : Std.U64} :
    codec.fits n p = ok true ↔ p.val ≤ 8 * n.val := by
  have hn : (UScalar.cast .U64 n).val = n.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have hm : n.val < Usize.max+1 := by have := n.hBounds; simp only [Usize.max, Usize.numBits]; omega
    rcases Usize.bounds_eq with he | he <;> rw [he] at hm
    · rw [u32_max_eq] at hm; change n.val < 2^64; omega
    · rw [U64.max_eq] at hm; exact hm
  have he : (⟨p.bv.ushiftRight (3#u32).val⟩ : Std.U64).val = p.val / 8 := by
    change (p.bv >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  simp only [codec.fits, u64_shr_ok _ 3#u32 (by decide), lift, bind_tc_ok]
  have hv {x y : Std.U64} : x = y ↔ x.val = y.val :=
    ⟨congrArg UScalar.val,UScalar.eq_of_val_eq⟩
  have hz : p &&& 7#u64 = 0#u64 ↔ p.val % 8 = 0 := by
    rw [hv,UScalar.val_and]
    change p.val &&& (2^3-1) = 0 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  split_ifs with h h'
  · rw [UScalar.lt_equiv,he,hn] at h; exact iff_of_true rfl (by omega)
  · rw [hv,he,hn] at h'
    rw [ok.injEq,decide_eq_true_eq,hz]; omega
  · rw [UScalar.lt_equiv,he,hn] at h
    rw [hv,he,hn] at h'
    exact iff_of_false (by intro h; cases h) (by omega)

theorem fits_ok {n : Std.Usize} {p : Std.U64} (h : p.val ≤ 8 * n.val) :
    codec.fits n p = ok true := fits_iff.mpr h

theorem reserve_ok {d : Bytes} {p : Nat} {w : Std.U32} (h : Room d p w.val) :
    codec.BitReader.reserve (reader p) w d = ok (true,reader p) := by
  obtain ⟨ha,hb⟩ := h
  have he : (⟨(u64 p).bv + (UScalar.cast .U64 w).bv⟩ : Std.U64).val = p+w.val := by
    change ((u64 p).bv + (UScalar.cast .U64 w).bv).toNat = _
    rw [BitVec.toNat_add,UScalar.bv_toNat,UScalar.bv_toNat,U32.cast_U64_val_eq,val64 (by omega)]
    exact Nat.mod_eq_of_lt hb
  have hle : ¬ (⟨(u64 p).bv + (UScalar.cast .U64 w).bv⟩ : Std.U64) < u64 p := by
    rw [UScalar.lt_equiv,he,val64 (by omega)]; omega
  simp only [codec.BitReader.reserve,reader,lift,bind_tc_ok,u64_wrap_add,hle,↓reduceIte,
    slice_len_ok,fits_ok (n := Slice.len d) (p := ⟨(u64 p).bv + (UScalar.cast .U64 w).bv⟩)
      (by rw [he,Slice.len_val]; exact ha)]

abbrev Digest := Array Std.U8 32#usize
private abbrev Tree := Array Digest 32#usize

private def slot (t : Tree) (k : Nat) : Hash256 :=
  bytesToHash256 (t.val[k]?.getD (Array.repeat 32#usize 0#u8))

/-- Insert a subtree of height k at index i. An odd index consumes
its left sibling and carries the new parent to the next level. -/
private inductive Insert (t : Tree) : Nat → Nat → Hash256 → Tree → Prop where
  | stop {k i h out} : i % 2 = 0 → slot out k = h →
      (∀ j, k < j → slot out j = slot t j) → Insert t k i h out
  | merge {k i h out} : i % 2 ≠ 0 →
      Insert t (k+1) (i/2) (cmrPair (slot t k) h) out → Insert t k i h out

private theorem Insert.congr {k i h out t u} (a : Insert t k i h out)
    (eq : ∀ j, k ≤ j → slot u j = slot t j) : Insert u k i h out := by
  induction a with
  | stop hi he h => exact .stop hi he (fun j hj => (h j hj).trans (eq j (by omega)).symm)
  | merge hi _ ih =>
    apply Insert.merge hi
    rw [eq _ (Nat.le_refl _)]
    exact ih (fun j hj => eq j (by omega))

private theorem combine {k i l r t u out} (a : Insert t k (2*i) l u)
    (b : Insert u k (2*i+1) r out) : Insert t (k+1) i (cmrPair l r) out := by
  cases a with
  | merge => omega
  | stop _ he hp =>
    cases b with
    | stop => omega
    | merge _ hb =>
      rw [show (2*i+1)/2 = i by omega, he] at hb
      exact hb.congr (fun j hj => (hp j hj).symm)

private def ix (k : Nat) := UScalar.cast .Usize (u32 k)

private theorem ix_val {k : Nat} (hk : k < 32) : (ix k).val = k := by
  rw [ix, U32.cast_Usize_val_eq, val32 (by omega)]

private theorem get_slot (t : Tree) {k : Nat} (hk : k < 32) :
    ∃ a, Array.index_usize t (ix k) = ok a ∧ bytesToHash256 a = slot t k := by
  have hi : (ix k).val < (32#usize).val := by rw [ix_val hk]; exact hk
  rw [array_index_eq _ _ hi,slot,List.getElem?_eq_getElem (by rw [t.property]; exact hk)]
  simp only [ix_val hk,Option.getD_some]
  exact ⟨_,rfl,rfl⟩

private theorem set_slot (t : Tree) {k : Nat} (hk : k < 32) (a : Digest) :
    slot (t.set (ix k) a) k = bytesToHash256 a ∧
    ∀ j, k < j → slot (t.set (ix k) a) j = slot t j := by
  have ht : k < t.val.length := by rw [t.property]; exact hk
  simp only [slot,Array.set_val_eq,ix_val hk,List.getElem?_set]
  constructor
  · simp only [↓reduceIte, ht, Option.getD_some]
  · intro j hj; rw [if_neg (Nat.ne_of_lt hj)]

private def carry (t : Tree) (left : Nat) (i : Std.U32) (h : Digest) :=
  codec.word_cmr_loop0_loop0 t i h (u32 left)

private theorem carry_spec (t : Tree) (left : Nat) (i : Std.U32) (h : Digest)
    (hl : left ≤ 31) (hs : i.val < 2^left) :
    ∃ a j, carry t left i h = ok (a,u32 (31-j)) ∧ j < 32 ∧
      Insert t (31-left) i.val (bytesToHash256 h) (t.set (ix j) a) := by
  induction left generalizing i h with
  | zero =>
    have he : i.val = 0 := by omega
    have hw := set_slot t (k := 31) (by decide) h
    refine ⟨h,31,?_,by decide,.stop (by omega) hw.1 hw.2⟩
    rw [carry,codec.word_cmr_loop0_loop0,loop.eq_1]
    rfl
  | succ left ih =>
    have hb : left+1 < 2^32 := by omega
    have hk : 31-(left+1) < 32 := by omega
    have hv : (i &&& 1#u32).val = i.val % 2 := by
      rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [carry, codec.word_cmr_loop0_loop0,loop.eq_1]
    simp only [codec.word_cmr_loop0_loop0.body.eq_def t i h (u32 (left+1)),
      positive32 hb,↓reduceIte,lift,bind_tc_ok]
    split_ifs with he
    · have hw := set_slot t hk h
      refine ⟨h,_,?_,hk,.stop ?_ hw.1 hw.2⟩
      · rw [Nat.sub_sub_self hl]
      · rw [← hv,he]; rfl
    · have hx : i.val % 2 ≠ 0 := fun e => he (UScalar.eq_of_val_eq (hv.trans e))
      have hlev : core.num.U32.wrapping_sub 30#u32 (u32 left) = ok (u32 (31-(left+1))) := by
        have hv' := val32 (n := left) (by omega)
        rw [sub32 (by rw [hv']; change left ≤ 30; omega),hv',
          show (30#u32).val-left = 31-(left+1) by change 30-left = _; omega]
      have hj : ix (31-(left+1)) < 32#usize := by
        rw [UScalar.lt_equiv,ix_val hk]; exact hk
      obtain ⟨b,hget,heq⟩ := get_slot t hk
      obtain ⟨c,hc,hc'⟩ := cmr_pair_refines b h
      have hi' : (u32 (i.val >>> (1#u32).val)).val = i.val / 2 :=
        val32 (lt_of_le_of_lt (Nat.div_le_self i.val 2) i.hBounds)
      rw [Nat.pow_succ] at hs
      obtain ⟨a,j,ha,hj',ha'⟩ := ih (u32 (i.val >>> (1#u32).val)) c (by omega)
        (by rw [hi']; omega)
      rw [hi',bytesToHash256_of_toBytesList hc',heq,show 31-left = 31-(left+1)+1 by omega] at ha'
      refine ⟨a,j,?_,hj',.merge hx ha'⟩
      unfold ix at hget hj
      simp only [dec32 hb,bind_tc_ok,hlev,hj,↓reduceIte,hget,hc,shr32 (k := 1#u32) (by decide)]
      exact ha

private def run (d : Bytes) (off width : Nat) (z o : Digest) (t : Tree) (b : Nat) :=
  codec.word_cmr_loop0 d (u32 width) (reader (off+b)) z o t (u32 (width-b))

variable {d : Bytes} {off width : Nat} {z o : Digest}

private theorem run_bit (t : Tree) {b : Nat} (hb : b < width) (hw : width ≤ 2^31)
    {bit : Bool} (hr : Reads d (off+b) [bit]) :
    ∃ out, run d off width z o t b = run d off width z o out (b+1) ∧
      Insert t 0 b (bytesToHash256 (if bit then o else z)) out := by
  let a := if bit then o else z
  have hv : (u32 b).val = b := val32 (by omega)
  obtain ⟨v,j,hc,hj,ho⟩ := carry_spec t 31 (u32 b) a (by decide) (by rw [hv]; omega)
  rw [hv] at ho
  refine ⟨t.set (ix j) v, ?_, ho⟩
  let left := width-(b+1)
  have hl : width-b = left+1 := by unfold left; omega
  have hsmall : left+1 < 2^32 := by omega
  have hsub : core.num.U32.wrapping_sub (u32 width) (u32 (left+1)) = ok (u32 b) := by
    rw [sub32 (by rw [val32 hsmall,val32 (by omega)]; omega),val32 hsmall,
      val32 (by omega),show width-(left+1) = b by omega]
  have hix : core.num.U32.wrapping_sub 31#u32 (u32 (31-j)) = ok (u32 j) := by
    rw [sub32 (by rw [val32 (by omega)]; change 31-j ≤ 31; omega),
        val32 (by omega),show (31#u32).val = 31 from rfl,Nat.sub_sub_self (by omega)]
  have hsel : (if u32 bit.toNat = 0#u32 then ok z else ok o) = ok a := by cases bit <;> rfl
  have hlt : ix j < 32#usize := by rw [UScalar.lt_equiv,ix_val hj]; exact hj
  have ht := array_update_eq t _ v hlt
  unfold ix at hlt ht
  unfold carry at hc
  rw [show u32 31 = 31#u32 from rfl] at hc
  rw [run,hl,codec.word_cmr_loop0,loop.eq_1]
  simp only [codec.word_cmr_loop0.body.eq_def _ _ _ _ _ t (u32 (left+1)),positive32 hsmall,
    ↓reduceIte,hsub,bind_tc_ok,dec32 hsmall,read_bit hr,Std.uncurry,hsel,hc,hix,lift,hlt,ht,
    Nat.add_assoc]
  rfl

/-- Consume any aligned dyadic block. Its left half stops at the free
slot just below this height and its right half carries through it. -/
private theorem run_block (room : Room d off width) (hw : width ≤ 2^31)
    (hz : bytesToHash256 z = cmrInjl cmrUnit) (ho : bytesToHash256 o = cmrInjr cmrUnit)
    (k i : Nat) (w : BitVec (2^k)) (t : Tree)
    (hb : i*2^k + 2^k ≤ width)
    (hr : ∀ j, j < 2^k → bitAt d (off+i*2^k+j) = w.getLsbD (2^k-1-j)) :
    ∃ out, run d off width z o t (i*2^k) = run d off width z o out (i*2^k+2^k) ∧
      Insert t k i (scribeWordCmr k w) out := by
  induction k generalizing i t with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hb hr ⊢
    have hr' : Reads d (off+i) [w.getLsbD 0] := by
      refine ⟨?_,fun j hj => ?_⟩
      · change Room d (off+i) 1; unfold Room at *; constructor <;> omega
      · obtain rfl : j = 0 := by simp at hj; omega
        exact hr 0 (by decide)
    obtain ⟨out,he,hi⟩ := run_bit (z := z) (o := o) t hb hw hr'
    refine ⟨out,he,?_⟩
    rw [scribeWordCmr]
    split_ifs at hi ⊢ <;> first | (rw [ho] at hi; exact hi) | (rw [hz] at hi; exact hi)
  | succ k ih =>
    have hp : i*2^(k+1) = 2*i*2^k := by rw [Nat.pow_succ]; ring
    have hq : (2*i+1)*2^k = i*2^(k+1) + 2^k := by rw [hp,Nat.add_mul,Nat.one_mul]
    have hw' : 2^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ,Nat.mul_two]
    obtain ⟨u,h1,a⟩ := ih (2*i) (w.extractLsb' (2^k) (2^k)) t (by
      rw [←hp]
      exact le_trans (Nat.add_le_add_left (by rw [hw']; exact Nat.le_add_right _ _) _) hb) (by
      intro j hj
      rw [← hp,hr _ (by rw [hw']; omega),BitVec.getLsbD_extractLsb',decide_eq_true (by omega),Bool.true_and]
      congr 1; rw [hw']; omega)
    obtain ⟨out,h2,b⟩ := ih (2*i+1) (w.extractLsb' 0 (2^k)) u (by
      rw [hq, Nat.add_assoc, ← hw']; exact hb) (by
      intro j hj
      rw [hq,show off+(i*2^(k+1)+2^k)+j = off+i*2^(k+1)+(2^k+j) by omega,
        hr _ (by rw [hw']; omega),BitVec.getLsbD_extractLsb',decide_eq_true (by omega),Bool.true_and]
      congr 1; rw [hw']; omega)
    refine ⟨out,?_,combine a b⟩
    rw [← hp] at h1
    rw [hq,show i*2^(k+1)+2^k+2^k = i*2^(k+1)+2^(k+1) by rw [Nat.add_assoc, ← hw']] at h2
    exact h1.trans h2

private theorem word_type (n k : Nat) (a : Digest) (ht : bytesToHash256 a = typeRoot (.word k))
    (hn : n < 32) :
    ∃ out, codec.word_cmr_loop1 a (u32 n) = ok out ∧
      bytesToHash256 out = typeRoot (.word (k+n)) := by
  induction n generalizing k a with
  | zero =>
    refine ⟨a,?_,ht⟩
    rw [codec.word_cmr_loop1,loop.eq_1]; rfl
  | succ n ih =>
    obtain ⟨b,hb,hb'⟩ := tmr_prod_refines a a
    have he : bytesToHash256 b = typeRoot (.word (k+1)) := by
      rw [bytesToHash256_of_toBytesList hb',ht,Ty.word,typeRoot]
    obtain ⟨out,ho,hs⟩ := ih (k+1) b he (by omega)
    refine ⟨out,?_,by rw [hs,show k+1+n = k+(n+1) by omega]⟩
    rw [codec.word_cmr_loop1,loop.eq_1]
    have h : n+1 < 2^32 := by omega
    simp only [codec.word_cmr_loop1.body.eq_def a (u32 (n+1)),positive32 h,↓reduceIte,
      dec32 h,bind_tc_ok,hb]
    exact ho

private theorem stream_word {k : Nat} (w : BitVec (2^k)) (t : Tree)
    (hk : k < 32) (room : Room d off (2^k))
    (hz : bytesToHash256 z = cmrInjl cmrUnit) (ho : bytesToHash256 o = cmrInjr cmrUnit)
    (hr : ∀ j, j < 2^k → bitAt d (off+j) = w.getLsbD (2^k-1-j)) :
    ∃ out a, codec.word_cmr_loop0 d (u32 (2^k)) (reader off) z o t (u32 (2^k)) = ok out ∧
      Array.index_usize out (ix k) = ok a ∧ bytesToHash256 a = scribeWordCmr k w := by
  obtain ⟨out,he,hi⟩ := run_block room (Nat.pow_le_pow_right (by decide) (by omega)) hz ho k 0 w t
    (by simp) (by simpa)
  obtain ⟨a,ha,hs⟩ := get_slot out hk
  refine ⟨out,a,?_,ha,hs.trans ?_⟩
  · simp only [run,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.sub_zero,Nat.sub_self] at he
    rw [he,codec.word_cmr_loop0,loop.eq_1]; rfl
  · cases hi with
    | stop _ he => exact he
    | merge => contradiction

theorem cast64 (x : Std.U32) : UScalar.cast .U64 x = u64 x.val := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_U64_val_eq,val64 (lt_trans x.hBounds (by decide))]

theorem pow32 {n : Std.U32} (h : n.val < 32) :
    (1#u32 <<< n) = ok (u32 (2^n.val)) := by
  rw [shl32 _ _ h]
  congr 1
  apply eq32
  change (1#32 <<< n.val).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change 1 * 2^n.val % 2^32 = _
  rw [Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

/-- All 32 exponents, including 31. The bit offset need not be byte aligned. -/
theorem word_cmr_refines (n pos : Std.U32) (w : BitVec (2^n.val))
    (hn : n.val < 32) (hfit : pos.val + 2^n.val ≤ 8 * d.length)
    (hr : CellsMatch d pos.val (Simplicity.BitMachine.encode ((Ty.wordEquiv n.val).invFun w))) :
    ∃ out, codec.word_cmr n d pos = ok (.Ok out) ∧ toBytesList out = (wordCmr n.val w).toBytes := by
  have hw : 2^n.val < 2^32 := Nat.pow_lt_pow_right (by decide) hn
  have room : Room d pos.val (2^n.val) := ⟨hfit,by have : pos.val < 2^32 := pos.hBounds; omega⟩
  obtain ⟨u,hu,hu'⟩ := tmr_unit_refines
  obtain ⟨t,ht,ht'⟩ := tmr_sum_refines u u
  obtain ⟨a,ha,ha'⟩ := cmr_unit_refines
  obtain ⟨z,hz,hz'⟩ := cmr_injl_refines a
  obtain ⟨o,ho,ho'⟩ := cmr_injr_refines a
  rw [bytesToHash256_of_toBytesList ha'] at hz' ho'
  rw [bytesToHash256_of_toBytesList hu'] at ht'
  obtain ⟨out,s,he,hs,hs'⟩ := stream_word w (Array.repeat _ (Array.repeat _ 0#u8)) hn room
    (bytesToHash256_of_toBytesList hz') (bytesToHash256_of_toBytesList ho')
    ((cellsMatch_word_iff ..).mp hr)
  obtain ⟨t',ht1,ht2⟩ := word_type n.val 0 t (bytesToHash256_of_toBytesList ht') hn
  obtain ⟨h,hh,hh'⟩ := ihr_finalize_refines s u t'
  obtain ⟨v,hv,hv'⟩ := cmr_jet_refines (u64 (2^n.val)) h
  have hres := reserve_ok (w := u32 (2^n.val)) (d := d) (p := pos.val) (by rw [val32 hw]; exact room)
  rw [reader] at hres
  unfold ix at hs
  rw [← eq32 (x := n) rfl] at ht1 hs
  refine ⟨v,?_,?_⟩
  · have hn' : ¬ n ≥ 32#u32 := Nat.not_le.mpr hn
    simp only [codec.word_cmr, hn', ↓reduceIte, lift, bind_tc_ok, and31 hn, pow32 hn,
      cast64,codec.BitReader.new,hres,Std.uncurry,hu,ht,ha,hz,ho,val32 hw]
    unfold reader at he
    rw [he,bind_tc_ok,ht1,bind_tc_ok,hs,bind_tc_ok,hh,bind_tc_ok,hv,bind_tc_ok]
  · rw [hs', bytesToHash256_of_toBytesList hu',ht2,Nat.zero_add] at hh'
    rw [hv', bytesToHash256_of_toBytesList hh']
    rfl

end SimplicityCore.Verification.Codec
