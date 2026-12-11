/- Functional refinement of the parameterized scalar families. -/
import SimplicityCore.Verification.JetsArithmetic

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open Simplicity (BitWidth WordWidth Inputs Operands WordJet Ty lockTy sequenceTy)

namespace SimplicityCore.Verification.Jets

open simplicity_core jets.word jets.catalog

def width (v : BitWidth) : Std.U32 := UScalar.ofNat v.bits (by cases v <;> decide)

theorem width_val (v : BitWidth) : (width v).val = v.bits := rfl

theorem bits_le (v : BitWidth) : v.bits ≤ 64 := by cases v <;> decide

def widen {v : BitWidth} (x : v.Vec) : Std.U64 := ⟨x.setWidth 64⟩

def widenArgs {v : BitWidth} (args : Operands v) :=
  let (x, y, z, t) := args
  (widen x, widen y, widen z, widen t)

theorem widen_val {v : BitWidth} (x : v.Vec) : (widen x).val = x.toNat :=
  BitVec.toNat_setWidth_of_le (bits_le v)

private theorem narrow_widen {v : BitWidth} (x : v.Vec) :
    (widen x).bv.setWidth v.bits = x := by
  unfold widen; rw [BitVec.setWidth_setWidth_of_le _ (bits_le v), BitVec.setWidth_eq]

theorem widen_zero (v : BitWidth) : widen (v := v) 0 = 0#u64 := by cases v <;> rfl
private theorem widen_one (v : BitWidth) : widen (v := v) 1 = 1#u64 := by cases v <;> rfl

private theorem mask_eq (v : BitWidth) : width_mask (width v) = ok (widen (v := v) (~~~0)) := by
  cases v <;> rfl

-- The Rust output enum is untyped and may retain high bits. Relate it to
-- the typed result before touching any cells, including the two sum layouts.
inductive OutputMatches (v : BitWidth) : Output → {B : Ty} → B.Sem → Prop where
  | bit (b : Bool) : OutputMatches v (.Bit b) (Simplicity.CoreJet.ofBit b)
  | word (x : Std.U64) : OutputMatches v (.Word x) (v.write (x.bv.setWidth v.bits))
  | tagged (b : Bool) (x : Std.U64) : OutputMatches v (.Tagged b x) (B := v.tagged)
      (Simplicity.CoreJet.ofBit b, v.write (x.bv.setWidth v.bits))
  | pair (x y : Std.U64) : OutputMatches v (.Pair x y) (B := v.pair)
      (v.write (x.bv.setWidth v.bits), v.write (y.bv.setWidth v.bits))
  | lock (b : Bool) (x : Std.U64) (hv : v = .w32) : OutputMatches v (.Tagged b x) (B := lockTy)
      (if b then .inr (BitWidth.w32.write (x.bv.setWidth 32))
       else .inl (BitWidth.w32.write (x.bv.setWidth 32)))
  | disabled : OutputMatches v .Disabled (B := sequenceTy) (.inl ())
  | sequence (b : Bool) (x : Std.U64) : OutputMatches v (.Sequence b x) (B := sequenceTy)
      (.inr (if b then .inr (BitWidth.w16.write (x.bv.setWidth 16))
             else .inl (BitWidth.w16.write (x.bv.setWidth 16))))

def Computes (v : BitWidth) (f : RustM Output) {B : Ty} (b : B.Sem) :=
  ∃ out, f = ok out ∧ OutputMatches v out b

variable {v : BitWidth}

private theorem word_result (x : Std.U64) {y : v.Vec} (h : x.bv.setWidth v.bits = y) :
    Computes v (ok (.Word x)) (v.write y) := by
  subst y; exact ⟨_, rfl, .word x⟩

private theorem pair_result (x y : Std.U64) {hi lo : Nat}
    (hx : x.val = hi) (hy : y.val % 2^v.bits = lo % 2^v.bits) :
    Computes v (ok (.Pair x y)) (WordJet.limbs v hi lo) := by
  have h : y.bv.setWidth v.bits = BitVec.ofNat v.bits lo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat, hy, BitVec.toNat_ofNat]
  subst hi
  unfold WordJet.limbs
  rw [← UScalar.bv_toNat x, BitVec.ofNat_toNat, ← h]
  exact ⟨_, rfl, .pair x y⟩

private theorem add_flag (x y : v.Vec) (c : Bool) :
    let m := widen (v := v) (~~~0)
    let a := widen x
    let b := widen y
    let k : Std.U64 := ⟨BitVec.ofNat 64 c.toNat⟩
    ((⟨m.bv - b.bv⟩ : Std.U64) < a ∨
      (⟨m.bv - k.bv⟩ : Std.U64) < (⟨a.bv + b.bv⟩ : Std.U64)) ↔
      2^v.bits ≤ x.toNat + y.toNat + c.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hv : 2^v.bits ≤ 2^64 := Nat.pow_le_pow_right (by decide) (bits_le v)
  have h1 : 1 < 2^v.bits := by cases v <;> decide
  have h2 : c.toNat ≤ 1 := by cases c <;> decide
  dsimp only
  have hm : (widen (v := v) (~~~0)).val = 2^v.bits - 1 := by
    rw [widen_val, BitVec.toNat_not]; rfl
  simp only [UScalar.lt_equiv, u64_sub_val, u64_add_val, hm, widen_val]
  have hk : (⟨BitVec.ofNat 64 c.toNat⟩ : Std.U64).val = c.toNat % 2^64 := rfl
  rw [hk]
  omega

theorem add_refines (x y : v.Vec) (c : Bool) :
    Computes v (jets.word.add (widen (v := v) (~~~0)) (widen x) (widen y) c)
      (WordJet.sum v c x y) := by
  let a := widen x
  let b := widen y
  let k : Std.U64 := ⟨BitVec.ofNat _ c.toNat⟩
  have hc : (if c then ok 1#u64 else ok 0#u64) = ok k := by cases c <;> rfl
  have hf := add_flag x y c
  dsimp only at hf
  simp only [jets.word.add, u64_wrap_add, u64_wrap_sub, hc, bind_tc_ok, less]
  unfold WordJet.sum
  simp only [← hf]
  have h : (a.bv + b.bv + k.bv).setWidth v.bits = x + y + BitVec.ofNat _ c.toNat := by
    have hk : k.bv.setWidth v.bits = BitVec.ofNat _ c.toNat :=
      BitVec.setWidth_ofNat_of_le (bits_le v) _
    simp only [a, b, hk, BitVec.setWidth_add _ _ (bits_le v), narrow_widen]
  rw [← h]
  split <;> rename_i ht <;> simp only [bind_tc_ok, ht, true_or, false_or, decide_true] <;>
    exact ⟨_, rfl, .tagged _ _⟩

private theorem narrow_sub (a b : BitVec 64) :
    (a - b).setWidth v.bits = a.setWidth v.bits - b.setWidth v.bits := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.setWidth_add _ _ (bits_le v),
    BitVec.setWidth_not (bits_le v), BitVec.setWidth_ofNat_of_le (bits_le v)]

theorem subtract_refines (x y : v.Vec) (c : Bool) :
    Computes v (subtract (widen x) (widen y) c) (WordJet.difference v c x y) := by
  let a := widen x
  let b := widen y
  let k : Std.U64 := ⟨BitVec.ofNat _ c.toNat⟩
  have hc : (if c then ok 1#u64 else ok 0#u64) = ok k := by cases c <;> rfl
  have hf : (widen x < widen y ∨ (⟨(widen x).bv - (widen y).bv⟩ : Std.U64) < k) ↔
      x.toNat < y.toNat + c.toNat := by
    have hx := u64_bound (widen x)
    have hy := u64_bound (widen y)
    have h2 : c.toNat ≤ 1 := by cases c <;> decide
    have hk : k.val = c.toNat % 2^64 := rfl
    simp only [UScalar.lt_equiv, u64_sub_val, widen_val, hk] at hx hy ⊢
    omega
  have h : (a.bv - b.bv - k.bv).setWidth v.bits = x - y - BitVec.ofNat _ c.toNat := by
    have hk : k.bv.setWidth v.bits = BitVec.ofNat _ c.toNat :=
      BitVec.setWidth_ofNat_of_le (bits_le v) _
    simp only [a, b, hk, narrow_sub, narrow_widen]
  simp only [subtract, u64_wrap_sub, hc, bind_tc_ok, less, WordJet.difference]
  simp only [← hf, ← h]
  split <;> rename_i ht <;> simp only [bind_tc_ok, ht, true_or, false_or, decide_true] <;>
    exact ⟨_, rfl, .tagged _ _⟩

private theorem product_bound (x y z t m : Nat)
    (hx : x < m) (hy : y < m) (hz : z < m) (ht : t < m) :
    x*y + z + t < m*m := by
  have hxy := Nat.mul_le_mul (show x ≤ m-1 by omega) (show y ≤ m-1 by omega)
  have hm : m = (m-1)+1 := by omega
  conv_rhs => rw [hm, add_mul, mul_add, one_mul, mul_one]
  omega

private theorem carry_add (x y : Std.U64) :
    let r : Std.U64 := ⟨x.bv + y.bv⟩
    ∃ c, (if r < x then ok 1#u64 else ok 0#u64) = ok c ∧
      x.val + y.val = c.val * 2^64 + r.val := by
  intro r
  have hx := u64_bound x
  have hy := u64_bound y
  have hr : r.val = (x.val + y.val) % 2^64 := u64_add_val x y
  split
  · rename_i h; change r.val < x.val at h
    exact ⟨_, rfl, by change _ = 1 * 2^64 + r.val; omega⟩
  · rename_i h; change ¬r.val < x.val at h
    exact ⟨_, rfl, by change _ = 0 * 2^64 + r.val; omega⟩

private theorem multiply64 (x y z t : Std.U64) :
    let p := x.val*y.val + z.val + t.val
    ∃ hi lo, multiply 64#u32 x y z t = ok (.Pair hi lo) ∧
      hi.val = p / 2^64 ∧ lo.val = p % 2^64 := by
  intro p
  obtain ⟨h, l, hp, he⟩ := mul_u64_wide_refines x y
  obtain ⟨c, hc, hc'⟩ := carry_add l z
  obtain ⟨d, hd, hd'⟩ := carry_add ⟨l.bv + z.bv⟩ t
  simp only [multiply, le_refl, ↓reduceIte, hp, bind_tc_ok, uncurry, u64_wrap_add, hc, hd]
  refine ⟨_, _, rfl, ?_⟩
  have bound : p < 2^64 * 2^64 :=
    product_bound _ _ _ _ _ x.hBounds y.hBounds z.hBounds t.hBounds
  have hlt : (⟨l.bv + z.bv + t.bv⟩ : Std.U64).val < 2^64 := UScalar.hBounds _
  simp only [u64_add_val] at hc' hd' hlt ⊢
  unfold p at *
  omega

theorem multiply_refines (x y z t : v.Vec) :
    Computes v (multiply (width v) (widen x) (widen y) (widen z) (widen t))
      (WordJet.product v x y z t) := by
  by_cases h : v = .w64
  · subst v
    obtain ⟨hi, lo, he, hh, hl⟩ := multiply64 (widen x) (widen y) (widen z) (widen t)
    simp only [widen_val] at hh hl
    rw [show width .w64 = 64#u32 from rfl, he]
    apply pair_result hi lo hh
    rw [hl]; exact Nat.mod_mod _ _
  · have hv : v.bits ≤ 32 := by cases v <;> first | decide | contradiction
    have hlt : ¬width v ≥ 64#u32 := by change ¬64 ≤ v.bits; omega
    simp only [multiply, if_neg hlt, u64_wrap_mul, u64_wrap_add, bind_tc_ok,
      u64_shr_ok _ _ (Nat.lt_of_not_ge hlt)]
    let p : Std.U64 := ⟨(widen x).bv * (widen y).bv + (widen z).bv + (widen t).bv⟩
    have hp : p.val = x.toNat*y.toNat + z.toNat + t.toNat := by
      have h32 : 2^v.bits ≤ 2^32 := Nat.pow_le_pow_right (by decide) hv
      have hb := product_bound x.toNat y.toNat z.toNat t.toNat (2^32)
        (x.isLt.trans_le h32) (y.isLt.trans_le h32) (z.isLt.trans_le h32) (t.isLt.trans_le h32)
      change ((widen x).bv * (widen y).bv + (widen z).bv + (widen t).bv).toNat = _
      simp only [BitVec.toNat_add, BitVec.toNat_mul, UScalar.bv_toNat, widen_val, Nat.mod_add_mod]
      exact Nat.mod_eq_of_lt hb
    apply pair_result
    · change (p.bv >>> v.bits).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat, hp]
    · exact congrArg (· % 2^v.bits) hp

theorem div_mod_refines (x y : Std.U64) :
    ∃ q r, div_mod x y = ok (q, r) ∧ q.val = x.val / y.val ∧ r.val = x.val % y.val := by
  unfold div_mod
  split
  · rename_i h; subst y
    exact ⟨_, _, rfl, (Nat.div_zero _).symm, (Nat.mod_zero _).symm⟩
  · rename_i h
    have hy : 0 < y.val := Nat.pos_of_ne_zero fun he => h (UScalar.eq_of_val_eq he)
    obtain ⟨a, ha, ha'⟩ : ∃ z, (x / y) = ok z ∧ z.val = x.val / y.val :=
      WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)
    obtain ⟨b, hb, hb'⟩ : ∃ z, (x % y) = ok z ∧ z.val = x.val % y.val :=
      WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)
    rw [ha, bind_tc_ok, hb, bind_tc_ok]; exact ⟨_, _, rfl, ha', hb'⟩

private theorem min_eq (x y : v.Vec) :
    jets.word.min (widen x) (widen y) = ok (widen (v := v) (WordJet.smaller x y)) := by
  simp only [jets.word.min, WordJet.smaller, UScalar.lt_equiv, widen_val]; split <;> rfl

private theorem max_eq (x y : v.Vec) :
    jets.word.max (widen x) (widen y) = ok (widen (v := v) (WordJet.larger x y)) := by
  simp only [jets.word.max, WordJet.larger, UScalar.lt_equiv, widen_val]; split <;> rfl

private theorem widen_eq (x y : v.Vec) :
    decide (widen x = widen y) = (x == y) := by
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, beq_iff_eq, UScalar.eq_equiv, widen_val,
    BitVec.toNat_eq]

private theorem bit_result {a b : Bool} (h : a = b) :
    Computes v (ok (.Bit a)) (Simplicity.CoreJet.ofBit b) := by
  subst b; exact ⟨_, rfl, .bit _⟩

private theorem sequence_flag (x : BitWidth.w32.Vec) :
    (widen (v := .w32) x &&& 4194304#u64 != 0#u64) = x.getLsbD 22 := by
  rw [Bool.eq_iff_iff, bne_iff_ne, Ne, UScalar.eq_equiv]
  change ¬ ((widen (v := .w32) x).val &&& 2^22 = 0) ↔ x.toNat.testBit 22 = true
  rw [widen_val, Nat.and_two_pow]
  cases x.toNat.testBit 22 <;> decide

def wordOp : {w : BitWidth} → {i : Inputs} → {B : Ty} → WordJet w i B → WordOp
  | _, _, _, .add _ => .Add
  | _, _, _, .fullAdd _ => .FullAdd
  | _, _, _, .eq _ => .Eq
  | _, _, _, .and _ => .And
  | _, _, _, .or _ => .Or
  | _, _, _, .xor _ => .Xor
  | _, _, _, .ch _ => .Ch
  | _, _, _, .maj _ => .Maj
  | _, _, _, .subtract _ => .Subtract
  | _, _, _, .fullSubtract _ => .FullSubtract
  | _, _, _, .multiply _ => .Multiply
  | _, _, _, .fullMultiply _ => .FullMultiply
  | _, _, _, .divMod _ => .DivMod
  | _, _, _, .divide _ => .Divide
  | _, _, _, .modulo _ => .Modulo
  | _, _, _, .divides _ => .Divides
  | _, _, _, .negate _ => .Negate
  | _, _, _, .increment _ => .Increment
  | _, _, _, .fullIncrement _ => .FullIncrement
  | _, _, _, .decrement _ => .Decrement
  | _, _, _, .fullDecrement _ => .FullDecrement
  | _, _, _, .one _ => .One
  | _, _, _, .isZero _ => .IsZero
  | _, _, _, .isOne _ => .IsOne
  | _, _, _, .le _ => .Le
  | _, _, _, .lt _ => .Lt
  | _, _, _, .min _ => .Min
  | _, _, _, .max _ => .Max
  | _, _, _, .median _ => .Median
  | _, _, _, .divMod128_64 => .DivMod128
  | _, _, _, .parseLock => .ParseLock
  | _, _, _, .parseSequence => .ParseSequence
  | _, _, _, .xorXor _ => .XorXor
  | _, _, _, .complement _ => .Complement
  | _, _, _, .low _ => .Low
  | _, _, _, .high _ => .High
  | _, _, _, .all _ => .All
  | _, _, _, .some _ => .Some

theorem parse_lock_refines (x : BitWidth.w32.Vec) (y z t : BitWidth.w32.Vec) (c : Bool) :
    Computes .w32 (jets.word.eval .ParseLock (width .w32) c (widenArgs (v := .w32) (x, y, z, t)))
      (WordJet.parseLock.eval c (x, y, z, t)) := by
  simp only [jets.word.eval, widenArgs, uncurry, mask_eq, bind_tc_ok, WordJet.eval]
  have ht : decide (widen (v := .w32) x ≥ 500000000#u64) = decide (x.toNat ≥ 500000000) := by
    simp only [ge_iff_le, UScalar.le_equiv, widen_val]; rfl
  refine ⟨_, rfl, ?_⟩
  have h := OutputMatches.lock (v := .w32) (decide (x.toNat ≥ 500000000)) (widen (v := .w32) x) rfl
  erw [ht]
  simpa only [decide_eq_true_eq, show (widen (v := .w32) x).bv.setWidth 32 = x from
    narrow_widen (v := .w32) x] using h

theorem parse_sequence_refines (x y z t : BitWidth.w32.Vec) (c : Bool) :
    Computes .w32 (jets.word.eval .ParseSequence (width .w32) c (widenArgs (v := .w32) (x, y, z, t)))
      (WordJet.parseSequence.eval c (x, y, z, t)) := by
  simp only [jets.word.eval, widenArgs, uncurry, mask_eq, bind_tc_ok, WordJet.eval, lift,
    ge_iff_le, UScalar.le_equiv, widen_val, sequence_flag, show (2147483648#u64).val = 2^31 by rfl]
  split
  · exact ⟨_, rfl, .disabled⟩
  · have h : (widen (v := .w32) x).bv.setWidth 16 = x.setWidth 16 :=
      BitVec.setWidth_setWidth_of_le x (by decide)
    rw [← h]; exact ⟨_, rfl, .sequence _ _⟩

/-- One case per operation, independent of the input layout and the cell buffers. -/
theorem eval_refines {i B} (op : WordJet v i B) (c : Bool) (args : Operands v) :
    Computes v (jets.word.eval (wordOp op) (width v) c (widenArgs args)) (op.eval c args) := by
  rcases args with ⟨x, y, z, t⟩
  cases op
  case parseLock => exact parse_lock_refines _ _ _ _ _
  case parseSequence => exact parse_sequence_refines _ _ _ _ _
  all_goals dsimp only [widenArgs]
  all_goals simp only [wordOp, jets.word.eval, uncurry, mask_eq, bind_tc_ok, lift,
    WordJet.eval, less, min_eq, max_eq]
  case add | fullAdd => exact add_refines x y c
  case subtract | fullSubtract => exact subtract_refines x y c
  case multiply | fullMultiply => exact multiply_refines x y z t
  case increment w => rw [← widen_one w.bit]; exact add_refines _ _ _
  case fullIncrement w => rw [← widen_zero w.bit]; exact add_refines _ _ _
  case decrement w => rw [← widen_one w.bit]; exact subtract_refines _ _ _
  case fullDecrement w => rw [← widen_zero w.bit]; exact subtract_refines _ _ _
  case negate w => rw [← widen_zero w.bit]; exact subtract_refines _ _ _
  case divMod | divide | modulo =>
    obtain ⟨q, r, he, hq, hr⟩ := div_mod_refines (widen x) (widen y)
    simp only [widen_val] at hq hr
    simp only [he, bind_tc_ok, uncurry]
    first
    | exact pair_result _ _ hq (by rw [hr])
    | apply word_result; rw [← hq, ← UScalar.bv_toNat, BitVec.ofNat_toNat]
    | apply word_result; rw [← hr, ← UScalar.bv_toNat, BitVec.ofNat_toNat]
  case divMod128_64 =>
    obtain ⟨q, r, he, hv⟩ := div_mod_128_64_refines (widen x) (widen y) (widen z)
    simp only [widen_val] at hv
    simp only [he, bind_tc_ok, uncurry, ← hv]
    exact pair_result _ _ rfl rfl
  case divides =>
    obtain ⟨q, r, he, _, hr⟩ := div_mod_refines (widen y) (widen x)
    simp only [he, bind_tc_ok, uncurry]
    apply bit_result
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, beq_iff_eq, UScalar.eq_equiv, hr, widen_val]; rfl
  case eq | all => exact bit_result (widen_eq _ _)
  case isZero w => exact bit_result (widen_zero w.bit ▸ widen_eq x 0)
  case isOne w => exact bit_result (widen_one w.bit ▸ widen_eq x 1)
  case some =>
    apply bit_result
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Ne, UScalar.eq_equiv, widen_val, BitVec.toNat_eq]; rfl
  case le | lt =>
    apply bit_result; simp only [UScalar.le_equiv, UScalar.lt_equiv, widen_val]
  case min | max | median | high => exact word_result _ (narrow_widen _)
  case low => exact word_result _ (BitVec.setWidth_ofNat_of_le (bits_le v) 0)
  case one w => exact word_result _ (BitVec.setWidth_ofNat_of_le (bits_le w.bit) 1)
  all_goals
    apply word_result
    simp only [UScalar.bv_and, UScalar.bv_xor, UScalar.bv_not, UScalar.bv_or,
      BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor,
      BitVec.setWidth_not (show v.bits ≤ UScalarTy.U64.numBits from bits_le v), narrow_widen]

end SimplicityCore.Verification.Jets
