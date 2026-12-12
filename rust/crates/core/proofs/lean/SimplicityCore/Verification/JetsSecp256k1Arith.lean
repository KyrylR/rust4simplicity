/- Algebraic specification and functional refinement of secp256k1 field and scalar jets. -/
import SimplicityCore.Verification.Secp256k1Arith
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

open Simplicity

namespace SimplicityCore.Verification.Jets.Secp

/-! ### Binary exponentiation

The specification and the extracted loop use the same step on an exponent
prefix. We also use it to check the primality witnesses below. -/

private theorem advance (x m e : Nat) :
    let y := x^(e / 2) % m
    let s := y*y % m
    (if e % 2 = 0 then s else s*x % m) = x^e % m := by
  dsimp only
  have h := Nat.mod_modEq (x ^ (e / 2)) m
  split
  · exact (h.mul h).trans (by rw [← pow_add, show e / 2 + e / 2 = e by omega])
  · rw [Nat.mod_mul_mod]
    exact ((h.mul h).mul (Nat.ModEq.refl x)).trans
      (by rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega])

theorem powMod_eq (m x bits e : Nat) (he : e < 2 ^ bits) :
    powMod m x bits e = x ^ e % m := by
  induction bits generalizing e with
  | zero =>
    have : e = 0 := by omega
    rw [this, powMod, pow_zero]
  | succ k ih =>
    rw [pow_succ] at he
    rw [powMod, ih _ (by omega)]
    exact advance x m e

/-! ### Pratt certificates

Each row supplies a generator and the complete prime factorization of m - 1.
All witness tests use bounded binary exponentiation in the kernel. -/

private abbrev Factor := {q : Nat // q.Prime}

private theorem factor_mem (fs : List Factor) {q : Nat} (hq : q.Prime)
    (hd : q ∣ (fs.map Subtype.val).prod) : ⟨q, hq⟩ ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons a fs ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    exact List.mem_cons.mpr (hd.imp (fun h => Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq hq a.property).mp h)) ih)

private theorem pratt (m a : Nat) (fs : List Factor)
    (check : 1 < m ∧ m - 1 = (fs.map Subtype.val).prod ∧
      powMod m a (m.log2 + 1) (m - 1) = 1 ∧
      fs.all (fun q => powMod m a (m.log2 + 1) ((m - 1) / q.val) != 1) = true) : m.Prime := by
  obtain ⟨hm, hprod, hpow, hall⟩ := check
  have test (e : Nat) (he : e ≤ m) : (a : ZMod m) ^ e = 1 ↔ powMod m a (m.log2 + 1) e = 1 := by
    rw [powMod_eq _ _ _ _ (lt_of_le_of_lt he Nat.lt_log2_self), ← Nat.cast_pow,
      ← Nat.cast_one (R := ZMod m),
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hm]
  apply lucas_primality m a ((test _ (by omega)).mpr hpow)
  intro q hq hd
  rw [hprod] at hd
  have h := List.all_eq_true.mp hall _ (factor_mem _ hq hd)
  exact (test _ (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))).not.mpr
    (bne_iff_ne.mp h)

private def leaf (q : Nat) (h : Nat.Prime q := by norm_num) : Factor := ⟨q, h⟩

private def q13441 : Factor :=
  ⟨13441, pratt _ 11
    [leaf 2, leaf 2, leaf 2, leaf 2, leaf 2, leaf 2, leaf 2, leaf 3, leaf 5, leaf 7] (by decide +kernel)⟩
private def q96557 : Factor := ⟨96557, pratt _ 2 [leaf 2, leaf 2, leaf 101, leaf 239] (by decide +kernel)⟩
private def q20113 : Factor :=
  ⟨20113, pratt _ 10
    [leaf 2, leaf 2, leaf 2, leaf 2, leaf 3, leaf 419] (by decide +kernel)⟩
private def q12067 : Factor :=
  ⟨1206781, pratt _ 10
    [leaf 2, leaf 2, leaf 3, leaf 5, q20113] (by decide +kernel)⟩
private def q72406 : Factor := ⟨7240687, pratt _ 3 [leaf 2, leaf 3, q12067] (by decide +kernel)⟩
private def q41201 : Factor :=
  ⟨41201, pratt _ 3
    [leaf 2, leaf 2, leaf 2, leaf 2, leaf 5, leaf 5, leaf 103] (by decide +kernel)⟩
private def q10759 : Factor :=
  ⟨107590001, pratt _ 3
    [leaf 2, leaf 2, leaf 2, leaf 2, leaf 5, leaf 5, leaf 5, leaf 5, leaf 7, leaf 29, leaf 53]
    (by decide +kernel)⟩
private def q25551 : Factor :=
  ⟨255515944373312847190720520512484175977, pratt _ 3
    [leaf 2, leaf 2, leaf 2, leaf 7, leaf 7, leaf 11, leaf 1627, leaf 2657, leaf 4423,
     q41201, q96557, q72406, q10759] (by decide +kernel)⟩
private def q24809 : Factor :=
  ⟨24809, pratt _ 6
    [leaf 2, leaf 2, leaf 2, leaf 7, leaf 443] (by decide +kernel)⟩
private def q13331 : Factor :=
  ⟨13331831, pratt _ 13
    [leaf 2, leaf 5, leaf 971, leaf 1373] (by decide +kernel)⟩
private def q17337 : Factor :=
  ⟨173378833005251801, pratt _ 6
    [leaf 2, leaf 2, leaf 2, leaf 5, leaf 5, leaf 2621, q24809, q13331] (by decide +kernel)⟩
private def q22149 : Factor :=
  ⟨22149492674086928081353, pratt _ 5
    [leaf 2, leaf 2, leaf 2, leaf 3, leaf 5323, q17337] (by decide +kernel)⟩
private def q13289 : Factor :=
  ⟨132896956044521568488119, pratt _ 6
    [leaf 2, leaf 3, q22149] (by decide +kernel)⟩
private def q20511 : Factor :=
  ⟨205115282021455665897114700593932402728804164701536103180137503955397371, pratt _ 10
    [leaf 2, leaf 3, leaf 5, leaf 29, leaf 29, leaf 31, leaf 7723, q13289, q25551] (by decide +kernel)⟩

theorem secpP_prime : Nat.Prime secpP :=
  pratt _ 3 [leaf 2, leaf 3, leaf 7, q13441, q20511] (by decide +kernel)

private def q44706 : Factor :=
  ⟨44706919, pratt _ 6
    [leaf 2, leaf 3, leaf 797, leaf 9349] (by decide +kernel)⟩
private def q12023 : Factor :=
  ⟨120233, pratt _ 3
    [leaf 2, leaf 2, leaf 2, leaf 7, leaf 19, leaf 113] (by decide +kernel)⟩
private def q17472 : Factor :=
  ⟨174723607534414371449, pratt _ 3
    [leaf 2, leaf 2, leaf 2, leaf 17, leaf 59, leaf 4051, q12023, q44706] (by decide +kernel)⟩
private def q46816 : Factor :=
  ⟨4681609, pratt _ 23
    [leaf 2, leaf 2, leaf 2, leaf 3, leaf 97, leaf 2011] (by decide +kernel)⟩
private def q16699 : Factor :=
  ⟨16699, pratt _ 3
    [leaf 2, leaf 3, leaf 11, leaf 11, leaf 23] (by decide +kernel)⟩
private def q85831 : Factor := ⟨85831, pratt _ 3 [leaf 2, leaf 3, leaf 5, leaf 2861] (by decide +kernel)⟩
private def q10736 : Factor :=
  ⟨107361793816595537, pratt _ 3
    [leaf 2, leaf 2, leaf 2, leaf 2, q16699, q85831, q46816] (by decide +kernel)⟩
private def q30587 : Factor :=
  ⟨305873, pratt _ 3
    [leaf 2, leaf 2, leaf 2, leaf 2, leaf 7, leaf 2731] (by decide +kernel)⟩
private def q16277 : Factor :=
  ⟨1627771, pratt _ 3
    [leaf 2, leaf 3, leaf 5, leaf 29, leaf 1871] (by decide +kernel)⟩
private def q29715 : Factor :=
  ⟨297159362677, pratt _ 2
    [leaf 2, leaf 2, leaf 3, leaf 3, leaf 11, leaf 461, q16277] (by decide +kernel)⟩
private def q28181 : Factor := ⟨28181, pratt _ 2 [leaf 2, leaf 2, leaf 5, leaf 1409] (by decide +kernel)⟩
private def q54535 : Factor :=
  ⟨545358713, pratt _ 5
    [leaf 2, leaf 2, leaf 2, leaf 41, leaf 59, q28181] (by decide +kernel)⟩
private def q29047 : Factor :=
  ⟨29047611873442575647497758179, pratt _ 2
    [leaf 2, leaf 293, q30587, q54535, q29715] (by decide +kernel)⟩
private def q34194 : Factor :=
  ⟨341948486974166000522343609283189, pratt _ 2
    [leaf 2, leaf 2, leaf 3, leaf 3, leaf 3, leaf 109, q29047] (by decide +kernel)⟩

theorem secpN_prime : Nat.Prime secpN :=
  pratt _ 7
    [leaf 2, leaf 2, leaf 2, leaf 2, leaf 2, leaf 2, leaf 3, leaf 149, leaf 631,
     q10736, q17472, q34194] (by decide +kernel)

/-! ### Field laws on canonical representatives -/

private theorem inv_mul_cancel {m : Nat} (hm : m.Prime) (hb : m < 2^256)
    (x : Nat) (hx : x % m ≠ 0) : x * powMod m x 256 (m - 2) % m = 1 := by
  letI : Fact m.Prime := ⟨hm⟩
  have hn : (x : ZMod m) ≠ 0 := fun h =>
    hx (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff x m).mp h))
  have he : (x : ZMod m) ^ (m - 1) = 1 := ZMod.pow_card_sub_one_eq_one hn
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff,
    Nat.ModEq, Nat.mod_eq_of_lt hm.one_lt] at he
  rw [powMod_eq _ _ _ _ (by omega), Nat.mul_mod_mod, ← pow_succ',
    show m - 2 + 1 = m - 1 by have := hm.two_le; omega, he]

theorem feInv_mul_cancel (x : Nat) (hx : x % secpP ≠ 0) : x * feInv x % secpP = 1 :=
  inv_mul_cancel secpP_prime (by decide) _ hx

theorem scInv_mul_cancel (k : Nat) (hk : k % secpN ≠ 0) : k * scInv k % secpN = 1 :=
  inv_mul_cancel secpN_prime (by decide) _ hk

theorem feInv_zero : feInv 0 = 0 := by decide +kernel
theorem scInv_zero : scInv 0 = 0 := by decide +kernel

theorem secpBeta_cube : secpBeta ^ 3 % secpP = 1 ∧ secpBeta % secpP ≠ 1 := by decide
theorem secpLambda_cube : secpLambda ^ 3 % secpN = 1 ∧ secpLambda % secpN ≠ 1 := by decide

theorem feSqrt_eq_some_iff (x r : Nat) :
    feSqrt x = some r ↔ r < secpP ∧ (r * r) % secpP = x % secpP ∧
      r = (x % secpP) ^ ((secpP + 1) / 4) % secpP := by
  unfold feSqrt feSqr feNorm
  rw [powMod_eq _ _ _ _ (by decide), ← Nat.pow_mod]
  simp only [beq_iff_eq, ite_eq_iff, Option.some.injEq, reduceCtorEq,
    and_false, or_false]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨Nat.mod_lt _ secpP_prime.pos, h, rfl⟩
  · rintro ⟨_, h, rfl⟩
    exact ⟨h, rfl⟩

theorem feSqrt_iff_isSquare (x : Nat) :
    (feSqrt x).isSome ↔ ∃ y : Nat, y * y % secpP = x % secpP := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, ((feSqrt_eq_some_iff x r).mp hr).2.1⟩
  rintro ⟨y, hy⟩
  -- For x = y² the candidate squared is y^(p+1) = y², including y = 0.
  letI : Fact secpP.Prime := ⟨secpP_prime⟩
  refine ⟨_, (feSqrt_eq_some_iff x _).mpr ⟨Nat.mod_lt _ secpP_prime.pos, ?_, rfl⟩⟩
  rw [← Nat.pow_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_two]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show y * y ≡ x [MOD secpP] from hy)
  rw [Nat.cast_mul, ← pow_two] at h
  rw [Nat.cast_pow, Nat.cast_pow, ← h, ← pow_mul, ← pow_mul,
    show 2 * (((secpP + 1) / 4) * 2) = secpP + 1 by decide, pow_succ, ZMod.pow_card, pow_two]

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256
open simplicity_core jets.secp256k1_arith

/-! ### Little-endian base-2³² prefixes, shared by narrow and wide arrays -/

private abbrev U := Array Std.U32 8#usize
private abbrev Wide := Array Std.U32 16#usize
private abbrev base : Nat := 2^32
private abbrev radix : Nat := base^8

variable {n : Std.Usize}

private def digit (x : Array Std.U32 n) (i : Nat) := x.val[i]?.getD 0#u32

/-- Value of the first k little-endian limbs of a narrow or wide array. -/
def low (x : Array Std.U32 n) : Nat → Nat
  | 0 => 0
  | i + 1 => low x i + base^i * (digit x i).val

/-- Canonical unsigned interpretation before any field or scalar reduction. -/
def limbsVal (x : Array Std.U32 8#usize) : Nat := low x 8

private theorem index_digit (x : Array Std.U32 n) (i : Std.Usize) (hi : i.val < n.val) :
    Array.index_usize x i = ok (digit x i.val) := by
  rw [array_index_eq _ _ hi, digit, List.getElem?_eq_getElem (by rw [x.property]; exact hi)]
  rfl

private theorem digit_set (x : Array Std.U32 n) (i : Std.Usize) (v : Std.U32) (k : Nat)
    (hi : i.val < n.val) :
    digit (x.set i v) k = if i.val = k then v else digit x k := by
  simp only [digit, Aeneas.Std.Array.set, List.getElem?_set, x.property, if_pos hi]
  split <;> rfl

private theorem low_set (x : Array Std.U32 n) (i : Std.Usize) (v : Std.U32)
    (hi : i.val < n.val) :
    low (x.set i v) (i.val + 1) = low x i.val + base^i.val * v.val := by
  have keep (k : Nat) (hk : k ≤ i.val) : low (x.set i v) k = low x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [low, low, ih (by omega), digit_set _ _ _ _ hi, if_neg (by omega)]
  rw [low, keep _ le_rfl, digit_set _ _ _ _ hi, if_pos rfl]

private theorem low_lt (x : Array Std.U32 n) (k : Nat) : low x k < base^k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have h : (digit x k).val + 1 ≤ base := (digit x k).hBounds
    rw [low, pow_succ]
    exact lt_of_lt_of_le (Nat.add_lt_add_right ih _) (by
      rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)

private theorem low_mod (x : Array Std.U32 n) {i k : Nat} (h : i ≤ k) :
    low x k % base^i = low x i := by
  induction k, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (low_lt x i)
  | succ k hk ih =>
    rw [low, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (pow_dvd_pow base hk) _), Nat.add_zero, Nat.mod_mod, ih]

private theorem digit_val (x : Array Std.U32 n) {i k : Nat} (h : i < k) :
    (digit x i).val = low x k / base^i % base := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, low_mod x h, low,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (low_lt _ _), Nat.zero_add]

private theorem bound (x : U) : limbsVal x < radix := low_lt x 8
private theorem zero_val : limbsVal ZERO = 0 := by decide +kernel
private theorem one_val : limbsVal ONE = 1 := by decide +kernel

private theorem next (i : Std.Usize) (h : i.val < 16) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  usize_add_ok (x := i) (y := 1#usize) (usize_small_le_max (by change i.val + 1 ≤ _; omega))

private theorem widen_val (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by
  change (x.bv.setWidth 64).toNat = x.val
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (show x.bv.toNat < 2^32 from x.hBounds) (by decide))]
  rfl

private theorem narrow_val (x : Std.U64) : (UScalar.cast .U32 x).val = x.val % base :=
  BitVec.toNat_setWidth _ _

private theorem shr_val (x : Std.U64) (s : Nat) :
    (UScalar.cast .U32 (⟨x.bv.ushiftRight s⟩ : Std.U64)).val = x.val / 2^s % base := by
  rw [narrow_val]
  change (x.bv >>> s).toNat % base = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem split64 (x : Std.U64) :
    (UScalar.cast .U32 x).val +
      base * (UScalar.cast .U32 (⟨x.bv.ushiftRight 32⟩ : Std.U64)).val = x.val := by
  have h : x.val < 2^64 := x.hBounds
  rw [narrow_val, shr_val, Nat.mod_eq_of_lt (show x.val / 2^32 < base by unfold base; omega)]
  exact Nat.mod_add_div _ _

private theorem plus64 (x y : Std.U64) (h : x.val + y.val < 2^64) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)

/-! ### Masked selection, equality and carries -/

theorem pick_refines (bit : Std.U32) (x y : U) (hb : bit.val ≤ 1) :
    pick bit x y = ok (if bit.val = 0 then y else x) := by
  let z := if bit.val = 0 then y else x
  let mask : Std.U32 := ⟨(0#u32).bv - bit.bv⟩
  have sel (k : Nat) :
      digit x k &&& mask ||| (digit y k &&& ~~~mask) = digit z k := by
    rcases show bit = 0#u32 ∨ bit = 1#u32 from
      (by rw [u32_eq_iff, u32_eq_iff]; change bit.val = 0 ∨ bit.val = 1; omega) with h | h
    · subst bit
      apply UScalar.eq_of_val_eq
      change ((digit x k).bv &&& 0#32 ||| ((digit y k).bv &&& ~~~0#32)).toNat = (digit y k).bv.toNat
      rw [BitVec.and_zero, BitVec.not_zero, BitVec.and_allOnes, BitVec.zero_or]
    · subst bit
      apply UScalar.eq_of_val_eq
      change ((digit x k).bv &&& BitVec.allOnes 32 |||
        ((digit y k).bv &&& ~~~(BitVec.allOnes 32))).toNat = (digit x k).bv.toNat
      rw [BitVec.and_allOnes, BitVec.not_allOnes, BitVec.and_zero, BitVec.or_zero]
  have hs : pick bit x y ⦃ fun out => out = z ⦄ := by
    unfold pick
    rw [u32_wrap_sub, bind_tc_ok]
    unfold pick_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val)
      (inv := fun (out, i) => ∀ k, k < i.val → digit out k = digit z k)
    · rintro ⟨out, i⟩ ih
      dsimp only at ih ⊢
      unfold pick_loop.body
      split
      · rename_i hi
        have h : i.val < 8 := hi
        obtain ⟨j, hj, hjv⟩ := next i (by omega)
        simp only [index_digit x i hi, index_digit y i hi, lift, bind_tc_ok,
          array_update_eq out i _ hi, hj, WP.spec_ok]
        refine ⟨?_, by omega⟩
        intro k hk
        rw [digit_set _ _ _ _ hi]
        split
        · subst k; exact sel _
        · exact ih k (by omega)
      · rename_i hi
        change ¬i.val < 8 at hi
        rw [WP.spec_ok]
        apply Subtype.ext
        apply List.ext_getElem (out.property.trans z.property.symm)
        intro k h₁ h₂
        have h := ih k (by rw [out.property] at h₁; change k < 8 at h₁; omega)
        simpa only [digit, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
          Option.getD_some] using h
    · intro k hk; exact (Nat.not_lt_zero _ hk).elim
  obtain ⟨_, h, rfl⟩ := WP.spec_imp_exists hs
  exact h

theorem equal_refines (x y : U) : equal x y = ok (limbsVal x == limbsVal y) := by
  have test (d a b : Std.U32) :
      (d ||| (a ^^^ b)).bv = 0#32 ↔ d.bv = 0#32 ∧ a.val = b.val := by
    change (d.bv ||| (a.bv ^^^ b.bv) : BitVec 32) = 0#32 ↔ _
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]; exact and_congr_right fun _ =>
      ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq h⟩
  have step (k : Nat) :
      low x (k+1) = low y (k+1) ↔ low x k = low y k ∧ (digit x k).val = (digit y k).val := by
    constructor
    · intro h
      rw [← low_mod x (Nat.le_succ k), ← low_mod y (Nat.le_succ k),
        digit_val x (Nat.lt_succ_self k), digit_val y (Nat.lt_succ_self k), h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨a, b⟩; rw [low, low, a, b]
  have hs : equal_loop x y 0#u32 0#usize ⦃ fun d => d.bv = 0#32 ↔ limbsVal x = limbsVal y ⦄ := by
    unfold equal_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val)
      (inv := fun (d, i) => i.val ≤ 8 ∧ (d.bv = 0#32 ↔ low x i.val = low y i.val))
    · rintro ⟨d, i⟩ ⟨hle, ih⟩
      unfold equal_loop.body
      dsimp only at hle ih ⊢
      split
      · rename_i hi
        have h : i.val < 8 := hi
        obtain ⟨j, hj, hjv⟩ := next i (by omega)
        simp only [index_digit x i hi, index_digit y i hi, lift, hj, bind_tc_ok, WP.spec_ok,
          hjv, test, ih, step]
        exact ⟨⟨by omega, trivial⟩, by omega⟩
      · rename_i hi
        change ¬i.val < 8 at hi
        rw [show i.val = 8 by omega] at ih
        exact (WP.spec_ok _).mpr ih
    · exact ⟨by decide, iff_of_true rfl rfl⟩
  obtain ⟨d, hd, he⟩ := WP.spec_imp_exists hs
  rw [equal, hd, bind_tc_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq, ← he]
  exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩

theorem add_refines (x y : U) :
    ∃ z t, add x y = ok (z, t) ∧ limbsVal z + radix * t.val = limbsVal x + limbsVal y := by
  have hs : add x y ⦃ fun (z, t) => limbsVal z + radix * t.val = limbsVal x + limbsVal y ⦄ := by
    unfold add add_loop
    apply loop.spec_decr_nat (measure := fun (_, _, i) => 8 - i.val)
      (inv := fun (z, t, i) => i.val ≤ 8 ∧
        low z i.val + base^i.val * t.val = low x i.val + low y i.val)
    · rintro ⟨z, t, i⟩ ⟨hle, ih⟩
      unfold add_loop.body
      dsimp only at hle ih ⊢
      split
      · rename_i hi
        have h : i.val < 8 := hi
        let a := digit x i.val
        let b := digit y i.val
        have ha : a.val < 2^32 := a.hBounds
        have hb : b.val < 2^32 := b.hBounds
        have ht : t.val < 2^32 := t.hBounds
        obtain ⟨s, hs, sv⟩ := plus64 (UScalar.cast .U64 a) (UScalar.cast .U64 b)
          (by rw [widen_val, widen_val]; omega)
        rw [widen_val, widen_val] at sv
        obtain ⟨v, hv, vv⟩ := plus64 s (UScalar.cast .U64 t) (by rw [widen_val]; omega)
        rw [sv, widen_val] at vv
        dsimp only [a, b] at hs vv
        obtain ⟨j, hj, hjv⟩ := next i (by omega)
        simp only [index_digit x i hi, index_digit y i hi, lift, bind_tc_ok, hs, hv,
          array_update_eq z i _ hi, u64_shr_ok v 32#u32 (by decide), hj, WP.spec_ok, hjv]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [low_set _ _ _ hi, low, low, pow_succ, Nat.add_assoc, Nat.mul_assoc,
          ← Nat.mul_add, show (32#u32).val = 32 by rfl, split64, vv]
        rw [Nat.add_comm _ t.val, Nat.mul_add, ← Nat.add_assoc, ih]
        ring
      · rename_i hi
        change ¬i.val < 8 at hi
        rw [show i.val = 8 by omega] at ih
        exact (WP.spec_ok _).mpr ih
    · exact ⟨by decide, rfl⟩
  obtain ⟨⟨z, t⟩, h, e⟩ := WP.spec_imp_exists hs
  exact ⟨z, t, h, e⟩

private theorem borrow64 (a b t : Std.U32) (ht : t.val ≤ 1) (s : Std.U64) (hs : s.val = b.val + t.val) :
    let v : Std.U64 := ⟨(UScalar.cast .U64 a).bv - s.bv⟩
    let d := UScalar.cast .U32 v
    let c := UScalar.cast .U32 (⟨v.bv.ushiftRight 63⟩ : Std.U64)
    c.val ≤ 1 ∧ d.val + b.val + t.val = a.val + base * c.val := by
  have ha : a.val < 2^32 := a.hBounds
  have hb : b.val < 2^32 := b.hBounds
  dsimp only
  rw [shr_val, narrow_val, show (⟨(UScalar.cast .U64 a).bv - s.bv⟩ : Std.U64).val =
      (2^64 - s.val + a.val) % 2^64 by
    rw [← widen_val a]; exact BitVec.toNat_sub _ _]
  unfold base
  omega

private theorem sub_loop_refines (x y : U) :
    ∃ z t, sub_loop x y ZERO 0#u32 0#usize = ok (z, t) ∧ t.val ≤ 1 ∧
      limbsVal z + limbsVal y = limbsVal x + radix*t.val := by
  have hs : sub_loop x y ZERO 0#u32 0#usize ⦃ fun (z, t) => t.val ≤ 1 ∧
      limbsVal z + limbsVal y = limbsVal x + radix*t.val ⦄ := by
    unfold sub_loop
    apply loop.spec_decr_nat (measure := fun (_, _, i) => 8 - i.val)
      (inv := fun (z, t, i) => i.val ≤ 8 ∧ t.val ≤ 1 ∧
        low z i.val + low y i.val = low x i.val + base^i.val * t.val)
    · rintro ⟨z, t, i⟩ ⟨hle, ht, ih⟩
      unfold sub_loop.body
      dsimp only at hle ht ih ⊢
      split
      · rename_i hi
        have h : i.val < 8 := hi
        have hb : (digit y i.val).val < 2^32 := (digit y i.val).hBounds
        obtain ⟨s, hs, sv⟩ := plus64 (UScalar.cast .U64 (digit y i.val)) (UScalar.cast .U64 t)
          (by rw [widen_val, widen_val]; omega)
        rw [widen_val, widen_val] at sv
        obtain ⟨hc, he⟩ := borrow64 (digit x i.val) (digit y i.val) t ht s sv
        obtain ⟨j, hj, hjv⟩ := next i (by omega)
        simp only [index_digit x i hi, index_digit y i hi, lift, bind_tc_ok, hs, u64_wrap_sub,
          array_update_eq z i _ hi, u64_shr_ok _ 63#u32 (by decide), hj, WP.spec_ok, hjv,
          show (63#u32).val = 63 by rfl]
        refine ⟨⟨by omega, hc, ?_⟩, by omega⟩
        rw [low_set _ _ _ hi, low, low, pow_succ]
        linear_combination ih + base^i.val * he
      · rename_i hi
        change ¬i.val < 8 at hi
        rw [show i.val = 8 by omega] at ih
        exact (WP.spec_ok _).mpr ⟨ht, ih⟩
    · exact ⟨by decide, by decide, rfl⟩
  obtain ⟨⟨z, t⟩, h, e⟩ := WP.spec_imp_exists hs
  exact ⟨z, t, h, e⟩

/-! ### Schoolbook multiplication with an initial accumulator

The inner loop owns columns i through i+j-1. The untouched suffix is
needed both for the next column and for the next row's carry slot. -/

private def Tail (t : Wide) (k : Nat) := ∀ l, k ≤ l → l < 16 → digit t l = 0#u32

private theorem seed_spec (x : U) :
    mac_loop0 x (Array.repeat 16#usize 0#u32) 0#usize ⦃ fun t =>
      low t 8 = limbsVal x ∧ Tail t 8 ⦄ := by
  unfold mac_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val)
    (inv := fun (t, i) => i.val ≤ 8 ∧ low t i.val = low x i.val ∧ Tail t i.val)
  · rintro ⟨t, i⟩ ⟨hle, ih, ht⟩
    dsimp only at hle ih ht ⊢
    unfold mac_loop0.body
    split
    · rename_i hi
      have h : i.val < 8 := hi
      have h16 : i.val < (16#usize).val := by change i.val < 16; omega
      obtain ⟨j, hj, hjv⟩ := next i h16
      simp only [index_digit x i hi, bind_tc_ok, array_update_eq t i _ h16, hj, WP.spec_ok, hjv]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [low_set _ _ _ h16, ih, low]
      · intro l hl hb
        rw [digit_set _ _ _ _ h16, if_neg (by omega)]
        exact ht _ (by omega) hb
    · rename_i hi
      change ¬i.val < 8 at hi
      rw [show i.val = 8 by omega] at ih ht
      exact (WP.spec_ok _).mpr ⟨ih, ht⟩
  · refine ⟨by decide, rfl, ?_⟩
    intro k _ h
    change (List.replicate 16 (0#u32 : Std.U32))[k]?.getD 0#u32 = _
    rw [List.getElem?_replicate, if_pos h]; rfl

private theorem column (a b d c : Std.U32) :
    ∃ p s v : Std.U64, (UScalar.cast .U64 a) * (UScalar.cast .U64 b) = ok p ∧
      p + UScalar.cast .U64 d = ok s ∧ s + UScalar.cast .U64 c = ok v ∧
      v.val = a.val * b.val + d.val + c.val := by
  have ha : a.val < 2^32 := a.hBounds
  have hb : b.val < 2^32 := b.hBounds
  have hd : d.val < 2^32 := d.hBounds
  have hc : c.val < 2^32 := c.hBounds
  have hp : a.val * b.val ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨p, he, hv⟩ := WP.spec_imp_exists (UScalar.mul_spec
    (x := UScalar.cast .U64 a) (y := UScalar.cast .U64 b)
    (by rw [widen_val, widen_val]; rw [show UScalar.max .U64 = 2^64 - 1 by simp [U64.max, U64.numBits]]; omega))
  rw [widen_val, widen_val] at hv
  obtain ⟨s, hs, sv⟩ := plus64 p (UScalar.cast .U64 d) (by rw [widen_val]; omega)
  rw [widen_val, hv] at sv
  obtain ⟨v, hu, vv⟩ := plus64 s (UScalar.cast .U64 c) (by rw [widen_val]; omega)
  rw [widen_val, sv] at vv
  exact ⟨p, s, v, he, hs, hu, vv⟩

private theorem row_spec (a b : U) (t : Wide) (i : Std.Usize) (hi : i.val < 8) :
    mac_loop1_loop0 a b t i 0#u32 0#usize ⦃ fun (z, c) =>
      low z (i.val+8) + base^(i.val+8) * c.val =
        low t (i.val+8) + base^i.val * (digit b i.val).val * limbsVal a ∧
      ∀ k, i.val + 8 ≤ k → digit z k = digit t k ⦄ := by
  unfold mac_loop1_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, j) => 8 - j.val)
    (inv := fun (z, c, j) => j.val ≤ 8 ∧
      low z (i.val+j.val) + base^(i.val+j.val) * c.val =
        low t (i.val+j.val) + base^i.val * (digit b i.val).val * low a j.val ∧
      ∀ k, i.val + j.val ≤ k → digit z k = digit t k)
  · rintro ⟨z, c, j⟩ ⟨hle, ih, ht⟩
    dsimp only at hle ih ht ⊢
    unfold mac_loop1_loop0.body
    split
    · rename_i hj
      have h : j.val < 8 := hj
      obtain ⟨k, hk, kv⟩ := usize_add_ok (x := i) (y := j) (usize_small_le_max (by omega))
      have hklt : k.val < (16#usize).val := by change k.val < 16; omega
      obtain ⟨p, s, v, hp, hs, hv, vv⟩ := column (digit a j.val) (digit b i.val) (digit z k.val) c
      obtain ⟨l, hl, lv⟩ := next j (by omega)
      simp only [index_digit a j hj, index_digit b i hi, lift, bind_tc_ok, hp, hk,
        index_digit z k hklt, hs, hv, array_update_eq z k _ hklt, u64_shr_ok v 32#u32 (by decide),
        hl, WP.spec_ok, lv, show (32#u32).val = 32 by rfl]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [← Nat.add_assoc, ← kv, low_set _ _ _ hklt, low, low, pow_succ, Nat.add_assoc,
          Nat.mul_assoc, ← Nat.mul_add, split64, vv, ht _ (by omega), kv]
        rw [Nat.add_comm _ c.val, Nat.mul_add, ← Nat.add_assoc, ih, pow_add]
        ring
      · intro r hr
        rw [digit_set _ _ _ _ hklt, if_neg (by omega)]
        exact ht _ (by omega)
    · rename_i hj
      change ¬j.val < 8 at hj
      rw [show j.val = 8 by omega] at ih ht
      exact (WP.spec_ok _).mpr ⟨ih, ht⟩
  · simp [low]

theorem mac_refines (seed a b : U) (rows : Std.Usize) (hr : rows.val ≤ 8) :
    ∃ t, mac seed a b rows = ok t ∧
      low t 16 = limbsVal seed + limbsVal a * low b rows.val := by
  have hs : mac seed a b rows ⦃ fun t =>
      low t 16 = limbsVal seed + limbsVal a * low b rows.val ⦄ := by
    unfold mac
    dsimp only
    obtain ⟨u, hu, he, ht⟩ := WP.spec_imp_exists (seed_spec seed)
    rw [hu, bind_tc_ok]
    unfold mac_loop1
    apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val)
      (inv := fun (t, i) => i.val ≤ rows.val ∧
        low t (i.val+8) = limbsVal seed + limbsVal a * low b i.val ∧ Tail t (i.val+8))
    · rintro ⟨t, i⟩ ⟨hle, ih, tail⟩
      dsimp only at hle ih tail ⊢
      have done (h : i.val = rows.val) : low t 16 = limbsVal seed + limbsVal a * low b rows.val := by
        rw [← h, ← ih]
        have same (k : Nat) (hk : i.val + 8 ≤ k) (hb : k ≤ 16) : low t k = low t (i.val + 8) := by
          induction k, hk using Nat.le_induction with
          | base => rfl
          | succ k hk ih =>
            rw [low, tail k hk (by omega), show (0#u32).val = 0 by rfl,
              Nat.mul_zero, Nat.add_zero, ih (by omega)]
        exact same _ (by omega) le_rfl
      unfold mac_loop1.body
      split
      · rename_i hi
        have h : i.val < 8 := hi
        split
        · rename_i hl
          have hl' : i.val < rows.val := hl
          obtain ⟨⟨z, c⟩, hz, hcol, hkeep⟩ := WP.spec_imp_exists (row_spec a b t i h)
          obtain ⟨k, hk, kv⟩ := usize_add_ok (x := i) (y := 8#usize)
            (usize_small_le_max (by change i.val + 8 ≤ _; omega))
          change k.val = i.val + 8 at kv
          have hklt : k.val < (16#usize).val := by change k.val < 16; omega
          obtain ⟨j, hj, jv⟩ := next i (by omega)
          simp only [hz, bind_tc_ok, hk, array_update_eq _ k _ hklt, hj]
          apply (WP.spec_ok (ControlFlow.cont (z.set k c, j))).mpr
          simp only [jv]
          refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
          · rw [show i.val + 1 + 8 = k.val + 1 by omega, low_set _ _ _ hklt, kv, hcol, ih, low]
            ring
          · intro l hl hb
            rw [digit_set _ _ _ _ hklt, if_neg (by omega), hkeep _ (by omega)]
            exact tail _ (by omega) hb
        · rename_i hl
          change ¬i.val < rows.val at hl
          exact (WP.spec_ok _).mpr (done (by omega))
      · rename_i hi
        change ¬i.val < 8 at hi
        exact (WP.spec_ok _).mpr (done (by omega))
    · exact ⟨Nat.zero_le _, by simpa only [show (0#usize).val = 0 by rfl, low, Nat.mul_zero,
        Nat.add_zero] using he, ht⟩
  exact WP.spec_imp_exists hs

/-! ### Reduction with the complement c = 2²⁵⁶ − m -/

structure Modulus (m : Nat) (c : U) (rows : Std.Usize) : Prop where
  large : 1 < m
  complement : radix = m + limbsVal c
  finalBound : radix + 2 * limbsVal c < 2 * m
  squareBound : limbsVal c * limbsVal c < 2 * radix
  rowBound : rows.val ≤ 8
  fits : low c rows.val = limbsVal c

theorem fieldMod : Modulus secpP CP 2#usize := by constructor <;> decide +kernel
theorem scalarMod : Modulus secpN CN 5#usize := by constructor <;> decide +kernel

theorem sub_refines (x y m : U) (hx : limbsVal x < limbsVal m) (hy : limbsVal y < limbsVal m) :
    ∃ z, sub x y m = ok z ∧ limbsVal z = (limbsVal x + limbsVal m - limbsVal y) % limbsVal m := by
  obtain ⟨a, t, hs, ht, ha⟩ := sub_loop_refines x y
  obtain ⟨b, d, hb, he⟩ := add_refines a m
  unfold sub
  rw [hs, bind_tc_ok]
  change ∃ z, (do let (u, _) ← add a m; pick t u a) = ok z ∧ _
  rw [hb, bind_tc_ok]
  refine ⟨_, pick_refines t b a ht, ?_⟩
  have := bound a
  have := bound b
  have := bound m
  unfold radix base at *
  split
  · rw [show limbsVal x + limbsVal m - limbsVal y = limbsVal a + limbsVal m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem or_small (a b : Std.U32) (h : a.val + b.val ≤ 1) : (a ||| b).val = a.val + b.val := by
  rcases show a = 0#u32 ∨ b = 0#u32 from
    (by rw [u32_eq_iff, u32_eq_iff]; change a.val = 0 ∨ b.val = 0; omega) with rfl | rfl
  · change (0#32 ||| b.bv).toNat = 0 + b.val
    rw [BitVec.zero_or, Nat.zero_add]; rfl
  · change (a.bv ||| 0#32).toNat = a.val + 0
    rw [BitVec.or_zero]; rfl

variable {m : Nat} {c : U} {rows : Std.Usize}

theorem reduce_refines (M : Modulus m c rows) (x : U) (t : Std.U32)
    (h : limbsVal x + radix * t.val < 2*m) :
    ∃ z, reduce x t c = ok z ∧ limbsVal z = (limbsVal x + radix * t.val) % m := by
  obtain ⟨a, b, ha, he⟩ := add_refines x c
  have hc := M.complement
  have := bound a
  have := bound x
  unfold radix base at *
  have ht : t.val + b.val ≤ 1 := by omega
  have hv := or_small t b ht
  unfold reduce
  simp only [ha, bind_tc_ok, lift]
  refine ⟨_, pick_refines (t ||| b) a x (hv.trans_le ht), ?_⟩
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem normalize (M : Modulus m c rows) (x : U) :
    ∃ z, reduce x 0#u32 c = ok z ∧ limbsVal z = limbsVal x % m := by
  have h : limbsVal x < 2*m := lt_trans (bound x) (lt_of_le_of_lt (Nat.le_add_right _ _) M.finalBound)
  simpa only [show (0#u32).val = 0 by rfl, Nat.mul_zero, Nat.add_zero] using
    reduce_refines M x 0#u32 (by simpa using h)

theorem add_mod_refines (M : Modulus m c rows) (x y : U) :
    ∃ z, add_mod x y c = ok z ∧ limbsVal z = (limbsVal x + limbsVal y) % m := by
  obtain ⟨a, ha, ea⟩ := normalize M x
  obtain ⟨b, hb, eb⟩ := normalize M y
  obtain ⟨z, t, hz, ez⟩ := add_refines a b
  rw [ea, eb] at ez
  have hm : 0 < m := Nat.lt_trans Nat.zero_lt_one M.large
  have h := reduce_refines M z t (by
    have := Nat.mod_lt (limbsVal x) hm; have := Nat.mod_lt (limbsVal y) hm; omega)
  rw [ez, ← Nat.add_mod] at h
  unfold add_mod
  simp only [ha, hb, hz, bind_tc_ok]
  exact h

private theorem halves (t : Wide) :
    ∃ a b, lo t = ok a ∧ hi t = ok b ∧ low t 16 = limbsVal a + radix * limbsVal b := by
  unfold lo hi
  simp (disch := decide) only [index_digit, bind_tc_ok]
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp [limbsVal, low, radix, base, digit, Array.make]
  ring

private theorem fold_congr (M : Modulus m c rows) (l h : Nat) :
    l + h * limbsVal c ≡ l + radix * h [MOD m] := by
  have hc : limbsVal c ≡ radix [MOD m] := by
    rw [M.complement, Nat.ModEq, Nat.add_mod_left]
  rw [Nat.mul_comm h]
  exact (Nat.ModEq.refl _).add (hc.mul (Nat.ModEq.refl _))

private theorem fold_spec (M : Modulus m c rows) (t : Wide) :
    ∃ a b u, lo t = ok a ∧ hi t = ok b ∧ mac a b c rows = ok u ∧
      low t 16 = limbsVal a + radix * limbsVal b ∧
      low u 16 = limbsVal a + limbsVal b * limbsVal c ∧ low u 16 ≡ low t 16 [MOD m] := by
  obtain ⟨a, b, ha, hb, ht⟩ := halves t
  obtain ⟨u, hu, eu⟩ := mac_refines a b c rows M.rowBound
  rw [M.fits] at eu
  exact ⟨a, b, u, ha, hb, hu, ht, eu, by rw [eu, ht]; exact fold_congr M _ _⟩

theorem mul_wide_refines (x y : U) :
    ∃ t, mul_wide x y = ok t ∧ low t 16 = limbsVal x * limbsVal y := by
  obtain ⟨t, h, e⟩ := mac_refines ZERO x y 8#usize (by decide)
  rw [zero_val, Nat.zero_add] at e
  exact ⟨t, h, e⟩

theorem mul_mod_refines (M : Modulus m c rows) (x y : U) :
    ∃ z, mul_mod x y c rows = ok z ∧ limbsVal z = limbsVal x * limbsVal y % m := by
  obtain ⟨t, ht, et⟩ := mul_wide_refines x y
  obtain ⟨a, b, u, ha, hb, hu, _, eu, cu⟩ := fold_spec M t
  obtain ⟨d, e, v, hd, he, hv, su, ev, cv⟩ := fold_spec M u
  obtain ⟨f, g, hf, hg, sv⟩ := halves v
  -- After one fold the high half is at most c. After two it is at most two.
  have h₁ : limbsVal e ≤ limbsVal c := by
    have := bound a
    have := Nat.mul_le_mul_right (limbsVal c) (Nat.le_of_lt (bound b))
    unfold radix base at *
    omega
  have h₂ : limbsVal g ≤ 2 := by
    have := bound d
    have := le_trans (Nat.mul_le_mul_right _ h₁) (Nat.le_of_lt M.squareBound)
    unfold radix base at *
    omega
  obtain ⟨w, hw, ew⟩ := mac_refines f c g 1#usize (by decide)
  have hg1 : low g (1#usize).val = limbsVal g := by
    rw [← low_mod g (show (1#usize).val ≤ 8 by decide)]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt h₂ (by decide))
  rw [hg1, Nat.mul_comm (limbsVal c)] at ew
  have cw : low w 16 ≡ low v 16 [MOD m] := by rw [ew, sv]; exact fold_congr M _ _
  have h₃ : low w 16 < 2*m := by
    rw [ew]
    exact lt_of_le_of_lt (Nat.add_le_add (bound f).le (Nat.mul_le_mul_right _ h₂)) M.finalBound
  obtain ⟨l, h, hl, _, sw⟩ := halves w
  have hh : (digit w 8).val = limbsVal h := by
    rw [digit_val w (show 8 < 16 by decide), sw,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (bound l), Nat.zero_add]
    apply Nat.mod_eq_of_lt
    have := M.complement
    unfold radix base at *
    omega
  rw [← hh] at sw
  obtain ⟨z, hz, ez⟩ := reduce_refines M l (digit w 8) (sw ▸ h₃)
  rw [← sw, show low w 16 % m = low t 16 % m from cw.trans (cv.trans cu), et] at ez
  refine ⟨z, ?_, ez⟩
  unfold mul_mod
  simp only [ht, ha, hb, hu, hd, he, hv, hf, hg, hw, hl, index_digit w 8#usize (by decide), bind_tc_ok]
  exact hz

/-! ### Fixed-work exponentiation -/

private theorem and_one (x : Std.U32) : (x &&& 1#u32).val = x.val % 2 := by
  change (x.bv &&& 1#32).toNat = _
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1

private theorem exponent_bit (e : U) (i : Nat) (hi : i < 256) :
    let x : Std.U32 := ⟨(digit e (i / 32)).bv.ushiftRight (i % 32)⟩
    (x &&& 1#u32).val = limbsVal e / 2^i % 2 := by
  dsimp only
  rw [and_one]
  change ((digit e (i / 32)).bv >>> (i % 32)).toNat % 2 = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change (digit e (i / 32)).val / 2^(i%32) % 2 = _
  rw [digit_val e (show i / 32 < 8 by omega), ← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show 2^(i%32)*2 ∣ base by
      rw [← pow_succ]; exact pow_dvd_pow 2 (by omega)),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
  unfold base
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]; rfl

theorem pow_mod_refines (M : Modulus m c rows) (x e : U) :
    ∃ z, pow_mod x e c rows = ok z ∧ limbsVal z = powMod m (limbsVal x) 256 (limbsVal e) := by
  rw [powMod_eq _ _ _ _ (bound e)]
  apply WP.spec_imp_exists
  unfold pow_mod pow_mod_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => i.val)
    (inv := fun (r, i) => i.val ≤ 256 ∧ limbsVal r = limbsVal x ^ (limbsVal e / 2^i.val) % m)
  · rintro ⟨r, i⟩ ⟨hle, ih⟩
    dsimp only at hle ih ⊢
    unfold pow_mod_loop.body
    split
    · rename_i h
      have hi : 0 < i.val := h
      have hs : ∃ j, i - 1#usize = ok j ∧ j.val = i.val - 1 :=
        WP.spec_imp_exists (by step as ⟨j, hj⟩; exact hj)
      obtain ⟨j, hj, jv⟩ := hs
      obtain ⟨s, hs, es⟩ := mul_mod_refines M r r
      obtain ⟨p, hp, ep⟩ := mul_mod_refines M s x
      obtain ⟨q, hq, qv⟩ := UScalar.div_spec j (y := 32#usize) (by decide)
      obtain ⟨k, hk, kv⟩ := WP.spec_imp_exists (UScalar.rem_spec j (y := 32#usize) (by decide))
      change q.val = j.val / 32 at qv
      change k.val = j.val % 32 at kv
      have hq8 : q.val < (8#usize).val := by change q.val < 8; omega
      have hsh (v : Std.U32) : v >>> k = ok ⟨v.bv.ushiftRight k.val⟩ := by
        show UScalar.shiftRight_UScalar _ k = _
        unfold UScalar.shiftRight_UScalar UScalar.shiftRight
        simp [UScalarTy.numBits, show k.val < 32 by omega]
      simp only [hj, hs, hp, hq, hk, index_digit e q hq8, hsh, lift, bind_tc_ok, qv, kv]
      have bit := exponent_bit e j.val (by omega)
      dsimp only at bit
      rw [pick_refines _ p s (bit.trans_le (by omega)), bind_tc_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [show i.val = j.val + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul] at ih
      rw [bit, apply_ite limbsVal, ep, es, ih]
      exact advance _ _ _
    · rename_i h
      change ¬0 < i.val at h
      rw [show i.val = 0 by omega, pow_zero, Nat.div_one] at ih
      exact (WP.spec_ok _).mpr ih
  · refine ⟨by decide, ?_⟩
    rw [one_val, Nat.div_eq_of_lt (show limbsVal e < 2^(256#usize).val from bound e),
      pow_zero, Nat.mod_eq_of_lt M.large]

/-! ### Canonical operations -/

private theorem neg_refines (M : Modulus m c rows)
    (x modulus : U) (hm : limbsVal modulus = m) :
    ∃ z, (do let a ← reduce x 0#u32 c; sub ZERO a modulus) = ok z ∧
      limbsVal z = (m - limbsVal x % m) % m := by
  obtain ⟨a, ha, ea⟩ := normalize M x
  have hp := Nat.lt_trans Nat.zero_lt_one M.large
  obtain ⟨z, hz, ez⟩ := sub_refines ZERO a modulus (by rw [hm, zero_val]; exact hp)
    (by rw [hm, ea]; exact Nat.mod_lt _ hp)
  rw [zero_val, Nat.zero_add, hm, ea] at ez
  rw [ha, bind_tc_ok]
  exact ⟨z, hz, ez⟩

private theorem mul_const_refines {k : Nat} (M : Modulus m c rows)
    (x y : U) (h : limbsVal y = k) :
    ∃ z, mul_mod x y c rows = ok z ∧ limbsVal z = limbsVal x * k % m :=
  h ▸ mul_mod_refines M x y

private theorem inv_refines (M : Modulus m c rows)
    (x e : U) (h : limbsVal e = m - 2) :
    ∃ z, pow_mod x e c rows = ok z ∧ limbsVal z = powMod m (limbsVal x) 256 (m - 2) := by
  have he := pow_mod_refines M x e
  rwa [h] at he

private theorem zero_refines (M : Modulus m c rows) (x : U) :
    (do let a ← reduce x 0#u32 c; equal a ZERO) = ok (limbsVal x % m == 0) := by
  obtain ⟨a, ha, ea⟩ := normalize M x
  rw [ha, bind_tc_ok, equal_refines, ea, zero_val]

private theorem odd_refines (x : U) : fe_is_odd x = ok (feIsOdd (limbsVal x)) := by
  obtain ⟨a, ha, ea⟩ := normalize fieldMod x
  unfold fe_is_odd fe_normalize
  rw [ha, bind_tc_ok, index_digit a 0#usize (by decide), bind_tc_ok, lift, bind_tc_ok]
  have h : (digit a (0#usize).val).val % 2 = feNorm (limbsVal x) % 2 := by
    rw [digit_val a (show (0#usize).val < 8 by decide), show (0#usize).val = 0 by rfl,
      pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (show 2 ∣ base by decide)]
    exact congrArg (· % 2) ea
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq, u32_eq_iff, and_one, h, feIsOdd, beq_iff_eq, show (0#u32).val = 0 by rfl]
  omega

theorem sqrt_refines (x : U) :
    ∃ o, fe_square_root x = ok o ∧
      (match o with
        | .Some r => some (limbsVal r)
        | .None => none) = feSqrt (limbsVal x) := by
  obtain ⟨r, hr, er⟩ := pow_mod_refines fieldMod x SQRT_EXP
  rw [show limbsVal SQRT_EXP = (secpP + 1) / 4 by decide +kernel] at er
  obtain ⟨s, hs, es⟩ := mul_mod_refines fieldMod r r
  obtain ⟨a, ha, ea⟩ := normalize fieldMod x
  unfold fe_square_root root_power fe_square fe_multiply fe_normalize feSqrt feSqr feNorm
  simp only [hr, hs, ha, equal_refines, bind_tc_ok, es, ea, ← er]
  split <;> exact ⟨_, rfl, rfl⟩

/-! ### Frame words and little-endian limbs -/

private theorem append32 {k : Nat} (x : BitVec k) (y : BitVec 32) :
    (x ++ y).toNat = base * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt y.isLt]

private theorem reverse_refines (x : U) :
    ∃ y, reverse_words x = ok y ∧ limbsVal y = (toHash256 x).toBitVec.toNat ∧
      (toHash256 y).toBitVec.toNat = limbsVal x := by
  unfold reverse_words
  simp (disch := decide) only [index_digit, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  have get (i : Nat) (h : i < x.val.length) : x.val[i] = digit x i := by
    rw [digit, List.getElem?_eq_getElem h]; rfl
  simp (disch := rw [x.property]; decide) only [toHash256, Hash256.toBitVec, append32,
    get, limbsVal, low]
  simp [digit, Array.make, base]
  constructor <;> ring

open Simplicity.BitMachine (encode)
open jets.catalog (SecpOp)

variable {cells : Slice Std.U8} {r w : Std.U32}

def Writes {B : Ty} (cells : Slice Std.U8) (w : Std.U32) (b : B.Sem)
    (f : RustM (core.result.Result Unit jets.JetError × Slice Std.U8)) : Prop :=
  ∃ buf, f = ok (core.result.Result.Ok (), buf) ∧ buf.length = cells.length ∧
    CellsMatch buf w.val (encode b) ∧
    ∀ q, q < w.val ∨ w.val + B.bitSize ≤ q → bitAt buf q = bitAt cells q

private theorem write_limbs (z : U) (hw : w.val + 256 ≤ min (8*cells.length) U32.max) :
    Writes cells w (SecpJet.write (limbsVal z))
      (do let a ← reverse_words z; jets.write_u32s_8 cells w a) := by
  obtain ⟨a, ha, _, ea⟩ := reverse_refines z
  obtain ⟨buf, hb, hl, hc, hf⟩ := write_u32s_8_of_arr a hw
  rw [ha, bind_tc_ok]
  rw [SecpJet.write, ← ea, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨buf, hb, hl, hc, hf⟩

private theorem write_word {f : RustM U} {v : Nat} (hw : w.val + 256 ≤ min (8*cells.length) U32.max)
    (h : ∃ z, f = ok z ∧ limbsVal z = v) :
    Writes cells w (SecpJet.write v)
      (do let z ← f; let a ← reverse_words z; jets.write_u32s_8 cells w a) := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [hz, bind_tc_ok]; exact write_limbs z hw

private theorem write_pred {f : RustM Bool} {v : Bool} (hw : w.val + 1 ≤ min (8*cells.length) U32.max)
    (h : f = ok v) :
    Writes cells w (CoreJet.ofBit v)
      (do let b ← f; let i ← lift (UScalar.cast_fromBool .U8 b); jets.write_bit cells w i) := by
  rw [h, bind_tc_ok, lift, bind_tc_ok]
  have he : UScalar.cast_fromBool .U8 v = if v then 1#u8 else 0#u8 := by cases v <;> rfl
  rw [he]; exact write_bit_of_bool v hw

-- A left injection writes only the tag. A right injection also writes the next 256 bits.
private theorem write_root (x : U) (hw : w.val + 257 ≤ min (8*cells.length) U32.max) :
    Writes cells w (SecpJet.root (feSqrt (limbsVal x)))
      (write_result .FeSquareRoot x ZERO cells w) := by
  obtain ⟨o, ho, eo⟩ := sqrt_refines x
  rw [← eo, write_result, ho, bind_tc_ok]
  cases o with
  | none =>
    obtain ⟨buf, hb, hl, hc, hf⟩ := write_bit_of_bool false
      (cells := cells) (w := w) (by omega)
    refine ⟨buf, hb, hl, ?_, ?_⟩
    · simp only [SecpJet.root, encode, List.append_nil]
      exact CellsMatch.append (show CellsMatch buf w.val [some false] from hc)
        (CellsMatch.replicate_none _ _ 256)
    · intro q h; change q < w.val ∨ w.val + 257 ≤ q at h
      exact hf q (by omega)
  | some z =>
    obtain ⟨tmp, ht, lt, ct, ft⟩ := write_bit_of_bool true
      (cells := cells) (w := w) (by omega)
    obtain ⟨u, hu, uv⟩ := wrapping_add_no_wrap (x := w) (y := 1#u32)
      (by change w.val + 1 ≤ _; omega)
    change u.val = w.val + 1 at uv
    obtain ⟨buf, hb, hl, hc, hf⟩ := write_limbs z (cells := tmp) (w := u) (by omega)
    refine ⟨buf, ?_, hl.trans lt, ?_, ?_⟩
    · change jets.write_bit cells w 1#u8 = _ at ht
      simp only [ht, hu, bind_tc_ok]
      exact hb
    · have tag : CellsMatch buf w.val [some true] := by
        apply CellsMatch.congr_range _ (show CellsMatch tmp w.val [some true] from ct)
        intro k hk
        change k < 1 at hk
        exact hf _ (.inl (by omega))
      rw [uv] at hc
      exact tag.append hc
    · intro q h
      change q < w.val ∨ w.val + 257 ≤ q at h
      exact (hf q (by change q < u.val ∨ u.val + 256 ≤ q; omega)).trans (ft q (by omega))

private theorem read_limbs {a : (Ty.word 8).Sem}
    (hr : r.val + 256 ≤ min (8*cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode a)) :
    ∃ raw x, jets.read_u32s_8 cells r = ok (core.result.Result.Ok raw) ∧
      reverse_words raw = ok x ∧ limbsVal x = SecpJet.read a := by
  obtain ⟨raw, hraw, eraw⟩ := read_u32s_8_of_match hr hin
  obtain ⟨x, hx, ex, _⟩ := reverse_refines raw
  rw [eraw, CoreJet.toHash256, Hash256.toBitVec_ofBitVec] at ex
  exact ⟨raw, x, hraw, hx, ex⟩

variable {B : Ty} {bits : Std.U32} {op : SecpOp} {b : B.Sem}

private theorem unary {a : (Ty.word 8).Sem} (bitsVal : bits.val = 256)
    (hr : r.val + 256 ≤ min (8*cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode a))
    (run : ∀ x, limbsVal x = SecpJet.read a →
      Writes cells w b (write_result op x ZERO cells w)) :
    Writes cells w b (exec_secp op bits cells r w) := by
  obtain ⟨raw, x, hraw, hx, ex⟩ := read_limbs hr hin
  have h : bits ≠ 512#u32 := by rw [ne_eq, u32_eq_iff, bitsVal]; decide
  simp only [exec_secp, hraw, hx, bind_tc_ok, if_neg h]
  exact run x ex

private theorem binary {a : (Ty.prod (.word 8) (.word 8)).Sem} (bitsVal : bits.val = 512)
    (hr : r.val + 512 ≤ min (8*cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode a))
    (run : ∀ x y, limbsVal x = SecpJet.read a.1 → limbsVal y = SecpJet.read a.2 →
      Writes cells w b (write_result op x y cells w)) :
    Writes cells w b (exec_secp op bits cells r w) := by
  obtain ⟨raw, x, hraw, hx, ex⟩ := read_limbs (r := r) (a := a.1) (by omega) hin.append_left
  obtain ⟨p, hp, pv⟩ := wrapping_add_no_wrap (x := r) (y := 256#u32)
    (by change r.val + 256 ≤ _; omega)
  change p.val = r.val + 256 at pv
  have h₂ : CellsMatch cells p.val (encode a.2) := by
    have h := hin.append_right
    rwa [BitMachine.encode_length, Ty.word_bitSize, ← pv] at h
  obtain ⟨raw', y, hraw', hy, ey⟩ := read_limbs (r := p) (by omega) h₂
  have h : bits = 512#u32 := UScalar.eq_of_val_eq bitsVal
  simp only [exec_secp, hraw, hx, bind_tc_ok, if_pos h, hp, hraw', hy]
  exact run x y ex ey

def secpOp : {A B : Ty} → SecpJet A B → jets.catalog.SecpOp
  | _, _, .feNormalize => .FeNormalize
  | _, _, .feNegate => .FeNegate
  | _, _, .feAdd => .FeAdd
  | _, _, .feSquare => .FeSquare
  | _, _, .feMultiply => .FeMultiply
  | _, _, .feMultiplyBeta => .FeMultiplyBeta
  | _, _, .feInvert => .FeInvert
  | _, _, .feSquareRoot => .FeSquareRoot
  | _, _, .feIsZero => .FeIsZero
  | _, _, .feIsOdd => .FeIsOdd
  | _, _, .scalarNormalize => .ScalarNormalize
  | _, _, .scalarNegate => .ScalarNegate
  | _, _, .scalarAdd => .ScalarAdd
  | _, _, .scalarSquare => .ScalarSquare
  | _, _, .scalarMultiply => .ScalarMultiply
  | _, _, .scalarMultiplyLambda => .ScalarMultiplyLambda
  | _, _, .scalarInvert => .ScalarInvert
  | _, _, .scalarIsZero => .ScalarIsZero

/-- Read all operands from the original frame before the first write. -/
theorem exec_secp_refines {A B : Ty} (op : SecpJet A B) (a : A.Sem) (bits : Std.U32)
    {cells : Slice Std.U8} {r w : Std.U32} (hb : bits.val = A.bitSize)
    (hr : r.val + A.bitSize ≤ min (8 * cells.length) U32.max)
    (hw : w.val + B.bitSize ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode a)) :
    Writes cells w (op.eval a) (exec_secp (secpOp op) bits cells r w) := by
  cases op <;> simp only [secpOp, SecpJet.eval]
  all_goals first
    | (refine unary (a := a) hb hr hin ?_; intro x hx; simp only [← hx])
    | (refine binary (a := a) hb hr hin ?_; intro x y hx hy; simp only [← hx, ← hy])
  · exact write_word hw (normalize fieldMod x)
  · exact write_word hw (neg_refines fieldMod x P (by decide +kernel))
  · exact write_word hw (add_mod_refines fieldMod x y)
  · exact write_word hw (mul_mod_refines fieldMod x x)
  · exact write_word hw (mul_mod_refines fieldMod x y)
  · exact write_word hw (mul_const_refines (k := secpBeta) fieldMod x BETA (by decide +kernel))
  · exact write_word hw (inv_refines fieldMod x P_MINUS_TWO (by decide +kernel))
  · exact write_root x hw
  · exact write_pred hw (zero_refines fieldMod x)
  · exact write_pred hw (odd_refines x)
  · exact write_word hw (normalize scalarMod x)
  · exact write_word hw (neg_refines scalarMod x N (by decide +kernel))
  · exact write_word hw (add_mod_refines scalarMod x y)
  · exact write_word hw (mul_mod_refines scalarMod x x)
  · exact write_word hw (mul_mod_refines scalarMod x y)
  · exact write_word hw (mul_const_refines (k := secpLambda) scalarMod x LAMBDA (by decide +kernel))
  · exact write_word hw (inv_refines scalarMod x N_MINUS_TWO (by decide +kernel))
  · exact write_pred hw (zero_refines scalarMod x)

end SimplicityCore.Verification.Jets.Secp
