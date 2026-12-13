import SimplicityCore.Verification.Secp256k1CurveOps

/-! Scalar windows in the single-point Strauss schedule. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open Simplicity
open Simplicity.Secp hiding cube decompress swu ecmult wnaf challenge

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core jets.secp256k1_arith jets.secp256k1_curve

set_option exponentiation.threshold 512

abbrev Digs := Array (Std.U16 × Bool) 129#usize
def digitPair (d : Std.U16 × Bool) : Digit := (d.1.val, d.2)
def pack (a b c d : Std.U32) : Limbs := Array.make 8#usize [a, b, c, d, 0#u32, 0#u32, 0#u32, 0#u32]

private theorem pack_val (a b c d : Std.U32) : limbsVal (pack a b c d) = a.val + 2^32*b.val + 2^64*c.val + 2^96*d.val := by
  simp [pack, Array.make, digit, limbsVal, low]
  rfl

theorem high_four {n : Std.Usize} (x : Array Std.U32 n) (i : Nat) :
    limbsVal (pack (digit x i) (digit x (i+1)) (digit x (i+2)) (digit x (i+3))) = low x (i+4) / (2^32)^i := by
  rw [pack_val, show low x (i+4) = low x i + (2^32)^i *
      ((digit x i).val + 2^32*(digit x (i+1)).val + 2^64*(digit x (i+2)).val + 2^96*(digit x (i+3)).val) by
      simp only [low, pow_succ]
      ring,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (low_lt _ _), Nat.zero_add]

theorem low_four (x : Limbs) : limbsVal (pack (digit x 0) (digit x 1) (digit x 2) (digit x 3)) = limbsVal x % 2^128 := by
  rw [high_four x 0, pow_zero, Nat.div_one]
  exact (low_mod x (by decide)).symm

private theorem carry_bit (x : Array Std.U32 16#usize) :
    limbsVal (pack ⟨(digit x 11).bv.ushiftRight 31⟩ 0#u32 0#u32 0#u32) = low x 16 / 2^383 % 2 := by
  rw [pack_val]
  change ((digit x 11).bv >>> 31).toNat + 2^32*0 + 2^64*0 + 2^96*0 = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change (digit x 11).val / 2^31 + 0 + 0 + 0 = _
  rw [digit_val x (show 11 < 16 by decide)]
  change low x 16 / (2^32)^11 % (2^31 * 2) / 2^31 = _
  rw [Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
  rfl

private theorem rounded_spec (k g : Limbs) :
    rounded_product k g ⦃ fun t => limbsVal t = roundedProduct (limbsVal k) (limbsVal g) ⦄ := by
  obtain ⟨t, ht, et⟩ := mul_wide_refines k g
  simp (disch := decide) only [rounded_product, ht, bind_tc_ok, index_digit, u32_shr_ok]
  unfold scalar_add
  apply WP.exists_imp_spec

  have h := high_four t 12
  have c := carry_bit t
  rw [show 12+4 = 16 from rfl, et] at h
  rw [et] at c
  unfold roundedProduct scAdd scNorm
  rw [← c]
  change ∃ _, _ ∧ _ = (limbsVal k * limbsVal g / (2^32)^12 + _) % _
  rw [← h]
  exact add_mod_refines scalarMod _ _

theorem split_spec (k : Limbs) (hk : limbsVal k < secpN) :
    split_lambda k ⦃ fun p => (limbsVal p.1, limbsVal p.2) = splitLambda (limbsVal k) ⦄ := by
  obtain ⟨a, ha, ea⟩ := WP.spec_imp_exists (rounded_spec k split_lambda.G1)
  obtain ⟨b, hb, eb⟩ := WP.spec_imp_exists (rounded_spec k split_lambda.G2)
  obtain ⟨c, hc, ec⟩ := mul_mod_refines scalarMod a split_lambda.MINUS_B1
  obtain ⟨d, hd, ed⟩ := mul_mod_refines scalarMod b split_lambda.MINUS_B2
  obtain ⟨w, hw, ew⟩ := add_mod_refines scalarMod c d
  obtain ⟨l, hl, el⟩ := mul_mod_refines scalarMod w LAMBDA
  have hn : limbsVal N = secpN := by decide +kernel
  obtain ⟨v, hv, ev⟩ := sub_refines k l N (by rwa [hn]) (by
    rw [el, hn]
    exact Nat.mod_lt _ secpN_prime.pos)

  simp only [split_lambda, scalar_multiply_lambda, scalar_multiply, scalar_add, ha, hb, hc, hd, hw, hl,
    hv, bind_tc_ok, WP.spec_ok, ev, hn, el, ew, ec, ed, ea, eb]
  with_unfolding_all rfl

private def join (a b : Std.U32) : Std.U64 := UScalar.cast .U64 a ||| (⟨(UScalar.cast .U64 b).bv.shiftLeft 32⟩ : Std.U64)

private theorem join_val (a b : Std.U32) : (join a b).val = a.val + 2^32 * b.val := by
  have hb : b.val < 2^32 := b.hBounds
  have fits : 2^32 * b.val < 2^UScalarTy.U64.numBits := show 2^32 * b.val < 2^64 by omega
  change ((UScalar.cast .U64 a).bv ||| ((UScalar.cast .U64 b).bv <<< 32)).toNat = _
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalar.bv_toNat, UScalar.bv_toNat, widen_val, widen_val,
    Nat.mul_comm, Nat.mod_eq_of_lt fits,
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (show a.val < 2^32 from a.hBounds), Nat.add_comm]

private theorem read_window (s : Limbs) (i : Std.Usize) (hi : i.val < 129) :
    ∃ bits : Std.U32, (do
      let j ← i / 32#usize
      let a ← Array.index_usize s j
      let a' ← lift (UScalar.cast .U64 a)
      let j' ← j + 1#usize
      let b ← Array.index_usize s j'
      let b' ← lift (UScalar.cast .U64 b)
      let b'' ← b' <<< 32#u32
      let pair ← lift (a' ||| b'')
      let shift ← i % 32#usize
      let t ← pair >>> shift
      lift (UScalar.cast .U32 t)) = ok bits ∧
      bits.val = limbsVal s / 2^i.val % 2^32 := by
  obtain ⟨j, hj, ej⟩ := UScalar.div_spec i (y := 32#usize) (by decide)
  obtain ⟨k, hk, ek⟩ := WP.spec_imp_exists (UScalar.rem_spec i (y := 32#usize) (by decide))
  change j.val = i.val / 32 at ej
  change k.val = i.val % 32 at ek
  obtain ⟨l, hl, el⟩ := usize_add_ok (x := j) (y := 1#usize) (usize_small_le_max (by
    change j.val + 1 ≤ _
    omega))
  change l.val = j.val + 1 at el
  have sh (v : Std.U64) : v >>> k = ok ⟨v.bv.ushiftRight k.val⟩ := by
    show UScalar.shiftRight_UScalar _ k = _
    unfold UScalar.shiftRight_UScalar UScalar.shiftRight
    simp [UScalarTy.numBits, show k.val < 64 by omega]

  simp only [hj, hk, hl, lift, bind_tc_ok, index_digit s j (show j.val < 8 by omega),
    index_digit s l (show l.val < 8 by omega), u64_shl_ok _ 32#u32 (by decide), sh]
  refine ⟨_, rfl, ?_⟩

  rw [shr_val]
  change (join (digit s j.val) (digit s l.val)).val / 2^k.val % 2^32 = _
  rw [join_val, el,
      digit_val s (show j.val < 8 by omega), digit_val s (show j.val+1 < 8 by omega), pow_succ _ j.val, ← Nat.div_div_eq_div_mul]
  have pair (x : Nat) : x % 2^32 + 2^32 * (x / 2^32 % 2^32) = x % 2^64 := by omega
  change (low s 8 / (2^32)^j.val % 2^32 + 2^32 * (low s 8 / (2^32)^j.val / 2^32 % 2^32)) / 2^k.val % 2^32 = _
  rw [pair, ← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show 2^k.val * 2^32 ∣ 2^64 by
      rw [← pow_add]
      exact pow_dvd_pow 2 (by omega)),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, ej, ek, Nat.div_add_mod]
  rfl

private theorem recode_spec (gen neg : Bool) (s : Limbs) (rad : Std.U32) (hr : rad.val = 2^width gen) :
    wnaf_loop gen neg s rad (Array.repeat 129#usize (0#u16, false)) 0#u32 0#usize
    ⦃ fun ds => ds.val.map digitPair = recode gen neg (limbsVal s) (List.replicate 129 (0, false)) 0 0 ⦄ := by
  unfold wnaf_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 129 - i.val)
    (inv := fun (out, carry, i) => carry.val ≤ 1 ∧
      recode gen neg (limbsVal s) (out.val.map digitPair) carry.val i.val =
        recode gen neg (limbsVal s) (List.replicate 129 (0, false)) 0 0)
  · rintro ⟨out, carry, i⟩ ⟨hc, ih⟩
    dsimp only at hc ih ⊢
    unfold wnaf_loop.body
    split
    · rename_i hi
      change i.val < 129 at hi
      obtain ⟨bits, hb, eb⟩ := read_window s i hi
      rw [recode, if_pos hi] at ih
      have win {α : Type} (f : Std.U32 → RustM α) := congrArg (· >>= f) hb
      simp only [bind_assoc, bind_tc_ok] at win
      rw [win]
      simp only [lift, bind_tc_ok, u32_eq_iff, and_one, eb, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^32)]
      split
      · rename_i h
        rw [if_pos h] at ih
        obtain ⟨j, hj, ej⟩ := usize_add_ok (x := i) (y := 1#usize) (usize_small_le_max (by
          change i.val + 1 ≤ _
          omega))
        change j.val = i.val + 1 at ej
        rw [hj, bind_tc_ok, WP.spec_ok]
        exact ⟨⟨hc, ej ▸ ih⟩, by
          dsimp
          omega⟩

      · rename_i h
        rw [if_neg h] at ih
        have hr' : rad.val = 32768 ∨ rad.val = 32 := by
          rw [hr]
          cases gen <;> decide
        obtain ⟨m, hm, em⟩ := u32_sub_ok (x := rad) (y := 1#u32) (by
          change 1 ≤ _
          omega)
        obtain ⟨l, hl, el⟩ := u32_div_ok rad (y := 2#u32) (by decide)
        change l.val = rad.val / 2 at el
        have mask : (bits &&& m).val = bits.val % 2^width gen := by
          change (bits.bv &&& m.bv).toNat = _
          rw [BitVec.toNat_and, UScalar.bv_toNat, UScalar.bv_toNat, show m.val = 2^width gen - 1 by
            rw [em, hr]
            rfl]
          exact Nat.and_two_pow_sub_one_eq_mod _ _
        rw [eb, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by cases gen <;> decide : width gen ≤ 32))] at mask
        obtain ⟨w, hw, ew⟩ := wrapping_add_no_wrap (x := bits &&& m) (y := carry) (by
            rw [mask, ← hr, u32_max_eq]
            rcases hr' with h' | h' <;> rw [h'] <;> omega)
        rw [mask] at ew
        simp only [hm, hw, hl, bind_tc_ok]

        have le : w.val ≤ rad.val := by
          rw [ew, ← hr]
          rcases hr' with h' | h' <;> rw [h'] <;> omega
        let skip := if gen then 15#usize else 5#usize
        have es : skip.val = width gen := by cases gen <;> rfl
        have ws : width gen = 5 ∨ width gen = 15 := by cases gen <;> decide
        obtain ⟨j, hj, ej⟩ := usize_add_ok (x := i) (y := skip) (usize_small_le_max (by omega))
        have hs : (if gen then ok 15#usize else ok 5#usize) = ok skip := by cases gen <;> rfl
        have cast (x : Std.U32) (hx : x.val < 2^16) : (UScalar.cast .U16 x).val = x.val :=
          (BitVec.toNat_setWidth _ _).trans (Nat.mod_eq_of_lt hx)
        have subval : (⟨rad.bv - w.bv⟩ : Std.U32).val = rad.val - w.val := by
          change (rad.bv - w.bv).toNat = _
          rw [BitVec.toNat_sub, UScalar.bv_toNat, UScalar.bv_toNat]
          omega
        have ge : w ≥ l ↔ w.val ≥ rad.val / 2 := by
          change l.val ≤ _ ↔ _
          rw [el]

        dsimp only at ih
        rw [← ew, ← hr] at ih
        simp only [← ge] at ih
        split <;> rename_i high
        · simp only [u32_wrap_sub, bind_tc_ok, uncurry, array_update_eq out i _ hi, hs, hj, WP.spec_ok, decide_eq_true high,
            Array.set_val_eq, List.map_set, digitPair, cast _ (show (⟨rad.bv - w.bv⟩ : Std.U32).val < 2^16 by
                rw [subval]
                omega), subval, ej, es]
          simp only [decide_eq_true high, ↓reduceIte] at ih
          exact ⟨⟨by decide, ih⟩, by omega⟩

        · simp only [bind_tc_ok, uncurry, array_update_eq out i _ hi, hs, hj, WP.spec_ok, decide_eq_false high,
            Array.set_val_eq, List.map_set, digitPair, cast w (by omega), ej, es]
          simp only [decide_eq_false high, Bool.false_eq_true, ↓reduceIte] at ih
          exact ⟨⟨by decide, ih⟩, by omega⟩

    · rename_i hi
      change ¬ i.val < 129 at hi
      rw [recode, if_neg hi] at ih
      exact (WP.spec_ok _).mpr ih

  · exact ⟨by decide, by
      simp only [Array.repeat, List.map_replicate]
      rfl⟩

theorem wnaf_spec (k : Limbs) (gen : Bool) :
    wnaf k gen ⦃ fun ds => ds.val.map digitPair = Simplicity.Secp.wnaf (limbsVal k) gen ⦄ := by
  have sign : ((⟨(digit k 7).bv.ushiftRight 31⟩ : Std.U32) != 0#u32) = decide (limbsVal k ≥ 2^255) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, u32_eq_iff, decide_eq_true_eq]
    change ((digit k 7).bv >>> 31).toNat ≠ 0 ↔ _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat, digit_val k (show 7 < 8 by decide)]
    have hk : low k 8 < 2^256 := bound k
    change low k 8 / (2^32)^7 % 2^32 / 2^31 ≠ 0 ↔ low k 8 ≥ 2^255
    omega

  obtain ⟨s, hs, es⟩ := neg_refines scalarMod k N (by decide +kernel)
  simp (disch := decide) only [wnaf, index_digit, u32_shr_ok, bind_tc_ok, show (7#usize).val = 7 from rfl,
    show (31#u32).val = 31 from rfl, sign, Simplicity.Secp.wnaf]
  generalize decide (limbsVal k ≥ 2^255) = signBit
  rcases signBit with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, uncurry]
    rcases gen with _ | _
    · exact recode_spec false false k 32#u32 (by decide)
    · exact recode_spec true false k 32768#u32 (by decide)

  · change scalar_negate k = ok s at hs
    change limbsVal s = scNeg (limbsVal k) at es
    simp only [↓reduceIte, hs, uncurry, bind_tc_ok, ← es]
    rcases gen with _ | _
    · exact recode_spec false true s 32#u32 (by decide)
    · exact recode_spec true true s 32768#u32 (by decide)

end SimplicityCore.Verification.Jets.Secp
