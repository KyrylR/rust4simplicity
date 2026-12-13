import SimplicityCore.Spec.Jets.Word

import SimplicityCore.Verification.Common

/-! Exact natural-number semantics of the scalar two-limb kernels. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common

namespace SimplicityCore.Verification.Jets

open simplicity_core jets.word

theorem u64_bound (x : Std.U64) : x.val < 2 ^ 64 := x.hBounds

theorem u64_add_val (a b : Std.U64) :
    (⟨a.bv + b.bv⟩ : Std.U64).val = (a.val + b.val) % 2^64 := BitVec.toNat_add _ _

theorem u64_sub_val (a b : Std.U64) :
    (⟨a.bv - b.bv⟩ : Std.U64).val = (2^64 - b.val + a.val) % 2^64 := BitVec.toNat_sub _ _

-- The upper and lower fields do not overlap.
private theorem splice (x y : BitVec 64) (n : Nat) (hn : n ≤ 64) (hy : y.toNat < 2 ^ n) :
    ((x <<< n) ||| y).toNat = 2 ^ n * (x.toNat % 2 ^ (64 - n)) + y.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
    show 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) by rw [← pow_add, Nat.add_sub_of_le hn],
    Nat.mul_mod_mul_left, ← Nat.two_pow_add_eq_or_of_lt hy]

private theorem limb_product (a b c d : Nat)
    (ha : a < 2^32) (hb : b < 2^32) (hc : c < 2^32) (hd : d < 2^32) :
    let bd := b * d % 2^64
    let ad := (a * d % 2^64 + bd / 2^32) % 2^64
    let bc := (b * c % 2^64 + ad % 2^32) % 2^64
    let hi := ((a * c % 2^64 + ad / 2^32) % 2^64 + bc / 2^32) % 2^64
    hi * 2^64 + (2^32 * (bc % 2^32) + bd % 2^32) =
      (a * 2^32 + b) * (c * 2^32 + d) := by
  have bound {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) : x * y ≤ (2^32 - 1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hbd := bound hb hd
  have had := bound ha hd
  have hbc := bound hb hc
  have hac := bound ha hc

  dsimp only
  rw [Nat.mod_eq_of_lt (show b*d < 2^64 by omega), Nat.mod_eq_of_lt (show a*d < 2^64 by omega),
    Nat.mod_eq_of_lt (show b*c < 2^64 by omega), Nat.mod_eq_of_lt (show a*c < 2^64 by omega),
    Nat.mod_eq_of_lt (show a*d + b*d / 2^32 < 2^64 by omega),
    Nat.mod_eq_of_lt (show b*c + (a*d + b*d / 2^32) % 2^32 < 2^64 by omega),
    Nat.mod_eq_of_lt (show a*c + (a*d + b*d / 2^32) / 2^32 < 2^64 by omega)]

  have h : (a * 2^32 + b) * (c * 2^32 + d) =
      a*c * 2^64 + a*d * 2^32 + b*c * 2^32 + b*d := by ring
  rw [h]
  omega

theorem mul_u64_wide_refines (x y : Std.U64) :
    ∃ hi lo, mul_u64_wide x y = ok (hi, lo) ∧ hi.val * 2^64 + lo.val = x.val * y.val := by
  simp only [mul_u64_wide, u64_shr_ok _ 32#u32 (by decide), u64_shl_ok _ 32#u32 (by decide),
    u64_wrap_add, u64_wrap_mul, lift, bind_tc_ok]
  refine ⟨_, _, rfl, ?_⟩

  have mask (v : Std.U64) : (v &&& 4294967295#u64).val = v.val % 2^32 :=
    Nat.and_two_pow_sub_one_eq_mod v.val 32
  have shr (v : Std.U64) : (⟨v.bv.ushiftRight (32#u32).val⟩ : Std.U64).val = v.val / 2^32 :=
    Nat.shiftRight_eq_div_pow v.val 32
  have low (v t : Std.U64) :
      ((⟨v.bv.shiftLeft (32#u32).val⟩ : Std.U64) ||| (t &&& 4294967295#u64)).val =
        2^32 * (v.val % 2^32) + t.val % 2^32 := by
    rw [← mask t]
    exact splice v.bv (t &&& 4294967295#u64).bv 32 (by decide)
      (by
        rw [UScalar.bv_toNat, mask]
        omega)

  have hx := u64_bound x
  have hy := u64_bound y
  have h := limb_product (x.val / 2^32) (x.val % 2^32) (y.val / 2^32) (y.val % 2^32)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at h
  have recompose (v : Nat) : v / 2^32 * 2^32 + v % 2^32 = v := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [recompose, recompose] at h

  have mul (a b : Std.U64) :
      (⟨a.bv * b.bv⟩ : Std.U64).val = a.val * b.val % 2^64 := BitVec.toNat_mul _ _
  simp only [low, shr, mask, u64_add_val, mul]
  exact h

/-- With `n` rounds left, `q` holds the unread dividend `a` followed by the quotient prefix `b`.
The split point `p` doubles each round. -/
private def DivInv (N d r q n : Nat) : Prop :=
  r < d ∧ ∃ a b p, p * 2^n = 2^64 ∧ q = a*p + b ∧ b < p ∧ N = (r + d*b) * 2^n + a

private def shiftIn (x y : Std.U64) : Std.U64 :=
  ⟨(x.bv <<< 1) ||| (y.bv >>> 63)⟩

private theorem div_step {N d r q n r' q' bit : Nat}
    (h : DivInv N d r q (n+1)) (hb : bit ≤ 1)
    (hr : r' < d) (he : r' + d*bit = 2*r + q / 2^63)
    (hq : q' + (q / 2^63)*2^64 = 2*q + bit) : DivInv N d r' q' n := by
  obtain ⟨_, a, b, p, hp, hq0, hbp, hN⟩ := h
  rw [pow_succ] at hp hN
  rw [← mul_assoc] at hp
  have hp' : p * 2^n = 2^63 := by omega

  let u := q / 2^63
  have ha : u * 2^n ≤ a := by
    by_contra! hn
    have hu : (a+1)*p ≤ u*2^n*p := Nat.mul_le_mul_right _ hn
    rw [add_mul, one_mul, mul_assoc u, mul_comm (2^n), hp'] at hu
    unfold u at hu
    omega
  have scale : 2*p * 2^n = 2^64 := by
    rw [mul_assoc, hp']
    rfl

  refine ⟨hr, a - u * 2^n, 2*b + bit, 2*p, scale, ?_, by omega, ?_⟩
  · apply Nat.add_right_cancel (m := u*2^64)
    refine hq.trans ?_
    have wrap : u * 2^64 = u * 2^n * (2*p) := by
      rw [mul_assoc, mul_comm (2^n), scale]
    rw [hq0, wrap]
    rw [add_right_comm, ← add_mul, Nat.sub_add_cancel ha]
    ring

  · rw [hN]
    calc
      _ = ((2*r + u) + d*(2*b))*2^n + (a - u*2^n) := by
        rw [add_right_comm (2*r), add_mul _ u, add_assoc, Nat.add_sub_of_le ha]
        ring
      _ = _ := by
        rw [show 2*r + u = r' + d*bit from he.symm]
        ring

private theorem shiftIn_val (x y : Std.U64) :
    (shiftIn x y).val = 2 * (x.val % 2^63) + y.val / 2^63 := by
  have hy := u64_bound y
  change ((x.bv <<< 1) ||| (y.bv >>> 63)).toNat = _
  rw [splice _ _ 1 (by decide) (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat]
    omega),
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem division_round (d r q : Std.U64) (n : Std.U32) (hn : 0 < n.val)
    (N : Nat) (inv : DivInv N d.val r.val q.val n.val) :
    ∃ r' q' k, div_mod_128_64_loop.body d r q n = ok (cont (r', q', k)) ∧
      DivInv N d.val r'.val q'.val k.val ∧ k.val < n.val := by
  obtain ⟨k, hk, hk'⟩ := u32_sub_ok (x := n) (y := 1#u32) hn
  change k.val = n.val - 1 at hk'
  rw [show n.val = k.val + 1 by omega] at inv
  have hd := u64_bound d
  have hr := u64_bound r
  have hq := u64_bound q
  have hrd := inv.1
  have hv := shiftIn_val r q

  have high : (⟨r.bv.ushiftRight (63#u32).val⟩ : Std.U64) ≠ 0#u64 ↔ r.val / 2^63 ≠ 0 := by
    rw [Ne, UScalar.eq_equiv]
    change ¬ (r.val >>> 63 = 0) ↔ _
    rw [Nat.shiftRight_eq_div_pow]
  have take (h : d.val ≤ 2*r.val + q.val / 2^63) :
      DivInv N d.val (⟨(shiftIn r q).bv - d.bv⟩ : Std.U64).val
        ((⟨q.bv <<< 1⟩ : Std.U64) ||| 1#u64).val k.val := by
    have low : ((⟨q.bv <<< 1⟩ : Std.U64) ||| 1#u64).val = 2*(q.val % 2^63) + 1 :=
      splice q.bv (1#u64).bv 1 (by decide) (by decide)
    rw [u64_sub_val, low]
    apply div_step (bit := 1) inv (by decide) <;> omega

  simp only [div_mod_128_64_loop.body, if_pos (show n > 0#u32 from hn),
    u64_shr_ok _ 63#u32 (by decide), u64_shl_ok _ 1#u32 (by decide),
    u64_wrap_sub, bind_tc_ok, lift, hk, bne_iff_ne, high]
  split_ifs <;> simp only [bind_tc_ok, uncurry]
  all_goals refine ⟨_, _, _, rfl, ?_, by omega⟩
  · exact take (by omega)
  · rename_i h
    change d.val ≤ (shiftIn r q).val at h
    exact take (by omega)
  · rename_i h
    change ¬d.val ≤ (shiftIn r q).val at h
    change DivInv N d.val (shiftIn r q).val (q.bv <<< 1).toNat k.val
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalar.bv_toNat]
    apply div_step (bit := 0) inv (by decide) <;> omega

private theorem div_loop (hi lo d : Std.U64) (h : hi.val < d.val) :
    let N := hi.val * 2^64 + lo.val
    ∃ q r, div_mod_128_64_loop d hi lo 64#u32 = ok (q, r) ∧
      q.val = N / d.val ∧ r.val = N % d.val := by
  intro N
  have hspec : div_mod_128_64_loop d hi lo 64#u32 ⦃ fun (q, r) =>
      q.val = N / d.val ∧ r.val = N % d.val ⦄ := by
    unfold div_mod_128_64_loop
    apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val)
      (inv := fun (r, q, n) => DivInv N d.val r.val q.val n.val)
    · rintro ⟨r, q, n⟩ inv
      by_cases hn : 0 < n.val
      · obtain ⟨r', q', k, hk, hv⟩ := division_round d r q n hn N inv
        simpa only [hk, WP.spec_ok] using hv

      · have nz : n.val = 0 := by omega
        dsimp only at inv
        rw [nz] at inv
        obtain ⟨hr, a, b, p, hp, hq, _, hN⟩ := inv
        simp only [pow_zero, mul_one] at hp hN
        have := u64_bound q
        subst p
        have ha : a = 0 := by omega
        simp only [ha, zero_mul, zero_add, add_zero] at hq hN

        have qr := (Nat.div_mod_unique (a := N) (d := q.val) (c := r.val)
          (show 0 < d.val by omega)).mpr ⟨by rw [hN, hq], hr⟩
        simp only [div_mod_128_64_loop.body, if_neg (show ¬n > 0#u32 from hn), WP.spec_ok]
        exact ⟨qr.1.symm, qr.2.symm⟩

    · exact ⟨h, lo.val, 0, 1, by decide, by simp, by decide, by simp [N]⟩

  obtain ⟨⟨q, r⟩, he, hv⟩ := WP.spec_imp_exists hspec
  exact ⟨q, r, he, hv⟩

theorem div_mod_128_64_refines (hi lo d : Std.U64) :
    ∃ q r, div_mod_128_64 hi lo d = ok (q, r) ∧
      (q.val, r.val) = Simplicity.WordJet.wideDiv hi.val lo.val d.val := by
  unfold div_mod_128_64 Simplicity.WordJet.wideDiv
  split
  · rename_i hd
    rw [if_pos (Or.inl (show d.val < 2^63 from hd))]
    exact ⟨_, _, rfl, rfl⟩

  · rename_i hd
    split
    · rename_i h
      rw [if_pos (Or.inr (show hi.val ≥ d.val from h))]
      exact ⟨_, _, rfl, rfl⟩
    · rename_i h
      rw [if_neg (show ¬(d.val < 2^63 ∨ hi.val ≥ d.val) from not_or.mpr ⟨hd, h⟩)]
      obtain ⟨q, r, he, hq, hr⟩ := div_loop hi lo d (Nat.lt_of_not_ge h)
      exact ⟨q, r, he, Prod.ext hq hr⟩

end SimplicityCore.Verification.Jets
