/- The byte layouts of the generation, challenge and signature hashes. -/
import SimplicityCore.Verification.Secp256k1Strauss

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open Simplicity
open Simplicity.Secp hiding cube decompress swu ecmult wnaf challenge

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core jets.secp256k1_arith jets.secp256k1_curve

abbrev Block64 := Array Std.U8 64#usize
abbrev Bytes32 := Array Std.U8 32#usize
private def filled (b : Block64) (xs : List (BitVec 8)) := toBytesList b = xs ++ List.replicate (64-xs.length) 0#8

private def copyBody {n : Std.Usize} (xs : Array Std.U8 n) (off : Std.Usize) (b : Block64) (i : Std.Usize) :
    RustM (ControlFlow (Block64 × Std.Usize) Block64) := do
  if i < n then
    let x ← Array.index_usize xs i; let pos ← if off = 0#usize then ok i else off + i
    let b' ← Array.update b pos x
    let j ← i + 1#usize; ok (.cont (b', j))
  else ok (.done b)

private theorem copy_spec {n : Std.Usize} (xs : Array Std.U8 n) (off : Std.Usize) (b : Block64) (pre : List (BitVec 8))
    (ho : off.val = pre.length) (hn : off.val + n.val ≤ 64) (hb : filled b pre) :
    loop (fun (b, i) => copyBody xs off b i) (b, 0#usize) ⦃ fun u => filled u (pre ++ toBytesList xs) ⦄ := by
  apply loop.spec_decr_nat (measure := fun (_, i) => n.val - i.val)
    (inv := fun (c, i) => filled c (pre ++ (toBytesList xs).take i.val))
  · rintro ⟨c, i⟩ hc
    dsimp only at hc ⊢
    unfold copyBody; split
    · rename_i hi; change i.val < n.val at hi
      obtain ⟨j, hj, ej⟩ := usize_add_ok (x := i) (y := 1#usize) (usize_small_le_max (by change i.val + 1 ≤ _; omega))
      change j.val = i.val + 1 at ej
      have pos : ∃ k, (if off = 0#usize then ok i else off + i) = ok k ∧ k.val = off.val + i.val := by
        split
        · subst off
          exact ⟨_, rfl, by change _ = 0 + _; omega⟩
        · exact usize_add_ok (usize_small_le_max (by omega))
      obtain ⟨k, hk, ek⟩ := pos
      have len : (pre ++ (toBytesList xs).take i.val).length = k.val := by
        rw [List.length_append, List.length_take, toBytesList_length, Nat.min_eq_left hi.le, ek, ho]
      have h64 : k.val < 64 := by omega
      simp only [array_index_eq xs i hi, hk, array_update_eq c k _ h64, hj, bind_tc_ok, WP.spec_ok]; refine ⟨?_, by omega⟩
      unfold filled at hc ⊢
      rw [toBytesList_set, hc, ← len, fill_byte _ _ (len.trans_lt h64), ej,
        List.take_succ_eq_append_getElem (by rw [toBytesList_length]; exact hi), ← List.append_assoc]
      simp only [toBytesList, List.getElem_map, List.length_append, List.length_singleton, show ∀ m : Nat,
          64 - (m+1) = 63 - m by intro; omega]
    · rename_i hi; rw [WP.spec_ok]
      rwa [List.take_of_length_le (show (toBytesList xs).length ≤ i.val by rw [toBytesList_length]; exact le_of_not_gt hi)] at hc
  · simpa only [show (0#usize).val = 0 from rfl, List.take_zero, List.append_nil] using hb

theorem bytes_spec (x : Limbs) : ∃ a, bytes x = ok a ∧ toBytesList a = be (limbsVal x) := by
  obtain ⟨s, hs, _, es⟩ := reverse_refines x; obtain ⟨a, ha, ea⟩ := state_to_bytes_refines s
  rw [bytes, hs, bind_tc_ok]; exact ⟨a, ha, by rw [be, ← es, BitVec.ofNat_toNat, BitVec.setWidth_eq, Hash256.ofBitVec_toBitVec, ea]⟩

private theorem generation_spec (pre : Array Std.U8 16#usize) (key : Bytes32) :
    generation_hash pre key ⦃ fun h => limbsVal h = (SHA256.hashBytes (toBytesList pre ++ toBytesList key)).toBitVec.toNat ⦄ := by
  have first : generation_hash_loop0 pre (Array.repeat 64#usize 0#u8) 0#usize ⦃ fun u => filled u ([] ++ toBytesList pre) ⦄ :=
    copy_spec pre 0#usize (Array.repeat 64#usize 0#u8) [] rfl (by decide) (by rw [filled, toBytesList_repeat]; rfl)
  obtain ⟨b, hb, eb⟩ := WP.spec_imp_exists first
  have second : generation_hash_loop1 key b 0#usize ⦃ fun u => filled u (toBytesList pre ++ toBytesList key) ⦄ :=
    copy_spec key 16#usize b (toBytesList pre) (toBytesList_length pre).symm (by decide) eb
  obtain ⟨c, hc, ec⟩ := WP.spec_imp_exists second
  have len : (toBytesList pre ++ toBytesList key).length = 48 := by
    rw [List.length_append, toBytesList_length, toBytesList_length]; rfl
  obtain ⟨s, hs, es⟩ := finalize_refines sha256.IV c 48#u64 _ len ec; obtain ⟨x, hx, ex, _⟩ := reverse_refines s
  rw [generation_hash, hb, bind_tc_ok, hc, bind_tc_ok, hs, bind_tc_ok, hx, WP.spec_ok, ex, es, iv_refines, SHA256.hashBytes,
      SHA256.padMessage, len]; rfl

theorem signature_spec (m : Block64) : signature_hash m ⦃ fun h => limbsVal h = signatureHash (toBytesList m) ⦄ := by
  simp only [signature_hash, lift, bind_tc_ok]
  apply WP.spec_bind (WP.exists_imp_spec (bip340_tag_refines _)); intro iv hiv
  obtain ⟨s, hs, es⟩ := compress_refines iv m
  obtain ⟨u, hu, eu⟩ := finalize_refines s (Array.repeat 64#usize 0#u8) 128#u64 [] rfl (by rw [toBytesList_repeat]; rfl)
  obtain ⟨v, hv, ev, _⟩ := reverse_refines u
  rw [hs, bind_tc_ok, hu, bind_tc_ok, hv, WP.spec_ok, ev, eu, es, hiv, signatureHash, SHA256.taggedHash, toBytesList_length,
      SHA256.absorb_block _ _ _ (toBytesList_length m)]; rfl

theorem challenge_spec (r pk m : Limbs) : challenge r pk m ⦃ fun h =>
  limbsVal h = Simplicity.Secp.challenge (limbsVal r) (limbsVal pk) (limbsVal m) ⦄ := by
  simp only [challenge, lift, bind_tc_ok]
  apply WP.spec_bind (WP.exists_imp_spec (bip340_tag_refines _)); intro iv hiv
  obtain ⟨a, ha, ea⟩ := bytes_spec r
  obtain ⟨b, hb, eb⟩ := bytes_spec pk; obtain ⟨c, hc, ec⟩ := bytes_spec m
  obtain ⟨s, hs, es⟩ := compress_2x32_bytes_refines iv a b
  have cp : challenge_loop c (Array.repeat 64#usize 0#u8) 0#usize ⦃ fun u => filled u ([] ++ toBytesList c) ⦄ :=
    copy_spec c 0#usize (Array.repeat 64#usize 0#u8) [] rfl (by decide) (by rw [filled, toBytesList_repeat]; rfl)
  obtain ⟨d, hd, ed⟩ := WP.spec_imp_exists cp
  obtain ⟨u, hu, eu⟩ := finalize_refines s d 160#u64 (toBytesList c) (by rw [toBytesList_length]; rfl) ed
  obtain ⟨v, hv, ev, _⟩ := reverse_refines u
  have hlen : (be (limbsVal r) ++ be (limbsVal pk)).length = 64 := by rw [List.length_append]; rfl
  rw [ha, bind_tc_ok, hb, bind_tc_ok, hs, bind_tc_ok, hc, bind_tc_ok, hd, bind_tc_ok, hu, bind_tc_ok, hv, WP.spec_ok,
    ev, eu, es, hiv, ea, eb, ec, Simplicity.Secp.challenge, SHA256.taggedHash, List.append_assoc (be _ ++ be _),
    SHA256.absorb_block _ (be (limbsVal r) ++ be (limbsVal pk)) _ hlen]
  rfl

theorem bip_refines (pk m r s : Limbs) :
    bip_0340_verify pk m r s = ok (bip0340Verify (limbsVal pk) (limbsVal m) (limbsVal r) (limbsVal s)) := by
  obtain ⟨p, hp, ep⟩ := normalize fieldMod pk
  obtain ⟨x, hx, ex⟩ := normalize fieldMod r; obtain ⟨y, hy, ey⟩ := normalize scalarMod s
  simp only [bip_0340_verify, fe_normalize, scalar_normalize, hp, hx, hy, bind_tc_ok, equal_refines, ep, ex, ey, bip0340Verify, feNorm,
      scNorm]
  split
  case isFalse => rename_i h; simp only [Bool.eq_false_iff.mpr h, Bool.false_and]
  rename_i hpk
  split
  case isFalse => rename_i h; simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.and_false]
  rename_i hr
  split
  case isFalse => rename_i h; simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.and_false]
  rename_i hs; obtain ⟨o, ho, eo⟩ := WP.spec_imp_exists (decompress_spec false pk)
  simp only [hpk, hr, hs, Bool.true_and, ho, bind_tc_ok, ← eo]
  rcases o with _ | p
  · rfl
  have hp' : Reduced (xy p) := liftX_reduced ((beq_iff_eq.mp hpk) ▸ Nat.mod_lt (limbsVal pk) secpP_prime.pos) eo.symm
  obtain ⟨c, hc, ec⟩ := WP.spec_imp_exists (challenge_spec r pk m)
  obtain ⟨k, hk, ek⟩ := neg_refines scalarMod c N (by decide +kernel)
  change scalar_negate c = ok k at hk; change limbsVal k = scNeg (limbsVal c) at ek
  obtain ⟨a, ha, _, ea⟩ := WP.spec_imp_exists (ecmult_spec k (p, ONE) s hp')
  obtain ⟨q, hq, eq⟩ := WP.spec_imp_exists (normalize_spec a)
  rw [ea, xyz, one_val, ek, ec] at eq
  rw [optXY, Option.any_some, ← eq]; simp only [hc, hk, ha, hq, bind_tc_ok]
  rcases q with _ | ⟨u, v⟩; · rfl
  simp only [uncurry, odd_refines, bind_tc_ok, optXY, xy, Option.any_some]
  cases limbsVal u == limbsVal r <;> cases feIsOdd (limbsVal v) <;> rfl

private theorem root_spec (a : Limbs) : ∃ o, fe_square_root a = ok o ∧ Option.map limbsVal o = feSqrt (limbsVal a) :=
  let ⟨o, ho, eo⟩ := sqrt_refines a; ⟨o, ho, by cases o <;> exact eo⟩

private theorem swu_finish (t : Limbs) (p : Aff) (hp : Reduced (xy p)) :
    (do let b ← fe_is_odd t; if b then negate p else ok p)
      ⦃ fun q => Reduced (xy q) ∧ xy q = if feIsOdd (limbsVal t) then geNegate (xy p) else xy p ⦄ := by
  rw [odd_refines, bind_tc_ok]; split
  · obtain ⟨q, hq, eq⟩ := WP.spec_imp_exists (negate_spec p)
    rw [hq, WP.spec_ok, eq]; exact ⟨hp.neg, rfl⟩
  · exact (WP.spec_ok _).mpr ⟨hp, rfl⟩

theorem swu_spec (t : Limbs) : swu t ⦃ fun p => Reduced (xy p) ∧ xy p = Simplicity.Secp.swu (limbsVal t) ⦄ := by
  unfold swu
  step as ⟨u, eu⟩; step as ⟨w, ew⟩
  step as ⟨d, ed⟩; step as ⟨f, ef⟩
  step as ⟨v, ev⟩; step as ⟨m, em⟩
  step as ⟨j, ej⟩; step as ⟨k, ek⟩
  step as ⟨l, el⟩; step as ⟨s, es⟩
  step as ⟨a, ea⟩; step as ⟨n, en⟩
  step as ⟨b, eb⟩; step as ⟨x, ex⟩
  step as ⟨r, er⟩
  obtain ⟨o, ho, eo⟩ := root_spec r
  have ea' : limbsVal a = feAdd swuD (feMul (feMul negC (feSqr (limbsVal t))) (feMul (limbsVal v) (limbsVal j))) := by
    rw [ea, es, el, ek, eu]; with_unfolding_all rfl
  have ew' : limbsVal w = feAdd (feSqr (limbsVal t)) 8 := by rw [ew, eu]; rfl
  have er' : limbsVal r = rhs (limbsVal a) := by rw [er, ex, seven_val]; rfl
  have ar : limbsVal a < secpP := ea ▸ reduced_norm _; have br : limbsVal b < secpP := eb ▸ reduced_norm _
  rw [Simplicity.Secp.swu]
  rw [one_val] at en; rw [ef, ed, eu] at ev
  rw [← ew', ← ev, ← em, ← ej, ← ea', ← en, ← eb, ← er', ← eo, ho, bind_tc_ok]
  rcases o with _ | y
  · simp only [Option.map_none]
    step as ⟨x', ex'⟩; step as ⟨r', er''⟩
    obtain ⟨o', ho', eo'⟩ := root_spec r'
    have er2 : limbsVal r' = rhs (limbsVal b) := by rw [er'', ex', seven_val]; rfl
    rw [← er2, ← eo', ho', bind_tc_ok]; rcases o' with _ | y
    · simp only [Option.map_none]
      step as ⟨u', eu'⟩; step as ⟨v', ev'⟩
      step as ⟨c, ec⟩; step as ⟨x'', ex''⟩
      step as ⟨r'', er3⟩
      obtain ⟨y, hy, ey⟩ := pow_mod_refines fieldMod r'' SQRT_EXP; change root_power r'' = ok y at hy
      rw [show limbsVal SQRT_EXP = (secpP + 1)/4 by decide +kernel] at ey
      have yr : limbsVal y < secpP := by rw [ey, powMod_eq _ _ _ _ (by decide)]; exact reduced_norm _
      rw [one_val] at ec; rw [ex'', seven_val] at er3
      change limbsVal r'' = rhs (limbsVal c) at er3
      have cr : limbsVal c < secpP := by rw [ec]; exact reduced_norm _
      simp only [hy, bind_tc_ok, ← eu', ← ev', ← ec, ← er3, ← ey]
      exact swu_finish t (c, y) ⟨cr, yr⟩
    · simp only [Option.map_some, bind_tc_ok, uncurry]; exact swu_finish t (b, y) ⟨br, ((feSqrt_eq_some_iff _ _).mp eo'.symm).1⟩
  · simp only [Option.map_some, bind_tc_ok, uncurry]; exact swu_finish t (a, y) ⟨ar, ((feSqrt_eq_some_iff _ _).mp eo.symm).1⟩

def Mapped (p : core.result.Result Aff jets.JetError) (v : Option Ge) : Prop :=
  match p with | .Ok a => some (xy a) = v | .Err e => e = jets.JetError.Failed ∧ none = v

theorem map_spec (a b : Limbs) : map_hashes a b ⦃ fun p => Mapped p (mapHashes (limbsVal a) (limbsVal b)) ⦄ := by
  obtain ⟨x, hx, ex⟩ := normalize fieldMod a; obtain ⟨y, hy, ey⟩ := normalize fieldMod b
  simp only [map_hashes, fe_normalize, hx, hy, bind_tc_ok, equal_refines, ex, ey, mapHashes, feNorm]
  split
  case isFalse =>
    rename_i h
    rw [Bool.eq_false_iff.mpr h]; exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  rename_i h; rw [h, Bool.true_and]
  split
  case isFalse => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  obtain ⟨p, hp, pr, ep⟩ := WP.spec_imp_exists (swu_spec a); obtain ⟨q, hq, qr, eq⟩ := WP.spec_imp_exists (swu_spec b)
  obtain ⟨⟨r, z⟩, hr, er⟩ := WP.spec_imp_exists (mixed_spec (p, ONE) q pr qr)
  obtain ⟨c, hc, ec⟩ := WP.spec_imp_exists (inv_spec z); obtain ⟨u, hu, eu⟩ := WP.spec_imp_exists (scale_spec r c)
  simp only [xyz, one_val, ep, eq] at er; simp only [hp, hq, hr, hc, hu, uncurry, bind_tc_ok, WP.spec_ok, Mapped, ← er, eu, ec]

theorem hash_spec (seed : Limbs) : hash_to_curve seed ⦃ fun p => Mapped p (hashToCurve (limbsVal seed)) ⦄ := by
  obtain ⟨k, hk, ek⟩ := bytes_spec seed; rw [hash_to_curve, hk, bind_tc_ok]
  apply WP.spec_bind (generation_spec _ _); intro a ha
  apply WP.spec_bind (generation_spec _ _); intro b hb
  rw [ek] at ha hb
  apply WP.spec_mono (map_spec a b); intro p h
  rwa [ha, hb] at h

end SimplicityCore.Verification.Jets.Secp
