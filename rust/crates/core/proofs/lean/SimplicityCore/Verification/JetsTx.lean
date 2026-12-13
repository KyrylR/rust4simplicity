import SimplicityCore.Spec.Jets.Tx

import SimplicityCore.Verification.JetsCtx8
import SimplicityCore.Verification.Merkle
import SimplicityCore.Verification.Secp256k1Hashes

/-! The internal SHA counter wraps modulo 2^64.
Only a context crossing a jet boundary needs the stricter 2^61 byte bound. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Jets
open Simplicity Simplicity.Tx
open simplicity_core jets.tx jets.ctx8

namespace SimplicityCore.Verification.Tx

set_option maxHeartbeats 400000

abbrev Hash := Array Std.U8 32#usize
abbrev State := Array Std.U32 8#usize

def header (h : HeaderView) : Header := ⟨h.version.bv, h.lock_time.bv, bytesToHash256 h.txid⟩
def optHash (a : OptHash) := if a.present then some (bytesToHash256 a.digest) else none
def baseInput (b : BaseInputView) : BaseInput :=
  ⟨bytesToHash256 b.prev_txid, b.vout.bv, b.sequence.bv, bytesToHash256 b.script_sig_hash, optHash b.annex_hash,
    bytesToHash256 b.spent_script_hash⟩
def tapView (t : jets.tx.TapView) : Simplicity.Tx.TapView :=
  ⟨t.leaf_version.bv, bytesToHash256 t.internal_key, bytesToHash256 t.script_cmr, t.path.val.map bytesToHash256⟩
def tapCache (t : jets.tx.TapCache) : Simplicity.Tx.TapCache :=
  ⟨bytesToHash256 t.tapleaf_hash, bytesToHash256 t.tappath_hash, bytesToHash256 t.tap_env_hash⟩

structure Rep (s : Ctx8State) (c : Sha256Ctx8) : Prop where
  off : s.pending.length = s.bytes % 64
  hash : toHash256 c.h = s.h
  count : c.bytes.val = s.bytes % 2^64
  block : toBytesList c.block = s.pending ++ List.replicate (64 - s.pending.length) 0#8

def empty (a : State) (n : Std.U64) : Sha256Ctx8 := ⟨a, Array.repeat 64#usize 0#u8, n⟩

def HashResult (x : Option Hash256) (r : core.result.Result Hash jets.JetError) : Prop :=
  match r with
  | .Err e => x = none ∧ e = .Failed
  | .Ok a => x = some (bytesToHash256 a)

def lockResult : Option Unit → core.result.Result Unit jets.JetError
  | none => .Err .Failed
  | some _ => .Ok ()

variable {s : Ctx8State} {c : Sha256Ctx8}

theorem Rep.offset (h : Rep s c) : c.bytes.val % 64 = s.pending.length := by
  rw [h.count, h.off, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2^64)]

theorem empty_rep (a : State) (n : Std.U64) (h : n.val % 64 = 0) : Rep ⟨toHash256 a, [], n.val⟩ (empty a n) := by
  refine ⟨h.symm, rfl, (Nat.mod_eq_of_lt n.hBounds).symm, ?_⟩
  rw [empty, toBytesList_repeat]
  rfl

theorem stream_refines : stream ⦃ Rep ctx8Init ⦄ := by
  have h := empty_rep sha256.IV 0#u64 rfl
  rw [iv_refines] at h
  exact WP.exists_imp_spec ⟨_, rfl, h⟩

theorem append_bytes (s : Ctx8State) (a b : Ctx8.Bytes) : ctx8AppendBytes s (a ++ b) = ctx8AppendBytes (ctx8AppendBytes s a) b :=
  List.foldl_append

private theorem Rep.blockOffset (h : Rep s c) :
    (UScalar.cast .Usize (c.bytes &&& 63#u64)).val = s.pending.length := by
  rw [UScalar.cast_val_eq, UScalar.val_and, show (63#u64).val = 2^6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
  · exact h.offset
  · cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega

theorem ctx8_append_bytes_refines (h : Rep s c) (data : Slice Std.U8) :
    ctx8_append_bytes c data ⦃ Rep (ctx8AppendBytes s (data.val.map UScalar.bv)) ⦄ := by
  unfold ctx8_append_bytes ctx8_append_bytes_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => data.length - i.val)
    (inv := fun (a, i) => Rep (ctx8AppendBytes s ((data.val.take i.val).map UScalar.bv)) a)
  · rintro ⟨a, i⟩ ha
    dsimp only at ha
    unfold ctx8_append_bytes_loop.body
    simp only [slice_len_ok, bind_tc_ok, UScalar.lt_equiv, Slice.len_val]
    split
    · rename_i hi
      obtain ⟨j, ej, vj⟩ := usize_succ_of_index data i hi
      let t := ctx8AppendBytes s ((data.val.take i.val).map UScalar.bv)
      change Rep t a at ha
      let off : Std.Usize := UScalar.cast .Usize (a.bytes &&& 63#u64)
      have he : off.val = t.pending.length := ha.blockOffset
      have ht : t.pending.length = t.bytes % 64 := ha.off
      have hc : (a.bytes.bv + (1#u64).bv).toNat = (t.bytes + 1) % 2^64 := by
        rw [BitVec.toNat_add, UScalar.bv_toNat, ha.count, Nat.mod_add_mod]
        rfl

      have index : Array.index_mut_usize a.block off ⦃ fun (_, back) => back = a.block.set off ⦄ := by
        have hoff : off.val < a.block.val.length := (Array.length_eq _).symm ▸ show off.val < 64 by omega
        unfold Array.index_mut_usize
        step
      obtain ⟨⟨_, back⟩, ei, hb⟩ := WP.spec_imp_exists index
      dsimp only at hb
      subst back
      let x := data.val[i.val]
      have fill : toBytesList (a.block.set off x) = (t.pending ++ [x.bv]) ++ List.replicate (63 - t.pending.length) 0#8 := by
        rw [toBytesList_set, ha.block, he, fill_byte _ _ (by omega)]
      unfold off at ei
      simp only [lift, slice_index_usize_ok data i hi, ei, bind_tc_ok, uncurry, u64_wrap_add, ej]
      have next : ctx8AppendBytes s ((data.val.take j.val).map UScalar.bv) = t.push x.bv := by
        rw [vj, List.take_succ_eq_append_getElem hi, List.map_append, append_bytes]
        rfl

      by_cases hf : off = 63#usize
      · have h63 : t.pending.length = 63 := he.symm.trans (congrArg UScalar.val hf)
        obtain ⟨out, eo, ho⟩ := compress_refines a.h (a.block.set off x)
        unfold off x at eo
        unfold off at hf
        simp only [if_pos hf, eo, bind_tc_ok, uncurry, WP.spec_ok, next, Ctx8State.push, if_pos h63]
        refine ⟨⟨?_, ?_, hc, ?_⟩, by omega⟩
        · change 0 = (t.bytes + 1) % 64
          omega
        · simp only [ho, ha.hash, fill, h63, Nat.sub_self, List.replicate_zero, List.append_nil]
        · rw [toBytesList_repeat]
          rfl

      · have h63 : t.pending.length ≠ 63 := fun e => hf (UScalar.eq_of_val_eq (he.trans e))
        unfold off at hf
        simp only [if_neg hf, bind_tc_ok, uncurry, WP.spec_ok, next, Ctx8State.push, if_neg h63]
        refine ⟨⟨?_, ha.hash, hc, by simpa [off, x] using fill⟩, by omega⟩
        simp
        omega

    · rename_i hi
      rw [List.take_of_length_le (Nat.le_of_not_lt hi)] at ha
      exact (WP.spec_ok _).mpr ha

  · exact h

theorem append_array {n} (h : Rep s c) (a : Array Std.U8 n) :
    ctx8_append_bytes c (Array.to_slice a) ⦃ Rep (ctx8AppendBytes s (toBytesList a)) ⦄ :=
  ctx8_append_bytes_refines h _

theorem append_hash (h : Rep s c) (a : Hash) :
    ctx8_append_bytes c (Array.to_slice a) ⦃ Rep (ctx8AppendBytes s (bytesToHash256 a).toBytes) ⦄ := by
  rw [bytesToHash256_toBytes]
  exact append_array h a

theorem finish_refines (h : Rep s c) : finish c ⦃ fun a => bytesToHash256 a = ctx8Finalize s ⦄ := by
  obtain ⟨out, eo, ho⟩ := finalize_refines c.h c.block c.bytes _ h.offset.symm h.block
  obtain ⟨a, ea, ha⟩ := state_to_bytes_refines out
  have pad : SHA256.padding c.bytes.val = SHA256.padding s.bytes := by
    unfold SHA256.padding
    rw [h.offset, h.off, h.count,
        show BitVec.ofNat 64 (s.bytes % 2^64 * 8) = BitVec.ofNat 64 (s.bytes * 8) from BitVec.eq_of_toNat_eq (Nat.mod_mul_mod ..)]
  rw [h.hash, pad] at ho
  exact WP.exists_imp_spec ⟨a, by rw [finish, eo, bind_tc_ok, ea], (bytesToHash256_of_toBytesList ha).trans ho⟩

theorem append_opt_refines (h : Rep s c) (x : OptHash) : append_opt c x ⦃ Rep (ctx8AppendBytes s (optBytes (optHash x))) ⦄ := by
  simp only [append_opt, optHash, lift, bind_tc_ok]
  split
  · sbind append_array h _ => _ h'
    rw [optBytes,
      show (1 : BitVec 8) :: (bytesToHash256 x.digest).toBytes = [1] ++ (bytesToHash256 x.digest).toBytes from rfl,
      append_bytes]
    exact append_hash h' x.digest
  · exact append_array h _

theorem append_outpoint_refines (h : Rep s c) (a : Hash) (v : Std.U32) :
    append_outpoint c a v ⦃ Rep (ctx8AppendBytes s (outpointBytes (bytesToHash256 a) v.bv)) ⦄ := by
  obtain ⟨b, eb, hb⟩ := to_be_bytes_bv v
  simp only [append_outpoint, lift, bind_tc_ok, eb, outpointBytes, append_bytes, ← hb]
  exact WP.spec_bind (append_hash h _) fun _ h' => append_array h' _

theorem compress_hashes (tag : State) (a b : Hash) :
    ∃ out, sha256.compress_2x32 tag a b = ok out ∧
      toHash256 out = SHA256.compress2x32 (toHash256 tag) (bytesToHash256 a) (bytesToHash256 b) :=
  compress_2x32_refines tag a b _ _ (bytesToHash256_toBytes a).symm (bytesToHash256_toBytes b).symm

theorem pair_refines (a b : Hash) : jets.tx.pair a b ⦃ fun x =>
  bytesToHash256 x = Simplicity.Tx.pair (bytesToHash256 a) (bytesToHash256 b) ⦄ := by
  obtain ⟨out, eo, ho⟩ := compress_hashes sha256.IV a b
  have h := finish_refines (empty_rep out 64#u64 rfl)
  rw [ho, iv_refines] at h
  rw [jets.tx.pair, eo, bind_tc_ok]
  exact h

theorem triple_refines (a b d : Hash) :
    jets.tx.triple a b d ⦃ fun x =>
      bytesToHash256 x = Simplicity.Tx.triple (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 d) ⦄ := by
  obtain ⟨out, eo, ho⟩ := compress_hashes sha256.IV a b
  have h := empty_rep out 64#u64 rfl
  rw [ho, iv_refines] at h
  simp only [jets.tx.triple, eo, bind_tc_ok, lift]
  exact WP.spec_bind (append_hash h d) fun _ h' => finish_refines h'

theorem tagged_hash_refines (tag : State) (a b : Hash) :
    tagged_hash tag a b ⦃ fun x =>
      bytesToHash256 x = taggedHash (toHash256 tag) (bytesToHash256 a) (bytesToHash256 b) ⦄ := by
  obtain ⟨out, eo, ho⟩ := compress_hashes tag a b
  have h := finish_refines (empty_rep out 128#u64 rfl)
  rw [ho] at h
  rw [tagged_hash, eo, bind_tc_ok]
  exact h

theorem leaf_refines (tag : State) (v : Std.U8) (a : Hash) :
    leaf tag v a ⦃ fun x => bytesToHash256 x = tapleafHash (toHash256 tag) v.bv (bytesToHash256 a) ⦄ := by
  simp only [leaf, lift, bind_tc_ok]
  sbind append_array (empty_rep tag 64#u64 rfl) _ => _ h
  sbind append_hash h a => _ h'
  unfold tapleafHash
  rw [show v.bv :: 32 :: (bytesToHash256 a).toBytes = [v.bv, 32] ++ (bytesToHash256 a).toBytes from rfl, append_bytes]
  exact finish_refines h'

theorem build_tapleaf_simplicity_refines (tag : State) (a : Hash) :
    build_tapleaf_simplicity tag a ⦃ fun x =>
      bytesToHash256 x = buildTapleafSimplicity (toHash256 tag) (bytesToHash256 a) ⦄ :=
  leaf_refines tag 190#u8 a

theorem path_hash_refines (rows : Slice Hash) : path_hash rows ⦃ fun x =>
  bytesToHash256 x = tappathHash (rows.val.map bytesToHash256) ⦄ := by
  unfold path_hash
  sbind stream_refines => init hi
  suffices path_hash_loop rows init 0#usize
      ⦃ Rep (ctx8AppendBytes ctx8Init ((rows.val.map bytesToHash256).flatMap Hash256.toBytes)) ⦄ from
    WP.spec_bind this fun _ h => finish_refines h

  unfold path_hash_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => rows.length - i.val)
    (inv := fun (p, i) => Rep (ctx8AppendBytes ctx8Init (((rows.val.take i.val).map bytesToHash256).flatMap Hash256.toBytes)) p)
  · rintro ⟨a, i⟩ ha
    dsimp only at ha
    simp only [path_hash_loop.body, slice_len_ok, bind_tc_ok, UScalar.lt_equiv, Slice.len_val]
    split
    · rename_i h
      obtain ⟨j, ej, vj⟩ := usize_succ_of_index rows i h
      simp only [slice_index_usize_ok rows i h, lift, bind_tc_ok, ej]
      refine WP.spec_bind (append_hash ha _) fun _ hb => ?_
      simp only [WP.spec_ok, vj, List.take_succ_eq_append_getElem h, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton, append_bytes]
      exact ⟨hb, by omega⟩

    · rename_i h
      rw [List.take_of_length_le (Nat.le_of_not_lt h)] at ha
      exact (WP.spec_ok _).mpr ha

  · exact hi

theorem compute_tap_cache_refines (t : jets.tx.TapView) (tag : State) :
    compute_tap_cache t tag ⦃ fun a => tapCache a = computeTapCache (toHash256 tag) (tapView t) ⦄ := by
  unfold compute_tap_cache
  sbind leaf_refines _ _ _ => _ leafHash
  sbind path_hash_refines _ => _ pathHash
  sbind triple_refines _ _ _ => _ envHash
  simp only [WP.spec_ok, tapCache, computeTapCache, tapView, tapEnvHash, envHash, leafHash, pathHash]

private theorem compare_loop_refines (a b : Hash) (i : Std.Usize) :
    jets.tx.compare_loop a b i ⦃ fun z =>
      (z < 0#i8 ↔ lexLess ((toBytesList a).drop i.val) ((toBytesList b).drop i.val)) ∧
        (z = 0#i8 ↔ a.val.drop i.val = b.val.drop i.val) ⦄ := by
  induction i using WellFounded.induction (measure (fun i : Std.Usize => 32 - i.val)).wf with
  | h i ih =>
    rw [jets.tx.compare_loop, loop.eq_1]
    simp only [jets.tx.compare_loop.body.eq_def a b i]
    by_cases hi : i < 32#usize
    · rw [if_pos hi]
      change i.val < 32 at hi
      have ia : i.val < a.val.length := (Array.length_eq _).symm ▸ hi
      have ib : i.val < b.val.length := (Array.length_eq _).symm ▸ hi
      simp only [array_index_eq a i hi, array_index_eq b i hi, bind_tc_ok, bne_iff_ne, toBytesList, ← List.map_drop,
        List.drop_eq_getElem_cons ia, List.drop_eq_getElem_cons ib, List.map_cons, lexLess, List.cons.injEq]

      by_cases e : a.val[i.val] = b.val[i.val]
      · obtain ⟨j, ej, vj⟩ := usize_succ_of_index a.to_slice i ia
        have q := ih j (show 32 - j.val < 32 - i.val by omega)
        simp only [toBytesList, ← List.map_drop, vj] at q
        simp only [e, ne_eq, not_true_eq_false, ↓reduceIte, ej, bind_tc_ok, true_and]
        exact q

      · have ne : a.val[i.val].bv ≠ b.val[i.val].bv := fun he => e (UScalar.eq_of_val_eq (congrArg BitVec.toNat he))
        rw [if_pos e, if_neg ne]
        simp only [e, false_and, decide_eq_true_eq]
        by_cases lt : a.val[i.val] < b.val[i.val]
        · rw [if_pos lt]
          exact (WP.spec_ok _).mpr ⟨iff_of_true (by decide) lt, iff_of_false (by decide) id⟩
        · rw [if_neg lt]
          exact (WP.spec_ok _).mpr ⟨iff_of_false (by decide) lt, iff_of_false (by decide) id⟩

    · rw [if_neg hi]
      have ha : a.val.length ≤ i.val := (Array.length_eq _).symm ▸ Nat.le_of_not_lt hi
      have hb : b.val.length ≤ i.val := (Array.length_eq _).symm ▸ Nat.le_of_not_lt hi
      simp only [WP.spec_ok, toBytesList, ← List.map_drop, List.drop_eq_nil_of_le ha, List.drop_eq_nil_of_le hb, List.map_nil, lexLess]
      decide

theorem compare_refines (a b : Hash) : jets.tx.compare a b ⦃ fun z =>
    (z < 0#i8 ↔ lexLess (bytesToHash256 a).toBytes (bytesToHash256 b).toBytes) ∧ (z = 0#i8 ↔ a = b) ⦄ := by
  obtain ⟨z, ez, l, e⟩ := WP.spec_imp_exists (compare_loop_refines a b 0#usize)
  rw [bytesToHash256_toBytes, bytesToHash256_toBytes]
  exact WP.exists_imp_spec ⟨_, ez, l, e.trans ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩⟩

theorem build_tapbranch_refines (tag : State) (a b : Hash) :
    build_tapbranch tag a b ⦃ fun x =>
      bytesToHash256 x = buildTapbranch (toHash256 tag) (bytesToHash256 a) (bytesToHash256 b) ⦄ := by
  unfold build_tapbranch
  sbind compare_refines _ _ => _ ⟨lt, _⟩
  simp only [buildTapbranch, lt]
  split <;> exact tagged_hash_refines _ _ _

section -- Taproot tweak

open SimplicityCore.Verification.Jets.Secp jets.secp256k1_arith

theorem bytes_state (a : Hash) : ∃ t, sha256.bytes_to_state a = ok t ∧ toHash256 t = bytesToHash256 a :=
  let ⟨t, et, ht⟩ := bytes_to_state_refines a
  ⟨t, et, hash256_toBytes_injective (ht.trans (bytesToHash256_toBytes a).symm)⟩

theorem tweak_add_refines (a b : Hash) :
    jets.secp256k1_curve.tweak_add a b ⦃ HashResult (tweakAdd (bytesToHash256 a) (bytesToHash256 b)) ⦄ := by
  obtain ⟨k, ek, hk⟩ := bytes_state a
  obtain ⟨d, ed, hd⟩ := bytes_state b
  obtain ⟨x, ex, hx, _⟩ := reverse_refines k
  obtain ⟨t, et, ht, _⟩ := reverse_refines d
  obtain ⟨p, hp, ep⟩ := normalize fieldMod x
  obtain ⟨q, hq, eq⟩ := normalize scalarMod t
  rw [hk] at hx
  rw [hd] at ht

  simp only [jets.secp256k1_curve.tweak_add, ek, ed, ex, et, bind_tc_ok, fe_normalize, scalar_normalize, hp, hq, equal_refines, ep, eq,
      tweakAdd, ← hx, ← ht, feNorm, scNorm]
  split_ifs with hpk hs
  all_goals try exact (WP.spec_ok _).mpr ⟨by simp [Bool.eq_false_iff.mpr ‹¬_ = true›], rfl⟩

  obtain ⟨o, ho, eo⟩ := WP.spec_imp_exists (decompress_spec false x)
  simp only [hpk, hs, Bool.true_and, ho, bind_tc_ok, ← eo]
  rcases o with _ | pt
  · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

  have red : Reduced (xy pt) := liftX_reduced ((beq_iff_eq.mp hpk) ▸ Nat.mod_lt (limbsVal x) secpP_prime.pos) eo.symm
  obtain ⟨j, hj, _, ej⟩ := WP.spec_imp_exists (ecmult_spec ONE (pt, ONE) t red)
  obtain ⟨r, hr, er⟩ := WP.spec_imp_exists (normalize_spec j)
  rw [ej, xyz, one_val] at er
  dsimp only at er
  simp only [hj, hr, bind_tc_ok, optXY]
  rw [show (guard True : Option Unit) = some () from rfl]
  have bind_some {α β : Type} (u : α) (f : α → Option β) : (some u >>= f) = f u := rfl
  rw [bind_some, bind_some, ← er]
  rcases r with _ | ⟨u, v⟩
  · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

  obtain ⟨z, ez, hz⟩ := bytes_spec u
  simp only [uncurry, ez, bind_tc_ok, WP.spec_ok, HashResult]
  rw [bytesToHash256_of_toBytesList hz]
  rfl

theorem build_taptweak_refines (tag : State) (a b : Hash) :
    build_taptweak tag a b ⦃ HashResult (buildTaptweak (toHash256 tag) (bytesToHash256 a) (bytesToHash256 b)) ⦄ := by
  unfold build_taptweak buildTaptweak
  sbind tagged_hash_refines _ _ _ => _ hx
  rw [← hx]
  exact tweak_add_refines _ _

end

section -- Sequence and locktime

theorem sequence_final_step (x : Std.U32) (z : Bool) :
    (if x != core.num.U32.MAX then ok false else ok z) = ok (z && x.bv == 0xffffffff) := by
  rw [bne_eq, show (x == core.num.U32.MAX) = (x.bv == 0xffffffff) from rfl]
  cases x.bv == 0xffffffff <;> cases z <;> rfl

theorem sequence_time_flag (x : Std.U32) : (x &&& 4194304#u32 != 0#u32) = (x.bv &&& 4194304 != 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, bne_iff_ne]
  exact not_congr ⟨congrArg UScalar.bv, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩

theorem tx_lock_height_refines (x : Std.U32) (f : Bool) : tx_lock_height x f = ok ⟨txLockHeight x.bv f⟩ := by
  cases f
  · simp [tx_lock_height, txLockHeight, BitVec.lt_def, UScalar.bv_toNat]
    split <;> rfl
  · rfl

theorem tx_lock_time_refines (x : Std.U32) (f : Bool) : tx_lock_time x f = ok ⟨txLockTime x.bv f⟩ := by
  cases f
  · simp [tx_lock_time, txLockTime, BitVec.le_def, UScalar.bv_toNat]
    split <;> rfl
  · rfl

theorem check_lock_refines (x y : Std.U32) : check_lock x y = ok (lockResult (checkLock x.bv y.bv)) := by
  unfold check_lock checkLock
  split_ifs <;> first | rfl | contradiction

theorem check_lock_height_refines (x y : Std.U32) (f : Bool) :
    check_lock_height x y f = ok (lockResult (checkLockHeight x.bv y.bv f)) := by
  rw [check_lock_height, tx_lock_height_refines, bind_tc_ok, check_lock_refines]
  rfl

theorem check_lock_time_refines (x y : Std.U32) (f : Bool) :
    check_lock_time x y f = ok (lockResult (checkLockTime x.bv y.bv f)) := by
  rw [check_lock_time, tx_lock_time_refines, bind_tc_ok, check_lock_refines]
  rfl

end

end SimplicityCore.Verification.Tx
