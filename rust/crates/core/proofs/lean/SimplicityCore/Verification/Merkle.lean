/- Total-correctness refinement proofs for `simplicity_core::merkle`
against the pure-kernel specification `Simplicity.Merkle`.

Proves all 34 precomputed BIP-340 IV constants and all 34 Merkle root
constructors (`tmr_*`, `cmr_*`, `imr_*`, `hidden_identity_hash`, `ihr_finalize`, `amr_*`) terminate
without panicking and match `Simplicity.Merkle` byte for byte, together with
`@[step]` specifications for compositional downstream proofs. -/
import SimplicityCore.Extraction
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Verification.Sha256

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Sha256

namespace SimplicityCore.Verification.Merkle

open simplicity_core

/-! ### Byte-array abstraction bridge -/

/-- Interpret an extracted 32-byte digest array as a `Simplicity.Hash256`
(eight big-endian 32-bit words). -/
def bytesToHash256 (a : Array Std.U8 32#usize) : Simplicity.Hash256 :=
  let b (i : Nat) (hi : i < 32) : BitVec 8 := (a.val[i]'(by rw [a.property]; exact hi)).bv
  { w0 := b 0 (by decide) ++ b 1 (by decide) ++ b 2 (by decide) ++ b 3 (by decide)
    w1 := b 4 (by decide) ++ b 5 (by decide) ++ b 6 (by decide) ++ b 7 (by decide)
    w2 := b 8 (by decide) ++ b 9 (by decide) ++ b 10 (by decide) ++ b 11 (by decide)
    w3 := b 12 (by decide) ++ b 13 (by decide) ++ b 14 (by decide) ++ b 15 (by decide)
    w4 := b 16 (by decide) ++ b 17 (by decide) ++ b 18 (by decide) ++ b 19 (by decide)
    w5 := b 20 (by decide) ++ b 21 (by decide) ++ b 22 (by decide) ++ b 23 (by decide)
    w6 := b 24 (by decide) ++ b 25 (by decide) ++ b 26 (by decide) ++ b 27 (by decide)
    w7 := b 28 (by decide) ++ b 29 (by decide) ++ b 30 (by decide) ++ b 31 (by decide) }

private theorem wordToBytes_injective {w₁ w₂ : BitVec 32}
    (h : Simplicity.Hash256.wordToBytes w₁ = Simplicity.Hash256.wordToBytes w₂) : w₁ = w₂ := by
  have h0 := congrArg (·[0]?) h
  have h1 := congrArg (·[1]?) h
  have h2 := congrArg (·[2]?) h
  have h3 := congrArg (·[3]?) h
  simp only [Simplicity.Hash256.wordToBytes, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at h0 h1 h2 h3
  rw [← Simplicity.Hash256.wordToBytes_roundtrip w₁,
      ← Simplicity.Hash256.wordToBytes_roundtrip w₂, h0, h1, h2, h3]

theorem hash256_toBytes_injective {h₁ h₂ : Simplicity.Hash256}
    (h : h₁.toBytes = h₂.toBytes) : h₁ = h₂ := by
  cases h₁; cases h₂
  simp only [Simplicity.Hash256.toBytes, Simplicity.Hash256.wordToBytes, List.cons_append,
    List.nil_append, List.cons.injEq] at h
  rcases h with ⟨a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3,
                 e0, e1, e2, e3, f0, f1, f2, f3, g0, g1, g2, g3, h0, h1, h2, h3, _⟩
  congr 1 <;> apply wordToBytes_injective <;> simp [Simplicity.Hash256.wordToBytes, *]

@[simp] theorem bytesToHash256_toBytes (a : Array Std.U8 32#usize) :
    (bytesToHash256 a).toBytes = toBytesList a := by
  obtain ⟨l, hl⟩ := a
  match l, hl with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    simp [bytesToHash256, Simplicity.Hash256.toBytes, Simplicity.Hash256.wordToBytes_concat, toBytesList]

theorem bytesToHash256_eq_iff (a : Array Std.U8 32#usize) (h : Simplicity.Hash256) :
    bytesToHash256 a = h ↔ toBytesList a = h.toBytes :=
  ⟨fun heq => by rw [← heq, bytesToHash256_toBytes],
   fun heq => hash256_toBytes_injective ((bytesToHash256_toBytes a).trans heq)⟩

theorem bytesToHash256_of_toBytesList {a : Array Std.U8 32#usize} {h : Simplicity.Hash256}
    (heq : toBytesList a = h.toBytes) : bytesToHash256 a = h :=
  (bytesToHash256_eq_iff a h).mpr heq

/-! ### Reusable compression-chain refinement helpers -/

private theorem chain_id {iv : Array Std.U32 8#usize} {ivS : Simplicity.Hash256}
    (hiv : toHash256 iv = ivS) :
    ∃ out, sha256.state_to_bytes iv = ok out ∧ toBytesList out = ivS.toBytes := by
  obtain ⟨out, hout, hres⟩ := state_to_bytes_refines iv
  exact ⟨out, hout, hres.trans (congrArg Simplicity.Hash256.toBytes hiv)⟩

private theorem chain_half {iv : Array Std.U32 8#usize} {ivS : Simplicity.Hash256}
    (hiv : toHash256 iv = ivS) (x : Array Std.U8 32#usize) :
    ∃ out, (do let s ← sha256.compress_half iv x; sha256.state_to_bytes s) = ok out ∧
      toBytesList out = (Simplicity.SHA256.compressHalf ivS (bytesToHash256 x)).toBytes := by
  obtain ⟨s, hs, hs'⟩ :=
    compress_half_refines iv x (bytesToHash256 x) (bytesToHash256_toBytes x).symm
  obtain ⟨out, hout, hout'⟩ := state_to_bytes_refines s
  exact ⟨out, by simp [hs, hout], by rw [hout', hs', hiv]⟩

private theorem chain_2x32 {iv : Array Std.U32 8#usize} {ivS : Simplicity.Hash256}
    (hiv : toHash256 iv = ivS) (x y : Array Std.U8 32#usize) :
    ∃ out, (do let s ← sha256.compress_2x32 iv x y; sha256.state_to_bytes s) = ok out ∧
      toBytesList out =
        (Simplicity.SHA256.compress2x32 ivS (bytesToHash256 x) (bytesToHash256 y)).toBytes := by
  obtain ⟨s, hs, hs'⟩ := compress_2x32_refines iv x y (bytesToHash256 x) (bytesToHash256 y)
    (bytesToHash256_toBytes x).symm (bytesToHash256_toBytes y).symm
  obtain ⟨out, hout, hout'⟩ := state_to_bytes_refines s
  exact ⟨out, by simp [hs, hout], by rw [hout', hs', hiv]⟩

private theorem chain_weight {iv : Array Std.U32 8#usize} {ivS : Simplicity.Hash256}
    (hiv : toHash256 iv = ivS) (w : Std.U64) (x : Array Std.U8 32#usize) :
    ∃ out, (do let s ← sha256.compress_weight_then_32 iv w x; sha256.state_to_bytes s) = ok out ∧
      toBytesList out =
        (Simplicity.SHA256.compressWeightThen32 ivS w.bv (bytesToHash256 x)).toBytes := by
  obtain ⟨s, hs, hs'⟩ :=
    compress_weight_then_32_refines iv w x (bytesToHash256 x) (bytesToHash256_toBytes x).symm
  obtain ⟨out, hout, hout'⟩ := state_to_bytes_refines s
  exact ⟨out, by simp [hs, hout], by rw [hout', hs', hiv]⟩

private theorem chain_half_2x32 {iv : Array Std.U32 8#usize} {ivS : Simplicity.Hash256}
    (hiv : toHash256 iv = ivS) (a b c : Array Std.U8 32#usize) :
    ∃ out, (do let s1 ← sha256.compress_half iv a
               let s2 ← sha256.compress_2x32 s1 b c
               sha256.state_to_bytes s2) = ok out ∧
      toBytesList out =
        (Simplicity.SHA256.compress2x32
          (Simplicity.SHA256.compressHalf ivS (bytesToHash256 a))
          (bytesToHash256 b) (bytesToHash256 c)).toBytes := by
  obtain ⟨s1, hs1, hs1'⟩ :=
    compress_half_refines iv a (bytesToHash256 a) (bytesToHash256_toBytes a).symm
  obtain ⟨s2, hs2, hs2'⟩ := compress_2x32_refines s1 b c (bytesToHash256 b) (bytesToHash256 c)
    (bytesToHash256_toBytes b).symm (bytesToHash256_toBytes c).symm
  obtain ⟨out, hout, hout'⟩ := state_to_bytes_refines s2
  exact ⟨out, by simp [hs1, hs2, hout], by rw [hout', hs2', hs1', hiv]⟩

private theorem chain_2x32_2x32 {iv : Array Std.U32 8#usize} {ivS : Simplicity.Hash256}
    (hiv : toHash256 iv = ivS) (a b c d : Array Std.U8 32#usize) :
    ∃ out, (do let s1 ← sha256.compress_2x32 iv a b
               let s2 ← sha256.compress_2x32 s1 c d
               sha256.state_to_bytes s2) = ok out ∧
      toBytesList out =
        (Simplicity.SHA256.compress2x32
          (Simplicity.SHA256.compress2x32 ivS (bytesToHash256 a) (bytesToHash256 b))
          (bytesToHash256 c) (bytesToHash256 d)).toBytes := by
  obtain ⟨s1, hs1, hs1'⟩ := compress_2x32_refines iv a b (bytesToHash256 a) (bytesToHash256 b)
    (bytesToHash256_toBytes a).symm (bytesToHash256_toBytes b).symm
  obtain ⟨s2, hs2, hs2'⟩ := compress_2x32_refines s1 c d (bytesToHash256 c) (bytesToHash256 d)
    (bytesToHash256_toBytes c).symm (bytesToHash256_toBytes d).symm
  obtain ⟨out, hout, hout'⟩ := state_to_bytes_refines s2
  exact ⟨out, by simp [hs1, hs2, hout], by rw [hout', hs2', hs1', hiv]⟩

private theorem chain_half_2x32_2x32 {iv : Array Std.U32 8#usize} {ivS : Simplicity.Hash256}
    (hiv : toHash256 iv = ivS) (a b c l r : Array Std.U8 32#usize) :
    ∃ out, (do let s1 ← sha256.compress_half iv a
               let s2 ← sha256.compress_2x32 s1 b c
               let s3 ← sha256.compress_2x32 s2 l r
               sha256.state_to_bytes s3) = ok out ∧
      toBytesList out =
        (Simplicity.SHA256.compress2x32
          (Simplicity.SHA256.compress2x32
            (Simplicity.SHA256.compressHalf ivS (bytesToHash256 a))
            (bytesToHash256 b) (bytesToHash256 c))
          (bytesToHash256 l) (bytesToHash256 r)).toBytes := by
  obtain ⟨s1, hs1, hs1'⟩ :=
    compress_half_refines iv a (bytesToHash256 a) (bytesToHash256_toBytes a).symm
  obtain ⟨s2, hs2, hs2'⟩ := compress_2x32_refines s1 b c (bytesToHash256 b) (bytesToHash256 c)
    (bytesToHash256_toBytes b).symm (bytesToHash256_toBytes c).symm
  obtain ⟨s3, hs3, hs3'⟩ := compress_2x32_refines s2 l r (bytesToHash256 l) (bytesToHash256 r)
    (bytesToHash256_toBytes l).symm (bytesToHash256_toBytes r).symm
  obtain ⟨out, hout, hout'⟩ := state_to_bytes_refines s3
  exact ⟨out, by simp [hs1, hs2, hs3, hout], by rw [hout', hs3', hs2', hs1', hiv]⟩

private theorem chain_2x32_2x32_2x32 {iv : Array Std.U32 8#usize} {ivS : Simplicity.Hash256}
    (hiv : toHash256 iv = ivS) (a b c d l r : Array Std.U8 32#usize) :
    ∃ out, (do let s1 ← sha256.compress_2x32 iv a b
               let s2 ← sha256.compress_2x32 s1 c d
               let s3 ← sha256.compress_2x32 s2 l r
               sha256.state_to_bytes s3) = ok out ∧
      toBytesList out =
        (Simplicity.SHA256.compress2x32
          (Simplicity.SHA256.compress2x32
            (Simplicity.SHA256.compress2x32 ivS (bytesToHash256 a) (bytesToHash256 b))
            (bytesToHash256 c) (bytesToHash256 d))
          (bytesToHash256 l) (bytesToHash256 r)).toBytes := by
  obtain ⟨s1, hs1, hs1'⟩ := compress_2x32_refines iv a b (bytesToHash256 a) (bytesToHash256 b)
    (bytesToHash256_toBytes a).symm (bytesToHash256_toBytes b).symm
  obtain ⟨s2, hs2, hs2'⟩ := compress_2x32_refines s1 c d (bytesToHash256 c) (bytesToHash256 d)
    (bytesToHash256_toBytes c).symm (bytesToHash256_toBytes d).symm
  obtain ⟨s3, hs3, hs3'⟩ := compress_2x32_refines s2 l r (bytesToHash256 l) (bytesToHash256 r)
    (bytesToHash256_toBytes l).symm (bytesToHash256_toBytes r).symm
  obtain ⟨out, hout, hout'⟩ := state_to_bytes_refines s3
  exact ⟨out, by simp [hs1, hs2, hs3, hout], by rw [hout', hs3', hs2', hs1', hiv]⟩

/-! ### BIP-340 IV constant refinements (34) -/

-- TMR (3)
theorem tmr_unit_iv_refines : toHash256 merkle.TMR_UNIT_IV = Simplicity.Merkle.tmrUnitIv := by
  unfold toHash256 merkle.TMR_UNIT_IV Simplicity.Merkle.tmrUnitIv; decide +kernel
theorem tmr_sum_iv_refines : toHash256 merkle.TMR_SUM_IV = Simplicity.Merkle.tmrSumIv := by
  unfold toHash256 merkle.TMR_SUM_IV Simplicity.Merkle.tmrSumIv; decide +kernel
theorem tmr_prod_iv_refines : toHash256 merkle.TMR_PROD_IV = Simplicity.Merkle.tmrProdIv := by
  unfold toHash256 merkle.TMR_PROD_IV Simplicity.Merkle.tmrProdIv; decide +kernel

-- CMR (13)
theorem cmr_unit_iv_refines : toHash256 merkle.CMR_UNIT_IV = Simplicity.Merkle.cmrUnitIv := by
  unfold toHash256 merkle.CMR_UNIT_IV Simplicity.Merkle.cmrUnitIv; decide +kernel
theorem cmr_iden_iv_refines : toHash256 merkle.CMR_IDEN_IV = Simplicity.Merkle.cmrIdenIv := by
  unfold toHash256 merkle.CMR_IDEN_IV Simplicity.Merkle.cmrIdenIv; decide +kernel
theorem cmr_injl_iv_refines : toHash256 merkle.CMR_INJL_IV = Simplicity.Merkle.cmrInjlIv := by
  unfold toHash256 merkle.CMR_INJL_IV Simplicity.Merkle.cmrInjlIv; decide +kernel
theorem cmr_injr_iv_refines : toHash256 merkle.CMR_INJR_IV = Simplicity.Merkle.cmrInjrIv := by
  unfold toHash256 merkle.CMR_INJR_IV Simplicity.Merkle.cmrInjrIv; decide +kernel
theorem cmr_take_iv_refines : toHash256 merkle.CMR_TAKE_IV = Simplicity.Merkle.cmrTakeIv := by
  unfold toHash256 merkle.CMR_TAKE_IV Simplicity.Merkle.cmrTakeIv; decide +kernel
theorem cmr_drop_iv_refines : toHash256 merkle.CMR_DROP_IV = Simplicity.Merkle.cmrDropIv := by
  unfold toHash256 merkle.CMR_DROP_IV Simplicity.Merkle.cmrDropIv; decide +kernel
theorem cmr_comp_iv_refines : toHash256 merkle.CMR_COMP_IV = Simplicity.Merkle.cmrCompIv := by
  unfold toHash256 merkle.CMR_COMP_IV Simplicity.Merkle.cmrCompIv; decide +kernel
theorem cmr_case_iv_refines : toHash256 merkle.CMR_CASE_IV = Simplicity.Merkle.cmrCaseIv := by
  unfold toHash256 merkle.CMR_CASE_IV Simplicity.Merkle.cmrCaseIv; decide +kernel
theorem cmr_pair_iv_refines : toHash256 merkle.CMR_PAIR_IV = Simplicity.Merkle.cmrPairIv := by
  unfold toHash256 merkle.CMR_PAIR_IV Simplicity.Merkle.cmrPairIv; decide +kernel
theorem cmr_disconnect_iv_refines :
    toHash256 merkle.CMR_DISCONNECT_IV = Simplicity.Merkle.cmrDisconnectIv := by
  unfold toHash256 merkle.CMR_DISCONNECT_IV Simplicity.Merkle.cmrDisconnectIv; decide +kernel
theorem cmr_witness_iv_refines :
    toHash256 merkle.CMR_WITNESS_IV = Simplicity.Merkle.cmrWitnessIv := by
  unfold toHash256 merkle.CMR_WITNESS_IV Simplicity.Merkle.cmrWitnessIv; decide +kernel
theorem cmr_fail_iv_refines : toHash256 merkle.CMR_FAIL_IV = Simplicity.Merkle.cmrFailIv := by
  unfold toHash256 merkle.CMR_FAIL_IV Simplicity.Merkle.cmrFailIv; decide +kernel
theorem cmr_jet_iv_refines : toHash256 merkle.CMR_JET_IV = Simplicity.Merkle.cmrJetIv := by
  unfold toHash256 merkle.CMR_JET_IV Simplicity.Merkle.cmrJetIv; decide +kernel

-- IMR / IHR and hidden IVs (4)
theorem hidden_iv_refines : toHash256 merkle.HIDDEN_IV = Simplicity.Merkle.hiddenIv := by
  unfold toHash256 merkle.HIDDEN_IV Simplicity.Merkle.hiddenIv; decide +kernel

theorem identity_iv_refines : toHash256 merkle.IDENTITY_IV = Simplicity.Merkle.identityIv := by
  unfold toHash256 merkle.IDENTITY_IV Simplicity.Merkle.identityIv; decide +kernel
theorem imr_disconnect_iv_refines :
    toHash256 merkle.IMR_DISCONNECT_IV = Simplicity.Merkle.imrDisconnectIv := by
  unfold toHash256 merkle.IMR_DISCONNECT_IV Simplicity.Merkle.imrDisconnectIv; decide +kernel
theorem imr_witness_iv_refines :
    toHash256 merkle.IMR_WITNESS_IV = Simplicity.Merkle.imrWitnessIv := by
  unfold toHash256 merkle.IMR_WITNESS_IV Simplicity.Merkle.imrWitnessIv; decide +kernel

-- AMR (14)
theorem amr_unit_iv_refines : toHash256 merkle.AMR_UNIT_IV = Simplicity.Merkle.amrUnitIv := by
  unfold toHash256 merkle.AMR_UNIT_IV Simplicity.Merkle.amrUnitIv; decide +kernel
theorem amr_iden_iv_refines : toHash256 merkle.AMR_IDEN_IV = Simplicity.Merkle.amrIdenIv := by
  unfold toHash256 merkle.AMR_IDEN_IV Simplicity.Merkle.amrIdenIv; decide +kernel
theorem amr_injl_iv_refines : toHash256 merkle.AMR_INJL_IV = Simplicity.Merkle.amrInjlIv := by
  unfold toHash256 merkle.AMR_INJL_IV Simplicity.Merkle.amrInjlIv; decide +kernel
theorem amr_injr_iv_refines : toHash256 merkle.AMR_INJR_IV = Simplicity.Merkle.amrInjrIv := by
  unfold toHash256 merkle.AMR_INJR_IV Simplicity.Merkle.amrInjrIv; decide +kernel
theorem amr_take_iv_refines : toHash256 merkle.AMR_TAKE_IV = Simplicity.Merkle.amrTakeIv := by
  unfold toHash256 merkle.AMR_TAKE_IV Simplicity.Merkle.amrTakeIv; decide +kernel
theorem amr_drop_iv_refines : toHash256 merkle.AMR_DROP_IV = Simplicity.Merkle.amrDropIv := by
  unfold toHash256 merkle.AMR_DROP_IV Simplicity.Merkle.amrDropIv; decide +kernel
theorem amr_comp_iv_refines : toHash256 merkle.AMR_COMP_IV = Simplicity.Merkle.amrCompIv := by
  unfold toHash256 merkle.AMR_COMP_IV Simplicity.Merkle.amrCompIv; decide +kernel
theorem amr_case_iv_refines : toHash256 merkle.AMR_CASE_IV = Simplicity.Merkle.amrCaseIv := by
  unfold toHash256 merkle.AMR_CASE_IV Simplicity.Merkle.amrCaseIv; decide +kernel
theorem amr_assertl_iv_refines :
    toHash256 merkle.AMR_ASSERTL_IV = Simplicity.Merkle.amrAssertlIv := by
  unfold toHash256 merkle.AMR_ASSERTL_IV Simplicity.Merkle.amrAssertlIv; decide +kernel
theorem amr_assertr_iv_refines :
    toHash256 merkle.AMR_ASSERTR_IV = Simplicity.Merkle.amrAssertrIv := by
  unfold toHash256 merkle.AMR_ASSERTR_IV Simplicity.Merkle.amrAssertrIv; decide +kernel
theorem amr_pair_iv_refines : toHash256 merkle.AMR_PAIR_IV = Simplicity.Merkle.amrPairIv := by
  unfold toHash256 merkle.AMR_PAIR_IV Simplicity.Merkle.amrPairIv; decide +kernel
theorem amr_disconnect_iv_refines :
    toHash256 merkle.AMR_DISCONNECT_IV = Simplicity.Merkle.amrDisconnectIv := by
  unfold toHash256 merkle.AMR_DISCONNECT_IV Simplicity.Merkle.amrDisconnectIv; decide +kernel
theorem amr_witness_iv_refines :
    toHash256 merkle.AMR_WITNESS_IV = Simplicity.Merkle.amrWitnessIv := by
  unfold toHash256 merkle.AMR_WITNESS_IV Simplicity.Merkle.amrWitnessIv; decide +kernel
theorem amr_fail_iv_refines : toHash256 merkle.AMR_FAIL_IV = Simplicity.Merkle.amrFailIv := by
  unfold toHash256 merkle.AMR_FAIL_IV Simplicity.Merkle.amrFailIv; decide +kernel

/-! ### TMR constructor refinements (3) -/

theorem tmr_unit_refines :
    ∃ out, merkle.tmr_unit = ok out ∧ toBytesList out = Simplicity.Merkle.tmrUnit.toBytes :=
  chain_id tmr_unit_iv_refines

@[step] theorem tmr_unit_spec :
    merkle.tmr_unit ⦃ out => toBytesList out = Simplicity.Merkle.tmrUnit.toBytes ⦄ :=
  WP.exists_imp_spec tmr_unit_refines

theorem tmr_sum_refines (a b : Array Std.U8 32#usize) :
    ∃ out, merkle.tmr_sum a b = ok out ∧
      toBytesList out = (Simplicity.Merkle.tmrSum (bytesToHash256 a) (bytesToHash256 b)).toBytes :=
  chain_2x32 tmr_sum_iv_refines a b

@[step] theorem tmr_sum_spec (a b : Array Std.U8 32#usize) :
    merkle.tmr_sum a b ⦃ out =>
      toBytesList out = (Simplicity.Merkle.tmrSum (bytesToHash256 a) (bytesToHash256 b)).toBytes ⦄ :=
  WP.exists_imp_spec (tmr_sum_refines a b)

theorem tmr_prod_refines (a b : Array Std.U8 32#usize) :
    ∃ out, merkle.tmr_prod a b = ok out ∧
      toBytesList out = (Simplicity.Merkle.tmrProd (bytesToHash256 a) (bytesToHash256 b)).toBytes :=
  chain_2x32 tmr_prod_iv_refines a b

@[step] theorem tmr_prod_spec (a b : Array Std.U8 32#usize) :
    merkle.tmr_prod a b ⦃ out =>
      toBytesList out = (Simplicity.Merkle.tmrProd (bytesToHash256 a) (bytesToHash256 b)).toBytes ⦄ :=
  WP.exists_imp_spec (tmr_prod_refines a b)

/-! ### CMR constructor refinements (13) -/

theorem cmr_unit_refines :
    ∃ out, merkle.cmr_unit = ok out ∧ toBytesList out = Simplicity.Merkle.cmrUnit.toBytes :=
  chain_id cmr_unit_iv_refines

@[step] theorem cmr_unit_spec :
    merkle.cmr_unit ⦃ out => toBytesList out = Simplicity.Merkle.cmrUnit.toBytes ⦄ :=
  WP.exists_imp_spec cmr_unit_refines

theorem cmr_iden_refines :
    ∃ out, merkle.cmr_iden = ok out ∧ toBytesList out = Simplicity.Merkle.cmrIden.toBytes :=
  chain_id cmr_iden_iv_refines

@[step] theorem cmr_iden_spec :
    merkle.cmr_iden ⦃ out => toBytesList out = Simplicity.Merkle.cmrIden.toBytes ⦄ :=
  WP.exists_imp_spec cmr_iden_refines

theorem cmr_injl_refines (child : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_injl child = ok out ∧
      toBytesList out = (Simplicity.Merkle.cmrInjl (bytesToHash256 child)).toBytes :=
  chain_half cmr_injl_iv_refines child

@[step] theorem cmr_injl_spec (child : Array Std.U8 32#usize) :
    merkle.cmr_injl child ⦃ out =>
      toBytesList out = (Simplicity.Merkle.cmrInjl (bytesToHash256 child)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_injl_refines child)

theorem cmr_injr_refines (child : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_injr child = ok out ∧
      toBytesList out = (Simplicity.Merkle.cmrInjr (bytesToHash256 child)).toBytes :=
  chain_half cmr_injr_iv_refines child

@[step] theorem cmr_injr_spec (child : Array Std.U8 32#usize) :
    merkle.cmr_injr child ⦃ out =>
      toBytesList out = (Simplicity.Merkle.cmrInjr (bytesToHash256 child)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_injr_refines child)

theorem cmr_take_refines (child : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_take child = ok out ∧
      toBytesList out = (Simplicity.Merkle.cmrTake (bytesToHash256 child)).toBytes :=
  chain_half cmr_take_iv_refines child

@[step] theorem cmr_take_spec (child : Array Std.U8 32#usize) :
    merkle.cmr_take child ⦃ out =>
      toBytesList out = (Simplicity.Merkle.cmrTake (bytesToHash256 child)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_take_refines child)

theorem cmr_drop_refines (child : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_drop child = ok out ∧
      toBytesList out = (Simplicity.Merkle.cmrDrop (bytesToHash256 child)).toBytes :=
  chain_half cmr_drop_iv_refines child

@[step] theorem cmr_drop_spec (child : Array Std.U8 32#usize) :
    merkle.cmr_drop child ⦃ out =>
      toBytesList out = (Simplicity.Merkle.cmrDrop (bytesToHash256 child)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_drop_refines child)

theorem cmr_comp_refines (left right : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_comp left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.cmrComp (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_2x32 cmr_comp_iv_refines left right

@[step] theorem cmr_comp_spec (left right : Array Std.U8 32#usize) :
    merkle.cmr_comp left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.cmrComp (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_comp_refines left right)

theorem cmr_case_refines (left right : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_case left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.cmrCase (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_2x32 cmr_case_iv_refines left right

@[step] theorem cmr_case_spec (left right : Array Std.U8 32#usize) :
    merkle.cmr_case left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.cmrCase (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_case_refines left right)

theorem cmr_pair_refines (left right : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_pair left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.cmrPair (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_2x32 cmr_pair_iv_refines left right

@[step] theorem cmr_pair_spec (left right : Array Std.U8 32#usize) :
    merkle.cmr_pair left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.cmrPair (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_pair_refines left right)

theorem cmr_disconnect_refines (left : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_disconnect left = ok out ∧
      toBytesList out = (Simplicity.Merkle.cmrDisconnect (bytesToHash256 left)).toBytes :=
  chain_half cmr_disconnect_iv_refines left

@[step] theorem cmr_disconnect_spec (left : Array Std.U8 32#usize) :
    merkle.cmr_disconnect left ⦃ out =>
      toBytesList out = (Simplicity.Merkle.cmrDisconnect (bytesToHash256 left)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_disconnect_refines left)

theorem cmr_witness_refines :
    ∃ out, merkle.cmr_witness = ok out ∧ toBytesList out = Simplicity.Merkle.cmrWitness.toBytes :=
  chain_id cmr_witness_iv_refines

@[step] theorem cmr_witness_spec :
    merkle.cmr_witness ⦃ out => toBytesList out = Simplicity.Merkle.cmrWitness.toBytes ⦄ :=
  WP.exists_imp_spec cmr_witness_refines

theorem cmr_fail_refines (h1 h2 : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_fail h1 h2 = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.cmrFail (bytesToHash256 h1) (bytesToHash256 h2)).toBytes :=
  chain_2x32 cmr_fail_iv_refines h1 h2

@[step] theorem cmr_fail_spec (h1 h2 : Array Std.U8 32#usize) :
    merkle.cmr_fail h1 h2 ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.cmrFail (bytesToHash256 h1) (bytesToHash256 h2)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_fail_refines h1 h2)

theorem cmr_jet_refines (weight_milli : Std.U64) (ihr : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_jet weight_milli ihr = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.cmrJet weight_milli.bv (bytesToHash256 ihr)).toBytes :=
  chain_weight cmr_jet_iv_refines weight_milli ihr

@[step] theorem cmr_jet_spec (weight_milli : Std.U64) (ihr : Array Std.U8 32#usize) :
    merkle.cmr_jet weight_milli ihr ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.cmrJet weight_milli.bv (bytesToHash256 ihr)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_jet_refines weight_milli ihr)

/-! ### IMR / IHR and hidden identity refinements (4) -/

theorem imr_disconnect_refines (left right : Array Std.U8 32#usize) :
    ∃ out, merkle.imr_disconnect left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.imrDisconnect (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_2x32 imr_disconnect_iv_refines left right

@[step] theorem imr_disconnect_spec (left right : Array Std.U8 32#usize) :
    merkle.imr_disconnect left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.imrDisconnect (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (imr_disconnect_refines left right)

theorem imr_witness_refines (value_hash b : Array Std.U8 32#usize) :
    ∃ out, merkle.imr_witness value_hash b = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.imrWitness (bytesToHash256 value_hash) (bytesToHash256 b)).toBytes :=
  chain_2x32 imr_witness_iv_refines value_hash b

@[step] theorem imr_witness_spec (value_hash b : Array Std.U8 32#usize) :
    merkle.imr_witness value_hash b ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.imrWitness (bytesToHash256 value_hash) (bytesToHash256 b)).toBytes ⦄ :=
  WP.exists_imp_spec (imr_witness_refines value_hash b)

theorem hidden_identity_hash_refines (cmr : Array Std.U8 32#usize) :
    ∃ out, merkle.hidden_identity_hash cmr = ok out ∧
      toBytesList out = (Simplicity.Merkle.hiddenIdentityHash (bytesToHash256 cmr)).toBytes :=
  chain_half hidden_iv_refines cmr

@[step] theorem hidden_identity_hash_spec (cmr : Array Std.U8 32#usize) :
    merkle.hidden_identity_hash cmr ⦃ out =>
      toBytesList out = (Simplicity.Merkle.hiddenIdentityHash (bytesToHash256 cmr)).toBytes ⦄ :=
  WP.exists_imp_spec (hidden_identity_hash_refines cmr)

theorem ihr_finalize_refines (imr a b : Array Std.U8 32#usize) :
    ∃ out, merkle.ihr_finalize imr a b = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.ihrFinalize
          (bytesToHash256 imr) (bytesToHash256 a) (bytesToHash256 b)).toBytes :=
  chain_half_2x32 identity_iv_refines imr a b

@[step] theorem ihr_finalize_spec (imr a b : Array Std.U8 32#usize) :
    merkle.ihr_finalize imr a b ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.ihrFinalize
          (bytesToHash256 imr) (bytesToHash256 a) (bytesToHash256 b)).toBytes ⦄ :=
  WP.exists_imp_spec (ihr_finalize_refines imr a b)

/-! ### AMR constructor refinements (14) -/

theorem amr_iden_refines (a : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_iden a = ok out ∧
      toBytesList out = (Simplicity.Merkle.amrIden (bytesToHash256 a)).toBytes :=
  chain_half amr_iden_iv_refines a

@[step] theorem amr_iden_spec (a : Array Std.U8 32#usize) :
    merkle.amr_iden a ⦃ out =>
      toBytesList out = (Simplicity.Merkle.amrIden (bytesToHash256 a)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_iden_refines a)

theorem amr_unit_refines (a : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_unit a = ok out ∧
      toBytesList out = (Simplicity.Merkle.amrUnit (bytesToHash256 a)).toBytes :=
  chain_half amr_unit_iv_refines a

@[step] theorem amr_unit_spec (a : Array Std.U8 32#usize) :
    merkle.amr_unit a ⦃ out =>
      toBytesList out = (Simplicity.Merkle.amrUnit (bytesToHash256 a)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_unit_refines a)

theorem amr_injl_refines (a b c child : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_injl a b c child = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrInjl
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 child)).toBytes :=
  chain_2x32_2x32 amr_injl_iv_refines a b c child

@[step] theorem amr_injl_spec (a b c child : Array Std.U8 32#usize) :
    merkle.amr_injl a b c child ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrInjl
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 child)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_injl_refines a b c child)

theorem amr_injr_refines (a b c child : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_injr a b c child = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrInjr
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 child)).toBytes :=
  chain_2x32_2x32 amr_injr_iv_refines a b c child

@[step] theorem amr_injr_spec (a b c child : Array Std.U8 32#usize) :
    merkle.amr_injr a b c child ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrInjr
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 child)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_injr_refines a b c child)

theorem amr_take_refines (a b c child : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_take a b c child = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrTake
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 child)).toBytes :=
  chain_2x32_2x32 amr_take_iv_refines a b c child

@[step] theorem amr_take_spec (a b c child : Array Std.U8 32#usize) :
    merkle.amr_take a b c child ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrTake
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 child)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_take_refines a b c child)

theorem amr_drop_refines (a b c child : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_drop a b c child = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrDrop
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 child)).toBytes :=
  chain_2x32_2x32 amr_drop_iv_refines a b c child

@[step] theorem amr_drop_spec (a b c child : Array Std.U8 32#usize) :
    merkle.amr_drop a b c child ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrDrop
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 child)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_drop_refines a b c child)

theorem amr_comp_refines (a b c left right : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_comp a b c left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrComp
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_half_2x32_2x32 amr_comp_iv_refines a b c left right

@[step] theorem amr_comp_spec (a b c left right : Array Std.U8 32#usize) :
    merkle.amr_comp a b c left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrComp
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_comp_refines a b c left right)

theorem amr_case_refines (a b c d left right : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_case a b c d left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrCase
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_2x32_2x32_2x32 amr_case_iv_refines a b c d left right

@[step] theorem amr_case_spec (a b c d left right : Array Std.U8 32#usize) :
    merkle.amr_case a b c d left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrCase
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_case_refines a b c d left right)

theorem amr_assertl_refines (a b c d left right : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_assertl a b c d left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrAssertl
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_2x32_2x32_2x32 amr_assertl_iv_refines a b c d left right

@[step] theorem amr_assertl_spec (a b c d left right : Array Std.U8 32#usize) :
    merkle.amr_assertl a b c d left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrAssertl
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_assertl_refines a b c d left right)

theorem amr_assertr_refines (a b c d left right : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_assertr a b c d left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrAssertr
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_2x32_2x32_2x32 amr_assertr_iv_refines a b c d left right

@[step] theorem amr_assertr_spec (a b c d left right : Array Std.U8 32#usize) :
    merkle.amr_assertr a b c d left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrAssertr
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_assertr_refines a b c d left right)

theorem amr_pair_refines (a b c left right : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_pair a b c left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrPair
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_half_2x32_2x32 amr_pair_iv_refines a b c left right

@[step] theorem amr_pair_spec (a b c left right : Array Std.U8 32#usize) :
    merkle.amr_pair a b c left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrPair
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_pair_refines a b c left right)

theorem amr_disconnect_refines (a b c d left right : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_disconnect a b c d left right = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrDisconnect
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes :=
  chain_2x32_2x32_2x32 amr_disconnect_iv_refines a b c d left right

@[step] theorem amr_disconnect_spec (a b c d left right : Array Std.U8 32#usize) :
    merkle.amr_disconnect a b c d left right ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrDisconnect
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d)
          (bytesToHash256 left) (bytesToHash256 right)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_disconnect_refines a b c d left right)

theorem amr_witness_refines (a b value_hash : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_witness a b value_hash = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrWitness
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 value_hash)).toBytes :=
  chain_half_2x32 amr_witness_iv_refines a b value_hash

@[step] theorem amr_witness_spec (a b value_hash : Array Std.U8 32#usize) :
    merkle.amr_witness a b value_hash ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrWitness
          (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 value_hash)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_witness_refines a b value_hash)

theorem amr_fail_refines (h1 h2 : Array Std.U8 32#usize) :
    ∃ out, merkle.amr_fail h1 h2 = ok out ∧
      toBytesList out =
        (Simplicity.Merkle.amrFail (bytesToHash256 h1) (bytesToHash256 h2)).toBytes :=
  chain_2x32 amr_fail_iv_refines h1 h2

@[step] theorem amr_fail_spec (h1 h2 : Array Std.U8 32#usize) :
    merkle.amr_fail h1 h2 ⦃ out =>
      toBytesList out =
        (Simplicity.Merkle.amrFail (bytesToHash256 h1) (bytesToHash256 h2)).toBytes ⦄ :=
  WP.exists_imp_spec (amr_fail_refines h1 h2)

end SimplicityCore.Verification.Merkle
