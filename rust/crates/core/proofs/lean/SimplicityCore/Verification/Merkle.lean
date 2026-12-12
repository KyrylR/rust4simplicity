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
theorem tmr_unit_iv_refines : toHash256 merkle.TMR_UNIT_IV = Simplicity.Merkle.tmrUnitIv := by decide +kernel
theorem tmr_sum_iv_refines : toHash256 merkle.TMR_SUM_IV = Simplicity.Merkle.tmrSumIv := by decide +kernel
theorem tmr_prod_iv_refines : toHash256 merkle.TMR_PROD_IV = Simplicity.Merkle.tmrProdIv := by decide +kernel

-- CMR (13)
theorem cmr_unit_iv_refines : toHash256 merkle.CMR_UNIT_IV = Simplicity.Merkle.cmrUnitIv := by decide +kernel
theorem cmr_iden_iv_refines : toHash256 merkle.CMR_IDEN_IV = Simplicity.Merkle.cmrIdenIv := by decide +kernel
theorem cmr_injl_iv_refines : toHash256 merkle.CMR_INJL_IV = Simplicity.Merkle.cmrInjlIv := by decide +kernel
theorem cmr_injr_iv_refines : toHash256 merkle.CMR_INJR_IV = Simplicity.Merkle.cmrInjrIv := by decide +kernel
theorem cmr_take_iv_refines : toHash256 merkle.CMR_TAKE_IV = Simplicity.Merkle.cmrTakeIv := by decide +kernel
theorem cmr_drop_iv_refines : toHash256 merkle.CMR_DROP_IV = Simplicity.Merkle.cmrDropIv := by decide +kernel
theorem cmr_comp_iv_refines : toHash256 merkle.CMR_COMP_IV = Simplicity.Merkle.cmrCompIv := by decide +kernel
theorem cmr_case_iv_refines : toHash256 merkle.CMR_CASE_IV = Simplicity.Merkle.cmrCaseIv := by decide +kernel
theorem cmr_pair_iv_refines : toHash256 merkle.CMR_PAIR_IV = Simplicity.Merkle.cmrPairIv := by decide +kernel
theorem cmr_disconnect_iv_refines : toHash256 merkle.CMR_DISCONNECT_IV = Simplicity.Merkle.cmrDisconnectIv := by decide +kernel
theorem cmr_witness_iv_refines : toHash256 merkle.CMR_WITNESS_IV = Simplicity.Merkle.cmrWitnessIv := by decide +kernel
theorem cmr_fail_iv_refines : toHash256 merkle.CMR_FAIL_IV = Simplicity.Merkle.cmrFailIv := by decide +kernel
theorem cmr_jet_iv_refines : toHash256 merkle.CMR_JET_IV = Simplicity.Merkle.cmrJetIv := by decide +kernel

-- IMR / IHR and hidden IVs (4)
theorem hidden_iv_refines : toHash256 merkle.HIDDEN_IV = Simplicity.Merkle.hiddenIv := by decide +kernel

theorem identity_iv_refines : toHash256 merkle.IDENTITY_IV = Simplicity.Merkle.identityIv := by decide +kernel
theorem imr_disconnect_iv_refines : toHash256 merkle.IMR_DISCONNECT_IV = Simplicity.Merkle.imrDisconnectIv := by decide +kernel
theorem imr_witness_iv_refines : toHash256 merkle.IMR_WITNESS_IV = Simplicity.Merkle.imrWitnessIv := by decide +kernel

-- AMR (14)
theorem amr_unit_iv_refines : toHash256 merkle.AMR_UNIT_IV = Simplicity.Merkle.amrUnitIv := by decide +kernel
theorem amr_iden_iv_refines : toHash256 merkle.AMR_IDEN_IV = Simplicity.Merkle.amrIdenIv := by decide +kernel
theorem amr_injl_iv_refines : toHash256 merkle.AMR_INJL_IV = Simplicity.Merkle.amrInjlIv := by decide +kernel
theorem amr_injr_iv_refines : toHash256 merkle.AMR_INJR_IV = Simplicity.Merkle.amrInjrIv := by decide +kernel
theorem amr_take_iv_refines : toHash256 merkle.AMR_TAKE_IV = Simplicity.Merkle.amrTakeIv := by decide +kernel
theorem amr_drop_iv_refines : toHash256 merkle.AMR_DROP_IV = Simplicity.Merkle.amrDropIv := by decide +kernel
theorem amr_comp_iv_refines : toHash256 merkle.AMR_COMP_IV = Simplicity.Merkle.amrCompIv := by decide +kernel
theorem amr_case_iv_refines : toHash256 merkle.AMR_CASE_IV = Simplicity.Merkle.amrCaseIv := by decide +kernel
theorem amr_assertl_iv_refines : toHash256 merkle.AMR_ASSERTL_IV = Simplicity.Merkle.amrAssertlIv := by decide +kernel
theorem amr_assertr_iv_refines : toHash256 merkle.AMR_ASSERTR_IV = Simplicity.Merkle.amrAssertrIv := by decide +kernel
theorem amr_pair_iv_refines : toHash256 merkle.AMR_PAIR_IV = Simplicity.Merkle.amrPairIv := by decide +kernel
theorem amr_disconnect_iv_refines : toHash256 merkle.AMR_DISCONNECT_IV = Simplicity.Merkle.amrDisconnectIv := by decide +kernel
theorem amr_witness_iv_refines : toHash256 merkle.AMR_WITNESS_IV = Simplicity.Merkle.amrWitnessIv := by decide +kernel
theorem amr_fail_iv_refines : toHash256 merkle.AMR_FAIL_IV = Simplicity.Merkle.amrFailIv := by decide +kernel

-- Each constructor has the same byte equality in its existential and step specifications.
-- Supply both public names, the two constructors and the matching compression chain.
local macro "root_refinement " ref:ident spec:ident f:ident g:ident
    chain:ident iv:ident "(" args:ident* ")" : command => do
  let hashes ← args.mapM fun x => `(bytesToHash256 $x)
  `(section
    theorem $ref $[($args : Array Std.U8 32#usize)]* :
        ∃ out, $f $args* = ok out ∧ toBytesList out = ($g $hashes*).toBytes :=
      $chain $iv $args*
    @[step] theorem $spec $[($args : Array Std.U8 32#usize)]* :
        $f $args* ⦃ out => toBytesList out = ($g $hashes*).toBytes ⦄ :=
      WP.exists_imp_spec ($ref $args*)
    end)

/-! ### TMR constructor refinements (3) -/

root_refinement tmr_unit_refines tmr_unit_spec merkle.tmr_unit Simplicity.Merkle.tmrUnit
  chain_id tmr_unit_iv_refines ()

root_refinement tmr_sum_refines tmr_sum_spec merkle.tmr_sum Simplicity.Merkle.tmrSum
  chain_2x32 tmr_sum_iv_refines (a b)

root_refinement tmr_prod_refines tmr_prod_spec merkle.tmr_prod Simplicity.Merkle.tmrProd
  chain_2x32 tmr_prod_iv_refines (a b)

/-! ### CMR constructor refinements (13) -/

root_refinement cmr_unit_refines cmr_unit_spec merkle.cmr_unit Simplicity.Merkle.cmrUnit
  chain_id cmr_unit_iv_refines ()

root_refinement cmr_iden_refines cmr_iden_spec merkle.cmr_iden Simplicity.Merkle.cmrIden
  chain_id cmr_iden_iv_refines ()

root_refinement cmr_injl_refines cmr_injl_spec merkle.cmr_injl Simplicity.Merkle.cmrInjl
  chain_half cmr_injl_iv_refines (child)

root_refinement cmr_injr_refines cmr_injr_spec merkle.cmr_injr Simplicity.Merkle.cmrInjr
  chain_half cmr_injr_iv_refines (child)

root_refinement cmr_take_refines cmr_take_spec merkle.cmr_take Simplicity.Merkle.cmrTake
  chain_half cmr_take_iv_refines (child)

root_refinement cmr_drop_refines cmr_drop_spec merkle.cmr_drop Simplicity.Merkle.cmrDrop
  chain_half cmr_drop_iv_refines (child)

root_refinement cmr_comp_refines cmr_comp_spec merkle.cmr_comp Simplicity.Merkle.cmrComp
  chain_2x32 cmr_comp_iv_refines (left right)

root_refinement cmr_case_refines cmr_case_spec merkle.cmr_case Simplicity.Merkle.cmrCase
  chain_2x32 cmr_case_iv_refines (left right)

root_refinement cmr_pair_refines cmr_pair_spec merkle.cmr_pair Simplicity.Merkle.cmrPair
  chain_2x32 cmr_pair_iv_refines (left right)

root_refinement cmr_disconnect_refines cmr_disconnect_spec merkle.cmr_disconnect Simplicity.Merkle.cmrDisconnect
  chain_half cmr_disconnect_iv_refines (left)

root_refinement cmr_witness_refines cmr_witness_spec merkle.cmr_witness Simplicity.Merkle.cmrWitness
  chain_id cmr_witness_iv_refines ()

root_refinement cmr_fail_refines cmr_fail_spec merkle.cmr_fail Simplicity.Merkle.cmrFail
  chain_2x32 cmr_fail_iv_refines (h1 h2)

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

root_refinement imr_disconnect_refines imr_disconnect_spec merkle.imr_disconnect Simplicity.Merkle.imrDisconnect
  chain_2x32 imr_disconnect_iv_refines (left right)

root_refinement imr_witness_refines imr_witness_spec merkle.imr_witness Simplicity.Merkle.imrWitness
  chain_2x32 imr_witness_iv_refines (value_hash b)

root_refinement hidden_identity_hash_refines hidden_identity_hash_spec merkle.hidden_identity_hash Simplicity.Merkle.hiddenIdentityHash
  chain_half hidden_iv_refines (cmr)

root_refinement ihr_finalize_refines ihr_finalize_spec merkle.ihr_finalize Simplicity.Merkle.ihrFinalize
  chain_half_2x32 identity_iv_refines (imr a b)

/-! ### AMR constructor refinements (14) -/

root_refinement amr_iden_refines amr_iden_spec merkle.amr_iden Simplicity.Merkle.amrIden
  chain_half amr_iden_iv_refines (a)

root_refinement amr_unit_refines amr_unit_spec merkle.amr_unit Simplicity.Merkle.amrUnit
  chain_half amr_unit_iv_refines (a)

root_refinement amr_injl_refines amr_injl_spec merkle.amr_injl Simplicity.Merkle.amrInjl
  chain_2x32_2x32 amr_injl_iv_refines (a b c child)

root_refinement amr_injr_refines amr_injr_spec merkle.amr_injr Simplicity.Merkle.amrInjr
  chain_2x32_2x32 amr_injr_iv_refines (a b c child)

root_refinement amr_take_refines amr_take_spec merkle.amr_take Simplicity.Merkle.amrTake
  chain_2x32_2x32 amr_take_iv_refines (a b c child)

root_refinement amr_drop_refines amr_drop_spec merkle.amr_drop Simplicity.Merkle.amrDrop
  chain_2x32_2x32 amr_drop_iv_refines (a b c child)

root_refinement amr_comp_refines amr_comp_spec merkle.amr_comp Simplicity.Merkle.amrComp
  chain_half_2x32_2x32 amr_comp_iv_refines (a b c left right)

root_refinement amr_case_refines amr_case_spec merkle.amr_case Simplicity.Merkle.amrCase
  chain_2x32_2x32_2x32 amr_case_iv_refines (a b c d left right)

root_refinement amr_assertl_refines amr_assertl_spec merkle.amr_assertl Simplicity.Merkle.amrAssertl
  chain_2x32_2x32_2x32 amr_assertl_iv_refines (a b c d left right)

root_refinement amr_assertr_refines amr_assertr_spec merkle.amr_assertr Simplicity.Merkle.amrAssertr
  chain_2x32_2x32_2x32 amr_assertr_iv_refines (a b c d left right)

root_refinement amr_pair_refines amr_pair_spec merkle.amr_pair Simplicity.Merkle.amrPair
  chain_half_2x32_2x32 amr_pair_iv_refines (a b c left right)

root_refinement amr_disconnect_refines amr_disconnect_spec merkle.amr_disconnect Simplicity.Merkle.amrDisconnect
  chain_2x32_2x32_2x32 amr_disconnect_iv_refines (a b c d left right)

root_refinement amr_witness_refines amr_witness_spec merkle.amr_witness Simplicity.Merkle.amrWitness
  chain_half_2x32 amr_witness_iv_refines (a b value_hash)

root_refinement amr_fail_refines amr_fail_spec merkle.amr_fail Simplicity.Merkle.amrFail
  chain_2x32 amr_fail_iv_refines (h1 h2)

end SimplicityCore.Verification.Merkle
