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

/-! ### Constructor refinements -/

-- Compose the compression steps at the hash level. The final conversion
-- to bytes is common to all chains, including the empty chain.
local macro "prove_root " f:ident g:ident iv:ident : tactic =>
  `(tactic| (
    apply WP.spec_imp_exists
    unfold $f $g
    repeat' first
      | (apply WP.spec_bind (WP.exists_imp_spec
           (compress_half_refines _ _ _ (bytesToHash256_toBytes _).symm)); intro _ h)
      | (apply WP.spec_bind (WP.exists_imp_spec
           (compress_2x32_refines _ _ _ _ _ (bytesToHash256_toBytes _).symm
             (bytesToHash256_toBytes _).symm)); intro _ h)
      | (apply WP.spec_bind (WP.exists_imp_spec
           (compress_weight_then_32_refines _ _ _ _ (bytesToHash256_toBytes _).symm)); intro _ h)
    step as ⟨out, hout⟩
    simp only [*, $iv:term]))

-- Names follow the extracted snake_case and specification camelCase.
-- All 33 digest-only constructors share this uniform refinement schema;
-- `cmr_jet` takes a `Std.U64` weight argument and is proved explicitly below.
local macro "root_refinement " stem:ident pureFn:ident "(" args:ident* ")"
    alt:(ident)? : command => do
  let mk := fun (n : Lean.Ident) (suffix : String) =>
    Lean.mkIdentFrom n (n.getId.appendAfter suffix)
  let ivName := alt.getD stem
  let ivPure := alt.getD pureFn
  let iv := mk ivName "_iv_refines"
  let ref := mk stem "_refines"
  let spec := mk stem "_spec"
  let f := Lean.mkIdent (`merkle ++ stem.getId)
  let g := Lean.mkIdent (`Simplicity.Merkle ++ pureFn.getId)
  let rustIv := Lean.mkIdent (`merkle ++ Lean.Name.mkSimple (ivName.getId.toString.toUpper ++ "_IV"))
  let pureIv := Lean.mkIdent (`Simplicity.Merkle ++ ivPure.getId.appendAfter "Iv")
  let hashes ← args.mapM fun (x : Lean.Ident) => `(bytesToHash256 $x)
  `(section
    theorem $iv : toHash256 $rustIv = $pureIv := by decide +kernel
    theorem $ref $[($args : Array Std.U8 32#usize)]* :
        ∃ out, $f $args* = ok out ∧ toBytesList out = ($g $hashes*).toBytes := by
      prove_root $f $g $iv
    @[step] theorem $spec $[($args : Array Std.U8 32#usize)]* :
        $f $args* ⦃ out => toBytesList out = ($g $hashes*).toBytes ⦄ :=
      WP.exists_imp_spec ($ref $args*)
    end)

root_refinement tmr_unit tmrUnit ()
root_refinement tmr_sum tmrSum (a b)
root_refinement tmr_prod tmrProd (a b)

root_refinement cmr_unit cmrUnit ()
root_refinement cmr_iden cmrIden ()
root_refinement cmr_injl cmrInjl (child)
root_refinement cmr_injr cmrInjr (child)
root_refinement cmr_take cmrTake (child)
root_refinement cmr_drop cmrDrop (child)
root_refinement cmr_comp cmrComp (left right)
root_refinement cmr_case cmrCase (left right)
root_refinement cmr_pair cmrPair (left right)
root_refinement cmr_disconnect cmrDisconnect (left)
root_refinement cmr_witness cmrWitness ()
root_refinement cmr_fail cmrFail (h1 h2)
theorem cmr_jet_iv_refines : toHash256 merkle.CMR_JET_IV = Simplicity.Merkle.cmrJetIv := by
  decide +kernel

theorem cmr_jet_refines (weight_milli : Std.U64) (ihr : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_jet weight_milli ihr = ok out ∧
      toBytesList out = (Simplicity.Merkle.cmrJet weight_milli.bv (bytesToHash256 ihr)).toBytes := by
  prove_root merkle.cmr_jet Simplicity.Merkle.cmrJet cmr_jet_iv_refines

@[step] theorem cmr_jet_spec (weight_milli : Std.U64) (ihr : Array Std.U8 32#usize) :
    merkle.cmr_jet weight_milli ihr ⦃ out =>
      toBytesList out = (Simplicity.Merkle.cmrJet weight_milli.bv (bytesToHash256 ihr)).toBytes ⦄ :=
  WP.exists_imp_spec (cmr_jet_refines weight_milli ihr)

root_refinement imr_disconnect imrDisconnect (left right)
root_refinement imr_witness imrWitness (value_hash b)
root_refinement hidden_identity_hash hiddenIdentityHash (cmr) hidden
root_refinement ihr_finalize ihrFinalize (imr a b) identity

root_refinement amr_iden amrIden (a)
root_refinement amr_unit amrUnit (a)
root_refinement amr_injl amrInjl (a b c child)
root_refinement amr_injr amrInjr (a b c child)
root_refinement amr_take amrTake (a b c child)
root_refinement amr_drop amrDrop (a b c child)
root_refinement amr_comp amrComp (a b c left right)
root_refinement amr_case amrCase (a b c d left right)
root_refinement amr_assertl amrAssertl (a b c d left right)
root_refinement amr_assertr amrAssertr (a b c d left right)
root_refinement amr_pair amrPair (a b c left right)
root_refinement amr_disconnect amrDisconnect (a b c d left right)
root_refinement amr_witness amrWitness (a b value_hash)
root_refinement amr_fail amrFail (h1 h2)

end SimplicityCore.Verification.Merkle
