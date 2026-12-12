import SimplicityCore.Verification.ElementsDatum

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Tx
open Simplicity (Ty ElementsJet CoreJet BitWidth Hash256 ctx8Ty)
open Simplicity.Tx Simplicity.Elements
open Simplicity.BitMachine (encode encode_length Cell)
open simplicity_core jets.elements jets.catalog.elements

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Cells} {r w : Std.U32} {env : ElementsRun}

private def tagged (present : Bool) (c : Cells) (w : Std.U32) (k : Cells → Std.U32 → Action) :
    Action := do
  if present then
    let (res,d) ← jets.write_bit c w 1#u8
    match res with
    | .Ok _ => do
      let p ← core.num.U32.wrapping_add w 1#u32
      k d p
    | .Err _ => ok (res,d)
  else jets.write_bit c w 0#u8

private theorem tagged_refines {B : Ty} (present : Bool) (x : B.Sem) (k : Cells → Std.U32 → Action)
    (hw : Fits c w (1+B.bitSize)) (hk : ∀ d p, Fits d p B.bitSize → Fills d p (k d p) x) :
    Fills c w (tagged present c w k) (ElementsJet.whenPresent present x) := by
  cases present
  · exact write_none hw
  · obtain ⟨d,p,ed,ep,hp,next⟩ := write_some x hw
    simp only [tagged,↓reduceIte,ed,uncurry,bind_tc_ok,ep]
    exact next _ (hk _ _ hp)

theorem issuance_flag (x : jets.elements.Issuance) (hw : Fits c w 2) :
    Fills c w (write_issuance 412#u32 c w x)
      (ElementsJet.whenPresent x.present (CoreJet.ofBit (issue x).reissue)) := by
  exact tagged_refines x.present (CoreJet.ofBit (issue x).reissue)
    (fun d p => jets.write_bit d p (UScalar.cast_fromBool .U8 x.reissue)) hw (fun _ _ => writeBool _)

theorem issuance_asset (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 413#u32 c w x)
      (ElementsJet.whenPresent x.present (CoreJet.ofHash256 (issue x).assetId)) := by
  exact tagged_refines x.present (CoreJet.ofHash256 (issue x).assetId)
    (fun d p => jets.tx.write_hash d p x.asset_id) hw (fun _ _ => write_hash_refines _)

theorem issuance_token (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 414#u32 c w x)
      (ElementsJet.whenPresent x.present (CoreJet.ofHash256 (issue x).tokenId)) := by
  exact tagged_refines x.present (CoreJet.ofHash256 (issue x).tokenId)
    (fun d p => jets.tx.write_hash d p x.token_id) hw (fun _ _ => write_hash_refines _)

theorem issuance_entropy (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 415#u32 c w x)
      (ElementsJet.whenPresent x.present (CoreJet.ofHash256 (issue x).entropy)) := by
  exact tagged_refines x.present (CoreJet.ofHash256 (issue x).entropy)
    (fun d p => jets.tx.write_hash d p x.entropy) hw (fun _ _ => write_hash_refines _)

theorem blinding_nonce (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 459#u32 c w x)
      (ElementsJet.whenPresent x.reissue (CoreJet.ofHash256 (issue x).nonce)) := by
  exact tagged_refines x.reissue (CoreJet.ofHash256 (issue x).nonce)
    (fun d p => jets.tx.write_hash d p x.nonce) hw (fun _ _ => write_hash_refines _)

theorem issuance_contract (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 460#u32 c w x)
      (ElementsJet.whenPresent (x.present && !x.reissue) (CoreJet.ofHash256 (issue x).field)) := by
  have present : (if x.present then ok (decide (¬ x.reissue = true)) else ok false) =
      ok (x.present && !x.reissue) := by cases x.present <;> cases x.reissue <;> rfl
  simp only [write_issuance,present]
  exact tagged_refines (x.present && !x.reissue) (CoreJet.ofHash256 (issue x).field)
    (fun d p => jets.tx.write_hash d p x.field) hw (fun _ _ => write_hash_refines _)

theorem reissuance_entropy (x : jets.elements.Issuance) (hw : Fits c w 257) :
    Fills c w (write_issuance 461#u32 c w x)
      (ElementsJet.whenPresent x.reissue (CoreJet.ofHash256 (issue x).field)) := by
  exact tagged_refines x.reissue (CoreJet.ofHash256 (issue x).field)
    (fun d p => jets.tx.write_hash d p x.field) hw (fun _ _ => write_hash_refines _)

theorem issued_asset (x : jets.elements.Issuance)
    (hv : x.asset ≠ .None) (hw : Fits c w 259) :
    Fills c w (write_issuance 462#u32 c w x)
      (ElementsJet.whenPresent x.present (amount (issue x).asset)) := by
  exact tagged_refines x.present (amount (issue x).asset)
    (fun d p => write_amount d p x.asset) hw (fun _ _ => write_amount_refines _ hv)

theorem issued_token (x : jets.elements.Issuance)
    (hv : x.token ≠ .None) (hw : Fits c w 259) :
    Fills c w (write_issuance 463#u32 c w x)
      (ElementsJet.whenPresent x.present (amount (issue x).token)) := by
  exact tagged_refines x.present (amount (issue x).token)
    (fun d p => write_amount d p x.token) hw (fun _ _ => write_amount_refines _ hv)

theorem datum_result (d : jets.catalog.Extension) (h : ElementsRunWf env)
    (x y : (Ty.word 5).Sem) (hr : Fits c r 64) (hw : Fits c w 261)
    (hin : CellsMatch c r.val (encode x ++ encode y)) :
    JetResult c w (execute 431#u32 d c r w env)
      (ElementsJet.eval (runView env) .outputNullDatum (x,y)) := by
  unfold Fits at hr
  obtain ⟨i,ei,hi⟩ := read32 (by omega) hin.append_left
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 32#u32) (by change r.val+32 ≤ _; omega)
  have tail := hin.append_right
  rw [encode_length,Ty.word_bitSize,← show p.val = r.val+2^5 from vp] at tail
  change p.val = r.val+32 at vp
  obtain ⟨j,ej,hj⟩ := read32 (r := p) (by unfold Fits; omega) tail
  have datum := indexed_datum h (UScalar.cast .Usize i) (UScalar.cast .Usize j) hw
  rw [U32.cast_Usize_val_eq,U32.cast_Usize_val_eq,
    show i.val = (CoreJet.toU32 x).toNat from congrArg BitVec.toNat hi,
    show j.val = (CoreJet.toU32 y).toNat from congrArg BitVec.toNat hj] at datum
  simp (config := { decide := true }) only [execute,ei,ep,ej,bind_tc_ok,lift]
  exact datum

theorem fee_result (d : jets.catalog.Extension) (h : ElementsRunWf env)
    (x : (Ty.word 8).Sem) (hr : Fits c r 256) (hw : Fits c w 64)
    (hin : CellsMatch c r.val (encode x)) :
    JetResult c w (execute 435#u32 d c r w env) (ElementsJet.eval (runView env) .totalFee x) := by
  obtain ⟨a,ea,ha⟩ := read_hash_refines hr hin
  obtain ⟨v,ev,hv⟩ := WP.spec_imp_exists
    (total_fee_refines _ _ a _ h.prepared.capacity h.prepared.table)
  rw [ha] at hv
  have out := write64 v hw
  rw [hv] at out
  simp (config := { decide := true }) only [execute,ea,ev,bind_tc_ok]
  exact out

theorem entropy_result (t : (Ty.word 8).Sem) (v : (Ty.word 5).Sem) (b : (Ty.word 8).Sem)
    (hr : Fits c r 544) (hw : Fits c w 256)
    (hin : CellsMatch c r.val ((encode t ++ encode v) ++ encode b)) :
    JetResult c w (writeTap c w (build_hash 416#u32 c r))
      (ElementsJet.eval (runView env) .calculateIssuanceEntropy ((t,v),b)) := by
  unfold Fits at hr
  obtain ⟨a,ea,ha⟩ := read_hash_refines (by omega) hin.append_left.append_left
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 256#u32) (by change r.val+256 ≤ _; omega)
  change p.val = r.val+256 at vp
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := p) (y := 32#u32) (by change p.val+32 ≤ _; omega)
  change q.val = p.val+32 at vq
  have mid := hin.append_left.append_right
  rw [encode_length,Ty.word_bitSize,← show p.val = r.val+2^8 from vp] at mid
  obtain ⟨n,en,hn⟩ := read32 (r := p) (by unfold Fits; omega) mid
  have tail := hin.append_right
  rw [List.length_append,encode_length,encode_length,Ty.word_bitSize,Ty.word_bitSize,
    show r.val+(2^8+2^5) = q.val by omega] at tail
  obtain ⟨u,eu,hu⟩ := read_hash_refines (r := q) (by unfold Fits; omega) tail
  obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (entropy_refines a n u)
  rw [ha,hn,hu] at hz
  simp only [writeTap,build_hash,ea,ep,en,eq,eu,ez,bind_tc_ok,ElementsJet.eval,← hz]
  exact write_hash_refines z hw

end SimplicityCore.Verification.Elements
