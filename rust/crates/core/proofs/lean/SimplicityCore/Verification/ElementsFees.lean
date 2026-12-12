/- Elements input normalization, issuance hashing, fee heap sort, and fee aggregation. -/
import SimplicityCore.Spec.Jets.ElementsTx
import SimplicityCore.Verification.JetsTx

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Tx
open Simplicity (Hash256 ctx8Init ctx8Finalize)
open Simplicity.Tx Simplicity.Elements
open simplicity_core jets.elements jets.ctx8

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

section -- ElementsInput
def confidential : jets.elements.Confidential → Simplicity.Elements.Confidential
  | .None => .absent
  | .Explicit x => .explicit (bytesToHash256 x)
  | .Blinded b x => .blinded b (bytesToHash256 x)

def value : jets.elements.Amount → Simplicity.Elements.Amount
  | .None => .absent
  | .Explicit n => .explicit n.bv
  | .Blinded b x => .blinded b (bytesToHash256 x)

def rawView (r : jets.elements.RawIssuance) : Simplicity.Elements.RawIssuance :=
  ⟨bytesToHash256 r.blinding_nonce,bytesToHash256 r.asset_entropy,value r.amount,value r.inflation_keys,
    r.amount_range_proof.val.map UScalar.bv,r.inflation_keys_range_proof.val.map UScalar.bv⟩

def issue (x : jets.elements.Issuance) : Simplicity.Elements.Issuance :=
  ⟨x.present,x.reissue,bytesToHash256 x.nonce,bytesToHash256 x.field,bytesToHash256 x.entropy,
    bytesToHash256 x.asset_id,bytesToHash256 x.token_id,value x.asset,value x.token,
    bytesToHash256 x.asset_proof,bytesToHash256 x.token_proof⟩

def input (i : ElementsInputView) : Input :=
  ⟨baseInput i.base,optHash i.pegin,confidential i.asset,value i.amount,issue i.issuance⟩

def instruction (d : jets.elements.Datum) : Simplicity.Elements.Datum :=
  ⟨d.code.bv,bytesToHash256 d.hash⟩

def output (data : Slice jets.elements.Datum) (o : ElementsOutputView) : Output :=
  ⟨confidential o.asset,value o.amount,confidential o.nonce,bytesToHash256 o.script,
   o.empty_script,o.raw_fee,bytesToHash256 o.range,bytesToHash256 o.surjection,
   if o.null_data then some (((data.val.drop o.start.val).take o.count.val).map instruction) else none⟩

def transaction (t : ElementsTxView) : Transaction :=
  ⟨header t.header,t.inputs.val.map input,t.outputs.val.map (output t.data)⟩

theorem hash_injective : Function.Injective bytesToHash256 := by
  intro a b h
  rw [bytesToHash256_eq_iff,bytesToHash256_toBytes] at h
  exact Subtype.ext (List.map_injective_iff.mpr (fun x y e =>
    UScalar.eq_of_val_eq (congrArg BitVec.toNat e)) h)

theorem hash_bytes (xs : Slice Std.U8) :
    sha256.hash_bytes xs ⦃ fun h => bytesToHash256 h = Simplicity.SHA256.hashBytes (xs.val.map UScalar.bv) ⦄ := by
  obtain ⟨h,e,v⟩ := hash_bytes_refines xs
  exact WP.exists_imp_spec ⟨h,e,bytesToHash256_of_toBytesList v⟩

theorem proof_refines (b : Bool) (xs : Slice Std.U8) :
    jets.elements.proof b xs ⦃ fun h => bytesToHash256 h = proofHash b (xs.val.map UScalar.bv) ⦄ := by
  unfold jets.elements.proof proofHash
  split
  · exact hash_bytes _
  · exact hash_bytes _

theorem normalized (a : jets.elements.Amount) :
    ∃ v, jets.elements.normalize a = ok v ∧ value v = Simplicity.Elements.normalize (value a) := by
  cases a <;> exact ⟨_,rfl,rfl⟩

theorem blind (a : jets.elements.Amount) : blinded a = ok (isBlinded (value a)) := by cases a <;> rfl

private theorem little (v : Std.U32) :
    ∃ a, core.num.U32.to_le_bytes v = ok a ∧ toBytesList a = (Hash256.wordToBytes v.bv).reverse := by
  unfold core.num.U32.to_le_bytes rust_primitives.slice.array_from_fn
  simp only [show (4#usize).val = 4 from rfl, rust_primitives.slice.array_from_fn_go,
    core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8,
    core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut,lift,bind_tc_ok]
  have cast (n : Nat) : UScalar.cast .U32 (⟨BitVec.ofNat _ n⟩ : Std.Usize) =
      (⟨BitVec.ofNat _ n⟩ : Std.U32) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]; simp only [UScalar.val,BitVec.toNat_ofNat,UScalarTy.numBits]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by rcases System.Platform.numBits_eq with h|h <;> omega))
  simp only [cast]
  refine ⟨_,by rfl,?_⟩
  rfl

private theorem compress (a b : Hash) :
    (do
      let z ← sha256.compress_2x32 sha256.IV a b
      sha256.state_to_bytes z) ⦃ fun h => bytesToHash256 h =
        Simplicity.SHA256.compress2x32 Simplicity.SHA256.iv (bytesToHash256 a) (bytesToHash256 b) ⦄ := by
  obtain ⟨s,es,hs⟩ := compress_2x32_refines sha256.IV a b _ _
    (bytesToHash256_toBytes a).symm (bytesToHash256_toBytes b).symm
  obtain ⟨z,ez,hz⟩ := state_to_bytes_refines s
  rw [es,bind_tc_ok,ez,WP.spec_ok,← iv_refines,← hs]
  exact bytesToHash256_of_toBytesList hz

theorem entropy_refines (a : Hash) (v : Std.U32) (b : Hash) :
    calculate_issuance_entropy a v b ⦃ fun h => bytesToHash256 h =
      calculateIssuanceEntropy (bytesToHash256 a) v.bv (bytesToHash256 b) ⦄ := by
  obtain ⟨l,el,hl⟩ := little v
  simp only [calculate_issuance_entropy,lift,bind_tc_ok,el,calculateIssuanceEntropy,append_bytes,← hl]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_hash h _); intro _ h1
  apply WP.spec_bind (append_array h1 _); intro _ h2
  apply WP.spec_bind (finish_refines h2); intro z hz
  apply WP.spec_bind (hash_bytes _); intro p hp
  rw [← hz,bytesToHash256_toBytes]
  change bytesToHash256 p = Simplicity.SHA256.hashBytes (toBytesList z) at hp
  rw [← hp]; exact compress p b

theorem identifier_refines (h : Hash) (k : Std.U8) :
    jets.elements.identifier h k ⦃ fun z => bytesToHash256 z =
      Simplicity.Elements.identifier (bytesToHash256 h) k.bv ⦄ := by
  let a := Array.repeat 32#usize 0#u8
  have ha : Array.update a 0#usize k = ok (a.set 0#usize k) := rfl
  rw [jets.elements.identifier,ha,bind_tc_ok]
  have e : bytesToHash256 (a.set 0#usize k) = ⟨k.bv ++ (0 : BitVec 24),0,0,0,0,0,0,0⟩ := by
    rw [bytesToHash256_eq_iff,toBytesList_set,toBytesList_repeat]
    have e : Hash256.wordToBytes (k.bv ++ (0 : BitVec 24)) = [k.bv,0,0,0] := by
      unfold Hash256.wordToBytes
      simp only [List.cons.injEq, and_true]
      repeat' constructor
      all_goals apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; grind
    rw [Hash256.toBytes,e,show (32#usize).val = 32 from rfl,show (0#usize).val = 0 from rfl]
    change k.bv :: List.replicate 31 0#8 = k.bv :: _
    congr 1
    dsimp only
    decide +kernel
  unfold Simplicity.Elements.identifier
  rw [← e]; exact compress _ _

theorem zero_hash : bytesToHash256 (Array.repeat 32#usize 0#u8) = .zero := by decide +kernel

private theorem fields_refines (b : jets.tx.BaseInputView) (p r : Bool) (f : Hash)
    (a k : jets.elements.Amount) :
    issuance_fields b p r f a k ⦃ fun (e,t,i,j) =>
      (bytesToHash256 e,value t,bytesToHash256 i,bytesToHash256 j) =
        issuanceFields (baseInput b) p r (bytesToHash256 f) (value a) (value k) ⦄ := by
  simp only [issuance_fields,issuanceFields,blind,bind_tc_ok]
  split
  · have kind : (if isBlinded (value a) then ok 2#u8 else ok 1#u8) =
        (ok (if isBlinded (value a) then 2#u8 else 1#u8) : RustM _) := by split <;> rfl
    rw [kind,bind_tc_ok]
    split
    · apply WP.spec_bind (identifier_refines _ _); intro _ h
      apply WP.spec_bind (identifier_refines _ _); intro _ h'
      simp only [WP.spec_ok,h,h']; split <;> rfl
    · obtain ⟨v,ev,hv⟩ := normalized k
      simp only [ev,bind_tc_ok]
      apply WP.spec_bind (entropy_refines _ _ _); intro _ he
      apply WP.spec_bind (identifier_refines _ _); intro _ h
      apply WP.spec_bind (identifier_refines _ _); intro _ h'
      simp only [WP.spec_ok,h,h',he,hv]; split <;> rfl
  · simp only [WP.spec_ok,zero_hash]; rfl

theorem issuance_refines (b : jets.tx.BaseInputView) (r : jets.elements.RawIssuance) :
    jets.elements.issuance b r ⦃ fun x => issue x = Simplicity.Elements.issuance (baseInput b) (rawView r) ⦄ := by
  obtain ⟨i,ei,_,hi⟩ := WP.spec_imp_exists (compare_refines r.blinding_nonce (Array.repeat 32#usize 0#u8))
  have nz : (i != 0#i8) = decide (bytesToHash256 r.blinding_nonce ≠ .zero) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,decide_eq_true_eq,Ne,← zero_hash,hash_injective.eq_iff,hi]
  have abs (a : jets.elements.Amount) : absent a = ok (isAbsent (value a)) := by cases a <;> rfl
  obtain ⟨v,ev,hv⟩ := normalized r.amount
  have neg (z : Bool) : decide (¬z = true) = !z := by cases z <;> rfl
  simp only [jets.elements.issuance,abs,ei,nz,ev,neg,bind_tc_ok,blind]
  apply WP.spec_bind (fields_refines _ _ _ _ _ _)
  rintro ⟨e,t,a,k⟩ hf
  dsimp only [uncurry] at hf ⊢
  apply WP.spec_bind (proof_refines _ _); intro _ ha
  apply WP.spec_bind (proof_refines _ _); intro _ ht
  rw [hv] at hf
  simp only [WP.spec_ok,issue,Simplicity.Elements.issuance,rawView,ha,ht,hv]
  erw [← hf]; rfl

theorem prepare_input_refines (b : jets.tx.BaseInputView) (p : jets.tx.OptHash)
    (a : jets.elements.Confidential) (v : jets.elements.Amount) (r : jets.elements.RawIssuance) :
    prepare_input b p a v r ⦃ fun i =>
      input i = prepareInput (baseInput b) (optHash p) (confidential a) (value v) (rawView r) ⦄ := by
  obtain ⟨_,ev,hv⟩ := normalized v
  rw [prepare_input,ev,bind_tc_ok]
  apply WP.spec_bind (issuance_refines b r); intro _ he
  simp only [WP.spec_ok,input,prepareInput,hv,he]
end

section -- ElementsHeap
theorem size_bound : Usize.max + 1 = 2^UScalarTy.Usize.numBits := by
  simp only [Usize.max,Usize.numBits,UScalarTy.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

theorem size64 : Usize.max < 2^64 := by
  have h := size_bound
  simp only [UScalarTy.numBits] at h
  rcases System.Platform.numBits_eq with e|e <;> rw [e] at h <;> omega

theorem size_add (i j : Std.Usize) (h : i.val+j.val ≤ Usize.max) :
    ∃ z, core.num.Usize.wrapping_add i j = ok z ∧ z.val = i.val+j.val := by
  refine ⟨⟨i.bv+j.bv⟩,rfl,?_⟩
  simp only [UScalar.val,BitVec.toNat_add,← size_bound]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

theorem size_sub (i j : Std.Usize) (h : j.val ≤ i.val) :
    ∃ z, core.num.Usize.wrapping_sub i j = ok z ∧ z.val = i.val-j.val := by
  refine ⟨⟨i.bv-j.bv⟩,rfl,?_⟩
  exact BitVec.toNat_sub_of_le h

theorem half (i : Std.Usize) :
    ∃ z, (i / 2#usize) = ok z ∧ z.val = i.val / 2 :=
  WP.spec_imp_exists (by step as ⟨z,h⟩; exact h)

theorem size_dec (i : Std.Usize) (h : 0 < i.val) :
    ∃ z, (i - 1#usize) = ok z ∧ z.val = i.val - 1 :=
  WP.spec_imp_exists (by step as ⟨z,h⟩; exact h)

abbrev Fees := Slice jets.elements.Fee

def fee (x : jets.elements.Fee) : Simplicity.Elements.Fee := (bytesToHash256 x.asset,x.amount.bv)
def key (x : Hash256) := x.toBytes.map BitVec.toNat
def keys (f : Fees) (i : Nat) := key (fee (f.val.getD i EMPTY_FEE)).1

theorem keys_at (f : Fees) {i : Nat} (h : i < f.length) :
    keys f i = key (fee f.val[i]).1 := by rw [keys,List.getD_eq_getElem _ _ h]

theorem key_inj : Function.Injective key := by
  intro a b h
  exact hash256_toBytes_injective (List.map_injective_iff.mpr (fun _ _ => BitVec.eq_of_toNat_eq) h)

private theorem lex (xs ys : Simplicity.Ctx8.Bytes) :
    lexLess xs ys = true ↔ xs.map BitVec.toNat < ys.map BitVec.toNat := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lexLess]
  | cons a xs ih =>
    cases ys with
    | nil => simp [lexLess]
    | cons b ys =>
      rw [lexLess,List.map_cons,List.map_cons,List.cons_lt_cons_iff]
      split
      · subst b; simp [ih]
      · rename_i h
        rw [decide_eq_true_eq,or_iff_left (fun ha => h (BitVec.eq_of_toNat_eq ha.1))]
        rfl

theorem key_lt (a b : Hash256) : lexLess a.toBytes b.toBytes = true ↔ key a < key b := lex _ _

theorem cmp (a b : Hash) : jets.tx.compare a b ⦃ fun z =>
    (z < 0#i8 ↔ key (bytesToHash256 a) < key (bytesToHash256 b)) ∧
    (z = 0#i8 ↔ bytesToHash256 a = bytesToHash256 b) ⦄ := by
  simp only [← key_lt,hash_injective.eq_iff]
  exact compare_refines a b

private theorem perm_set {α} (xs : List α) (i : Nat) (h : i < xs.length) (x : α) :
    (x :: xs).Perm (xs[i] :: xs.set i x) := by
  have e := List.set_eq_take_cons_drop xs[i] h
  rw [List.set_getElem_self] at e
  rw [List.set_eq_take_cons_drop x h]
  exact (List.Perm.cons x (Eq.mp (congrArg (List.Perm xs) e) (.refl xs) : xs.Perm (xs.take i ++ xs[i] :: xs.drop (i+1)))).trans
    ((List.Perm.cons x List.perm_middle).trans
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ List.perm_middle.symm)))

private theorem swap_perm {α} (xs : List α) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (hne : i ≠ j) : ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  have e := perm_set (xs.set i xs[j]) j (by simpa using hj) xs[i]
  rw [List.getElem_set,if_neg hne] at e
  exact (List.perm_cons xs[j]).mp (e.symm.trans (perm_set xs i hi xs[j]).symm)

/-- A sift may only permute the active prefix. It preserves the sorted suffix. -/
private structure Rearranges (x y : Fees) (n : Nat) : Prop where
  len : y.length = x.length
  perm : ∀ k, n ≤ k → (y.val.take k).Perm (x.val.take k)
  fixed : ∀ k, n ≤ k → keys y k = keys x k
  source : ∀ k, k < n → ∃ i < n, keys y k = keys x i

private theorem same (x : Fees) (n : Nat) : Rearranges x x n :=
  ⟨rfl,fun _ _ => .refl _,fun _ _ => rfl,fun k h => ⟨k,h,rfl⟩⟩

private theorem Rearranges.trans {x y z n} (h : Rearranges x y n) (g : Rearranges y z n) :
    Rearranges x z n := by
  refine ⟨g.len.trans h.len,fun k hk => (g.perm k hk).trans (h.perm k hk),
    fun k hk => (g.fixed k hk).trans (h.fixed k hk),?_⟩
  intro k hk
  obtain ⟨i,hi,e⟩ := g.source _ hk
  obtain ⟨j,hj,t⟩ := h.source _ hi
  exact ⟨j,hj,e.trans t⟩

private theorem swap (f : Fees) (a b : Std.Usize) {n : Nat}
    (ha : a.val < b.val) (hb : b.val < n) (hn : n ≤ f.length) :
    swap_fees f a b ⦃ fun g => Rearranges f g n ∧
      ∀ i, keys g i = if b.val = i then keys f a.val else if a.val = i then keys f b.val else keys f i ⦄ := by
  have x := ha.trans (hb.trans_le hn)
  have y := hb.trans_le hn
  simp only [swap_fees,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val,x,y,↓reduceIte,
    slice_index_usize_ok f a x,slice_index_usize_ok f b y,slice_update_ok _ _ _ x,
    slice_update_ok (f.set a f.val[b.val]) b _ (by rw [Slice.set_length]; exact y),WP.spec_ok]
  let g := (f.set a f.val[b.val]).set b f.val[a.val]
  have eq (i : Nat) : keys g i = if b.val = i then keys f a.val else
      if a.val = i then keys f b.val else keys f i := by
    simp only [keys,g,Slice.set,Slice.setAtNat,List.getD_eq_getElem?_getD,List.getElem?_set,
      List.length_set,List.getElem?_eq_getElem x,List.getElem?_eq_getElem y,x,y,↓reduceIte]
    split_ifs <;> rfl
  refine ⟨⟨by simp only [Slice.set_length],?_,?_,?_⟩,eq⟩
  · intro k hk
    change (((f.val.set a.val _).set b.val _).take k).Perm _
    have pa : a.val < (f.val.take k).length := by rw [List.length_take]; exact lt_min (by omega) x
    have pb : b.val < (f.val.take k).length := by rw [List.length_take]; exact lt_min (by omega) y
    simpa only [List.take_set,List.getElem_take] using swap_perm _ pa pb ha.ne
  · intro i hi; rw [eq,if_neg (by omega),if_neg (by omega)]
  · intro i hi; rw [eq]; split_ifs
    · exact ⟨_,ha.trans hb,rfl⟩
    · exact ⟨_,hb,rfl⟩
    · exact ⟨_,hi,rfl⟩

private def Child (p i : Nat) := 2*p+1 ≤ i ∧ i ≤ 2*p+2

private def Heap (f : Fees) (lo n : Nat) :=
  ∀ p i, lo ≤ p → Child p i → i < n → keys f i ≤ keys f p

/-- Only the current root can violate heap order. Its parent still dominates
both children, so promoting the larger one repairs the edge above it. -/
private structure Hole (f : Fees) (lo n r : Nat) : Prop where
  lower : lo ≤ r
  edges : ∀ p i, lo ≤ p → Child p i → i < n → p ≠ r → keys f i ≤ keys f p
  above : ∀ p i, lo ≤ p → Child p r → Child r i → i < n → keys f i ≤ keys f p

private theorem promote {f g : Fees} {lo n r c : Nat} (h : Hole f lo n r)
    (hc : Child r c) (lt : c < n)
    (best : ∀ i, Child r i → i < n → keys f i ≤ keys f c) (up : keys f r < keys f c)
    (eq : ∀ i, keys g i = if c = i then keys f r else if r = i then keys f c else keys f i) :
    Hole g lo n c := by
  have l := h.lower
  have rc : r < c := by unfold Child at hc; omega
  constructor
  · omega
  · intro p i lp pi hi ne
    rw [eq,eq,if_neg (Ne.symm ne)]
    by_cases pr : r = p
    · subst p; rw [if_pos rfl]
      split
      · exact up.le
      · rw [if_neg (by unfold Child at pi; omega)]
        exact best _ pi hi
    rw [if_neg pr]
    split
    · rename_i e; subst i; unfold Child at pi hc; omega
    split
    · rename_i e; subst i; exact h.above _ _ lp pi hc lt
    exact h.edges _ _ lp pi hi (Ne.symm pr)
  · intro p i lp pc ci hi
    have pr : p = r := by unfold Child at pc hc; omega
    subst p
    have ic : c < i := by unfold Child at ci; omega
    rw [eq,if_neg (by omega),if_neg (by omega),eq,if_neg (by omega),if_pos rfl]
    exact h.edges _ _ (by omega) ci hi (by omega)

private theorem larger (f : Fees) (l n : Std.Usize) {r : Nat}
    (hl : l.val = 2*r+1) (lt : l.val < n.val) (hn : n.val ≤ f.length) :
    larger_child f l n ⦃ fun c => Child r c.val ∧ c.val < n.val ∧
      ∀ i, Child r i → i < n.val → keys f i ≤ keys f c.val ⦄ := by
  have x := lt.trans_le hn
  obtain ⟨j,ej,hj⟩ := size_add l 1#usize (x.trans_le f.length_ineq)
  change j.val = l.val+1 at hj
  simp only [larger_child,ej,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val,x,↓reduceIte]
  split
  · rename_i hjn
    have y := hjn.trans_le hn
    simp only [y,↓reduceIte,slice_index_usize_ok f l x,slice_index_usize_ok f j y,bind_tc_ok]
    apply WP.spec_bind (cmp _ _); rintro z ⟨hz,_⟩
    change z < 0#i8 ↔ key (fee f.val[l.val]).1 < key (fee f.val[j.val]).1 at hz
    rw [← keys_at f x,← keys_at f y] at hz
    split <;> rename_i h <;> rw [WP.spec_ok] <;>
      refine ⟨by unfold Child; omega,by omega,fun i hi _ => ?_⟩ <;>
      have e : i = l.val ∨ i = j.val := by unfold Child at hi; omega
    · rcases e with rfl|rfl
      · exact (hz.mp h).le
      · exact le_rfl
    · rcases e with rfl|rfl
      · exact le_rfl
      · exact le_of_not_gt (mt hz.mpr h)
  · rw [WP.spec_ok]
    refine ⟨by unfold Child; omega,lt,fun i hi _ => ?_⟩
    rw [show i = l.val by unfold Child at hi; omega]

private theorem sift_ok (f : Fees) (a n : Std.Usize) (hn : n.val ≤ f.length)
    (heap : Heap f (a.val+1) n.val) :
    sift f a n ⦃ fun g => Rearranges f g n.val ∧ Heap g a.val n.val ⦄ := by
  unfold sift sift_loop
  apply loop.spec_decr_nat (measure := fun (_,_,k) => k.val)
    (inv := fun (g,r,k) => Rearranges f g n.val ∧ Hole g a.val n.val r.val ∧
      2^64 ≤ (r.val+1)*2^k.val)
  · rintro ⟨g,r,k⟩ ⟨perm,h,bound⟩
    dsimp only
    have ng := hn.trans_eq perm.len.symm
    have nm := ng.trans g.length_ineq
    have stop (le : n.val / 2 ≤ r.val) : Heap g a.val n.val := by
      intro p i l e t
      exact h.edges _ _ l e t (by unfold Child at e; omega)
    unfold sift_loop.body
    split
    case isFalse =>
      rename_i z
      have hz : k.val = 0 := Nat.eq_zero_of_not_pos z
      rw [hz,pow_zero,mul_one] at bound
      have := size64
      exact (WP.spec_ok _).mpr ⟨perm,stop (by omega)⟩
    rename_i pos
    obtain ⟨k',ek,vk⟩ := u32_sub_ok (x := k) (y := 1#u32) pos
    change k'.val = k.val - 1 at vk
    change 0 < k.val at pos
    obtain ⟨m,em,vm⟩ := half n
    rw [ek,bind_tc_ok,em,bind_tc_ok]
    split
    · rename_i le; exact (WP.spec_ok _).mpr ⟨perm,stop (vm ▸ (show m.val ≤ r.val from le))⟩
    rename_i lt
    have small : r.val < n.val / 2 := (Nat.lt_of_not_le lt).trans_eq vm
    have hr : r.val < g.length := by omega
    let dbl : Std.Usize := ⟨r.bv * (2#usize).bv⟩
    have ed : core.num.Usize.wrapping_mul r 2#usize = ok dbl := rfl
    have vd : dbl.val = 2*r.val := by
      change (r.bv * (2#usize).bv).toNat = _
      rw [BitVec.toNat_mul,UScalar.bv_toNat,UScalar.bv_toNat,← (show Usize.max + 1 = 2^System.Platform.numBits from size_bound),
        show (2#usize).val = 2 from rfl,Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨l,el,vl⟩ := size_add dbl 1#usize (by change dbl.val + 1 ≤ _; omega)
    change l.val = dbl.val+1 at vl
    simp only [slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,not_le.mpr hr,
      ↓reduceIte,ed,el]
    apply WP.spec_bind (larger g l n (r := r.val) (by omega) (by omega) ng)
    rintro c ⟨hc,cn,best⟩
    have cg := cn.trans_le ng
    have rc : r.val < c.val := by unfold Child at hc; omega
    simp only [not_le.mpr cg,↓reduceIte,slice_index_usize_ok g r hr,slice_index_usize_ok g c cg,bind_tc_ok]
    apply WP.spec_bind (cmp _ _); rintro z ⟨hz,_⟩
    change z < 0#i8 ↔ key (fee g.val[r.val]).1 < key (fee g.val[c.val]).1 at hz
    rw [← keys_at g hr,← keys_at g cg] at hz
    split
    · rename_i le
      refine (WP.spec_ok _).mpr ⟨perm,fun p i lp pi hi => ?_⟩
      by_cases eq : p = r.val
      · subst p; exact (best _ pi hi).trans (le_of_not_gt (mt hz.mpr (not_lt.mpr le)))
      exact h.edges _ _ lp pi hi eq
    rename_i lt'
    apply WP.spec_bind (swap g r c rc cn ng); rintro g' ⟨ps,eq⟩
    refine (WP.spec_ok _).mpr ⟨⟨perm.trans ps,promote h hc cn best (hz.mp (lt_of_not_ge lt')) eq,?_⟩,by change k'.val < k.val; omega⟩
    rw [show k.val = k'.val+1 by omega,pow_succ 2 k'.val,← Nat.mul_assoc,Nat.mul_right_comm] at bound
    change 2^64 ≤ (c.val+1)*2^k'.val
    exact bound.trans (Nat.mul_le_mul_right _ (by unfold Child at hc; omega))
  · refine ⟨same _ _,⟨le_rfl,fun p i hp hi lt ne => heap _ _ (by omega) hi lt,?_⟩,?_⟩
    · intro p i hp e; unfold Child at e; omega
    · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem maximum {f n} (h : Heap f 0 n) (i : Nat) (hi : i < n) :
    keys f i ≤ keys f 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i = 0
    · rw [e]
    have lt : (i-1)/2 < i := by omega
    exact (h _ _ (Nat.zero_le ((i-1)/2)) (by unfold Child; omega) hi).trans
      (ih _ lt (lt.trans hi))

private theorem heapify (f : Fees) (n p : Std.Usize) (hn : n.val ≤ f.length) (hp : p.val = n.val/2) :
    sort_fees_loop0 f n p ⦃ fun g => Rearranges f g n.val ∧ Heap g 0 n.val ⦄ := by
  unfold sort_fees_loop0
  apply loop.spec_decr_nat (measure := fun (_,i) => i.val)
    (inv := fun (g,i) => Rearranges f g n.val ∧ Heap g i.val n.val)
  · rintro ⟨g,i⟩ ⟨perm,h⟩
    simp only [sort_fees_loop0.body,gt_iff_lt,UScalar.lt_equiv,show (0#usize).val = 0 from rfl]
    split
    · rename_i pos
      obtain ⟨j,ej,hj⟩ := size_dec i pos
      rw [ej,bind_tc_ok]
      apply WP.spec_bind (sift_ok g j n (hn.trans_eq perm.len.symm) (by rw [show j.val+1=i.val by omega]; exact h))
      rintro _ ⟨ps,hh⟩
      exact (WP.spec_ok _).mpr ⟨⟨perm.trans ps,hh⟩,show j.val < i.val by omega⟩
    · rw [show i.val = 0 by omega] at h
      exact (WP.spec_ok _).mpr ⟨perm,h⟩
  · refine ⟨same _ _,fun i j hp' e hj => ?_⟩
    unfold Child at e; omega

private def Suffix (f : Fees) (n k : Nat) :=
  ∀ i j, n ≤ j → j < k → i < j → keys f i ≤ keys f j

theorem sort_fees_refines (f : Fees) (n : Std.Usize) (hn : n.val ≤ f.length) :
    sort_fees f n ⦃ fun g => g.length = f.length ∧ (g.val.take n.val).Perm (f.val.take n.val) ∧
      ∀ i j, i < j → j < n.val → keys g i ≤ keys g j ⦄ := by
  obtain ⟨p,ep,hp⟩ := half n
  rw [sort_fees,ep,bind_tc_ok]
  apply WP.spec_bind (heapify f n p hn hp); rintro h ⟨ph,hh⟩
  unfold sort_fees_loop1
  apply loop.spec_decr_nat (measure := fun (_,m) => m.val)
    (inv := fun (g,m) => g.length = f.length ∧ m.val ≤ n.val ∧
      (g.val.take n.val).Perm (f.val.take n.val) ∧ Heap g 0 m.val ∧ Suffix g m.val n.val)
  · rintro ⟨g,m⟩ ⟨len,mn,perm,heap,tail⟩
    simp only [sort_fees_loop1.body,gt_iff_lt,UScalar.lt_equiv,show (1#usize).val = 1 from rfl]
    split
    case isFalse =>
      exact (WP.spec_ok _).mpr ⟨len,perm,fun i j ij jn => tail i j (by omega) jn ij⟩
    rename_i pos
    obtain ⟨k,ek,vk⟩ := size_dec m (by omega)
    have km : k.val < m.val := by omega
    rw [ek,bind_tc_ok]
    apply WP.spec_bind (swap g 0#usize k (by change 0 < k.val; omega) km (by omega))
    rintro b ⟨pb,eq⟩
    simp only [show (0#usize).val = 0 from rfl] at eq
    have hb : Heap b 1 k.val := by
      intro i j li e jk
      have : i < j := by unfold Child at e; omega
      rw [eq,eq,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact heap i j (by omega) e (by omega)
    apply WP.spec_bind (sift_ok b 0#usize k (km.le.trans (mn.trans (hn.trans_eq (pb.len.trans len).symm))) hb)
    rintro z ⟨pz,hz⟩
    refine (WP.spec_ok _).mpr ⟨⟨pz.len.trans (pb.len.trans len),km.le.trans mn,
      (pz.perm _ (km.le.trans mn)).trans ((pb.perm _ mn).trans perm),hz,?_⟩,km⟩
    change Suffix z k.val n.val
    intro i j kj jn ij
    rw [pz.fixed _ kj]
    have step (u : Nat) (uj : u < j) : keys b u ≤ keys b j := by
      by_cases e : k.val = j
      · rw [eq j,if_pos e]
        obtain ⟨v,vm,ev⟩ := pb.source u (by omega)
        rw [ev]; exact maximum heap v vm
      have mj : m.val ≤ j := by omega
      rw [pb.fixed _ mj]
      by_cases um : u < m.val
      · obtain ⟨v,vm,ev⟩ := pb.source u um
        rw [ev]; exact tail _ _ mj jn (by omega)
      rw [pb.fixed _ (Nat.le_of_not_lt um)]
      exact tail _ _ mj jn uj
    by_cases ik : i < k.val
    · obtain ⟨v,vl,ev⟩ := pz.source _ ik
      rw [ev]; exact step _ (by omega)
    rw [pz.fixed _ (Nat.le_of_not_lt ik)]
    exact step _ ij
  · exact ⟨ph.len,le_rfl,ph.perm _ le_rfl,hh,fun _ _ h1 h2 => by omega⟩
end

section -- ElementsFees
abbrev Rows := List Simplicity.Elements.Fee
def live (f : Fees) (n : Nat) : Rows := (f.val.take n).map fee
def weight (k : Hash256) (xs : Rows) := (xs.map fun x => if x.1 = k then x.2 else 0).sum

private theorem weight_zero {k xs} (h : k ∉ xs.map Prod.fst) : weight k xs = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact if_neg (fun e => h (List.mem_map.mpr ⟨x,hx,e⟩))

private structure Compact (xs ys : Rows) : Prop where
  sorted : ys.Pairwise (fun a b => key a.1 < key b.1)
  support : ∀ k, k ∈ ys.map Prod.fst ↔ k ∈ xs.map Prod.fst
  totals : ∀ y ∈ ys, y.2 = weight y.1 xs

private theorem weight_step (k : Hash256) (xs : Rows) (x : Simplicity.Elements.Fee) :
    weight k (xs ++ [x]) = weight k xs + if x.1 = k then x.2 else 0 := by
  simp [weight]

private theorem Compact.push {xs ys} (h : Compact xs ys) (x : Simplicity.Elements.Fee)
    (lt : ∀ y ∈ ys, key y.1 < key x.1) : Compact (xs ++ [x]) (ys ++ [x]) := by
  constructor
  · simpa only [List.pairwise_append,List.pairwise_singleton,true_and,List.mem_singleton,
      forall_eq] using And.intro h.sorted lt
  · intro k; simp only [List.map_append,List.mem_append,h.support]
  · intro y hy
    rw [weight_step]
    rcases List.mem_append.mp hy with hy|hy
    · rw [if_neg (fun e => (lt y hy).ne (congrArg key e.symm)),add_zero,h.totals y hy]
    · obtain rfl := List.mem_singleton.mp hy
      have miss : y.1 ∉ xs.map Prod.fst := by
        intro m
        obtain ⟨z,hz,e⟩ := List.mem_map.mp ((h.support _).mpr m)
        exact (lt z hz).ne (congrArg key e)
      rw [weight_zero miss,if_pos rfl,zero_add]

private theorem Compact.merge {xs ys x} (h : Compact xs (ys ++ [x])) (v : BitVec 64) :
    Compact (xs ++ [(x.1,v)]) (ys ++ [(x.1,x.2+v)]) := by
  obtain ⟨hs,_,hl⟩ := List.pairwise_append.mp h.sorted
  constructor
  · refine List.pairwise_append.mpr ⟨hs,List.pairwise_singleton _ _,?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact hl a ha x (by simp)
  · intro k
    have h' := h.support k
    simp only [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at h' ⊢
    tauto
  · intro y hy
    rw [weight_step]
    rcases List.mem_append.mp hy with hy|hy
    · rw [if_neg (fun e => (hl y hy x (by simp)).ne (congrArg key e.symm)),add_zero,
        h.totals y (List.mem_append_left _ hy)]
    · obtain rfl := List.mem_singleton.mp hy
      simp only [↓reduceIte,h.totals x (by simp)]

private theorem live_next (f : Fees) {i : Nat} (h : i < f.length) :
    live f (i+1) = live f i ++ [fee f.val[i]] := by
  rw [live,live,List.take_succ_eq_append_getElem h,List.map_append,List.map_singleton]

private theorem live_set (f : Fees) (i : Std.Usize) (x : jets.elements.Fee) (h : i.val < f.length) :
    live (f.set i x) (i.val+1) = live f i.val ++ [fee x] := by
  rw [live_next _ (by rw [Slice.set_length]; exact h)]
  simp only [live,Slice.set,Slice.setAtNat,List.take_set_of_le (le_refl _),List.getElem_set,↓reduceIte]

private theorem last_index (u : Std.Usize) :
    ∃ l, core.num.Usize.wrapping_sub u 1#usize = ok l ∧
      (if u.val = 0 then l.val = Usize.max else l.val+1 = u.val) := by
  by_cases z : u.val = 0
  · have eq : u = 0#usize := UScalar.eq_of_val_eq z
    subst u
    refine ⟨⟨(0#usize).bv - (1#usize).bv⟩,rfl,?_⟩
    rw [if_pos z]
    change ((0#usize).bv - (1#usize).bv).toNat = _
    rw [BitVec.toNat_sub,UScalar.bv_toNat,UScalar.bv_toNat,show (0#usize).val = 0 from rfl,
      show (1#usize).val = 1 from rfl,← size_bound]
    exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega)
  obtain ⟨l,e,v⟩ := size_sub u 1#usize (by change 1 ≤ _; omega)
  change l.val = u.val-1 at v
  exact ⟨l,e,by rw [if_neg z]; omega⟩

private def Remains (f g : Fees) (i : Nat) :=
  ∀ j, i ≤ j → g.val[j]? = f.val[j]?

private theorem remains_set {f g i} (h : Remains f g i) (k : Std.Usize) (hk : k.val ≤ i)
    (x : jets.elements.Fee) : Remains f (g.set k x) (i+1) := by
  intro j hj
  simp only [Slice.set,Slice.setAtNat,List.getElem?_set,if_neg (show k.val ≠ j by omega)]
  exact h j (by omega)

private theorem aggregate_ok (f : Fees) (n : Std.Usize) (hn : n.val ≤ f.length)
    (sorted : ∀ i j, i < j → j < n.val → keys f i ≤ keys f j) :
    aggregate f n ⦃ fun (u,g) => u.val ≤ g.length ∧ Compact (live f n.val) (live g u.val) ⦄ := by
  unfold aggregate aggregate_loop
  apply loop.spec_decr_nat (measure := fun (_,_,i) => n.val-i.val)
    (inv := fun (g,u,i) => g.length = f.length ∧ u.val ≤ i.val ∧ i.val ≤ n.val ∧
      Remains f g i.val ∧ Compact (live f i.val) (live g u.val))
  · rintro ⟨g,u,i⟩ ⟨len,ui,ine,rem,h⟩
    simp only [aggregate_loop.body,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,
      Slice.len_val]
    split
    case isFalse =>
      rw [show n.val = i.val by omega]
      rw [WP.spec_ok]; exact ⟨by change u.val ≤ g.length; omega,h⟩
    rename_i lt
    have hi := lt.trans_le hn
    have hg := hi.trans_eq len.symm
    have hu := ui.trans_lt hg
    have eq := rem i.val le_rfl
    rw [List.getElem?_eq_getElem hg,List.getElem?_eq_getElem hi,Option.some.injEq] at eq
    obtain ⟨j,ej,vj⟩ := usize_succ_of_index g i hg
    obtain ⟨l,el,vl⟩ := last_index u
    obtain ⟨w,ew,vw⟩ := size_add u 1#usize (hu.trans_le g.length_ineq)
    change w.val = u.val+1 at vw
    let x := fee f.val[i.val]
    have push (hl : ∀ a ∈ live g u.val, key a.1 < key x.1) :
        Compact (live f j.val) (live (g.set u f.val[i.val]) w.val) := by
      rw [vj,live_next _ hi,vw,live_set _ _ _ hu]; exact h.push x hl
    simp only [not_le.mpr hg,↓reduceIte,slice_index_usize_ok g i hg,eq,el,bind_tc_ok,ej,
      hu,slice_update_ok g u _ hu,ew]
    split
    · rename_i lg
      have lu : l.val+1 = u.val := by
        split at vl
        · have : g.length ≤ Usize.max := g.length_ineq; omega
        exact vl
      have last := live_next g lg
      rw [← lu,last] at h
      simp only [slice_index_usize_ok g l lg,bind_tc_ok]
      obtain ⟨z,ez,_,ze⟩ := WP.spec_imp_exists (cmp g.val[l.val].asset f.val[i.val].asset)
      simp only [ez,bind_tc_ok]
      change z = 0#i8 ↔ (fee g.val[l.val]).1 = x.1 at ze
      split
      · rename_i e
        have same := ze.mp e
        simp only [u64_wrap_add,Slice.index_mut_usize,slice_index_usize_ok g l lg,bind_tc_ok,uncurry,WP.spec_ok]
        refine ⟨⟨by rw [Slice.set_length]; exact len,by omega,by omega,
          by rw [vj]; exact remains_set rem l (by omega) _,?_⟩,by omega⟩
        rw [vj,live_next _ hi,← lu,live_set _ _ _ lg]
        have hm := h.merge x.2
        change Compact (live f i.val ++ [(x.1,x.2)])
          (live g l.val ++ [((fee g.val[l.val]).1,(fee g.val[l.val]).2+x.2)])
        rw [← same]; exact hm
      · rename_i ne
        have le : key (fee g.val[l.val]).1 ≤ key x.1 := by
          have mem := (h.support (fee g.val[l.val]).1).mp (by simp)
          simp only [live,List.map_map] at mem
          obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
          obtain ⟨k,hk,rfl⟩ := List.mem_take_iff_getElem.mp ha
          have sk := sorted k i.val (lt_of_lt_of_le hk (min_le_left _ _)) lt
          rw [keys_at f (lt_of_lt_of_le hk (min_le_right _ _)),keys_at f hi] at sk
          rw [← e]; exact sk
        have below := lt_of_le_of_ne le (fun e => ne (ze.mpr (key_inj e)))
        simp only [bind_tc_ok,uncurry,WP.spec_ok]
        refine ⟨⟨by rw [Slice.set_length]; exact len,by omega,by omega,
          by rw [vj]; exact remains_set rem u ui _,push ?_⟩,by omega⟩
        rw [← lu,last]
        intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact ((List.pairwise_append.mp h.sorted).2.2 _ ha _ (List.mem_singleton_self _)).trans below
        · obtain rfl := List.mem_singleton.mp ha; exact below
    · have z : u.val = 0 := by split at vl <;> omega
      simp only [bind_tc_ok,uncurry,WP.spec_ok]
      refine ⟨⟨by rw [Slice.set_length]; exact len,by omega,by omega,
        by rw [vj]; exact remains_set rem u ui _,push ?_⟩,by omega⟩
      simp [live,z]
  · exact ⟨rfl,le_rfl,Nat.zero_le _,fun _ _ => rfl,⟨by simp [live],fun _ => Iff.rfl,by simp [live]⟩⟩

private theorem row_refines (ds : Slice jets.elements.Datum) (o : ElementsOutputView) :
    fee_row o ⦃ fun f => fee f = feeRow (output ds o) ⦄ := by
  rcases o with ⟨a,v,n,s,e,r,p,q,d,i,k⟩
  induction a <;> induction v <;>
    simp only [fee_row,WP.spec_ok,fee,feeRow,output,confidential,value,EMPTY_FEE,zero_hash] <;> rfl

theorem prepare_fees_refines (ds : Slice jets.elements.Datum) (os : Slice ElementsOutputView) (f : Fees) :
    prepare_fees os f ⦃ fun (r,g) => match r with
      | .Err e => e = .OutOfBounds ∧ f.length < (feeRows (os.val.map (output ds))).length
      | .Ok u => u.val ≤ g.length ∧ FeeTable (os.val.map (output ds)) (live g u.val) ⦄ := by
  unfold prepare_fees prepare_fees_loop
  apply loop.spec_decr_nat (measure := fun (_,_,i) => os.length-i.val)
    (inv := fun (g,n,i) => g.length = f.length ∧ n.val ≤ g.length ∧
      live g n.val = feeRows ((os.val.take i.val).map (output ds)))
  · rintro ⟨g,n,i⟩ ⟨len,hg,he⟩
    simp only [prepare_fees_loop.body,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,
      Slice.len_val]
    split
    · rename_i lt
      obtain ⟨j,ej,vj⟩ := usize_succ_of_index os i lt
      simp only [slice_index_usize_ok os i lt,ej,bind_tc_ok]
      have step : feeRows ((os.val.take j.val).map (output ds)) =
          live g n.val ++ (if os.val[i.val].raw_fee then [feeRow (output ds os.val[i.val])] else []) := by
        rw [he,vj,List.take_succ_eq_append_getElem lt]
        simp only [feeRows,List.map_append,List.map_singleton,List.filter_append,List.filter_cons,
          List.filter_nil,output]
        split <;> rfl
      split
      · rename_i raw
        rw [if_pos raw] at step
        split
        · rename_i full
          refine (WP.spec_ok _).mpr ⟨rfl,?_⟩
          have e := congrArg List.length step
          simp only [live,List.length_map,List.length_take,min_eq_left hg,List.length_append,
            List.length_singleton] at e
          have h := congrArg List.length (congrArg (fun xs => feeRows (xs.map (output ds)))
            (List.take_append_drop j.val os.val))
          simp only [List.map_append,feeRows,List.filter_append,List.length_append] at h
          unfold feeRows at e ⊢
          omega
        rename_i space
        have h := Nat.lt_of_not_le space
        obtain ⟨w,ew,vw⟩ := size_add n 1#usize (h.trans_le g.length_ineq)
        change w.val = n.val+1 at vw
        apply WP.spec_bind (row_refines ds _); intro x hx
        simp only [slice_update_ok _ _ _ h,ew,bind_tc_ok,WP.spec_ok,Slice.set_length,vw,vj,live_set _ _ _ h,hx]
        rw [vj] at step
        exact ⟨⟨len,h,step.symm⟩,by omega⟩
      · rename_i miss
        rw [if_neg miss,List.append_nil] at step
        exact (WP.spec_ok _).mpr ⟨⟨len,hg,step.symm⟩,by change os.length-j.val < _; omega⟩
    · rename_i done
      rw [List.take_of_length_le (Nat.le_of_not_lt done)] at he
      apply WP.spec_bind (sort_fees_refines _ _ hg); rintro z ⟨lz,p,hs⟩
      apply WP.spec_bind (aggregate_ok _ _ (hg.trans_eq lz.symm) hs)
      rintro ⟨u,b⟩ ⟨bound,h⟩
      have perm : (live z n.val).Perm (feeRows (os.val.map (output ds))) := by
        rw [← he]; exact p.map fee
      exact (WP.spec_ok _).mpr ⟨bound,h.sorted.imp (fun e => (key_lt _ _).mpr e),
        fun k => (h.support k).trans (perm.map Prod.fst).mem_iff,fun x hx =>
          (h.totals x hx).trans (perm.map (fun a : Simplicity.Elements.Fee => if a.1 = x.1 then a.2 else 0)).sum_eq⟩
  · exact ⟨rfl,Nat.zero_le _,rfl⟩

/-- The half-open search interval contains every possible matching index.
Its length stays strictly below two to the power of the remaining steps. -/
theorem total_fee_refines (f : Fees) (n : Std.Usize) (k : Hash) (os : List Output)
    (hn : n.val ≤ f.length) (tab : FeeTable os (live f n.val)) :
    total_fee f n k ⦃ fun v => v.bv = totalFee os (bytesToHash256 k) ⦄ := by
  let a := bytesToHash256 k
  have mem (i : Nat) (hi : i < n.val) : fee (f.val[i]'(hi.trans_le hn)) ∈ live f n.val :=
    List.mem_map.mpr ⟨_,List.mem_take_iff_getElem.mpr ⟨i,lt_min hi (hi.trans_le hn),rfl⟩,rfl⟩
  have mono (i j : Nat) (ij : i < j) (hj : j < n.val) : keys f i < keys f j := by
    have len : (live f n.val).length = n.val := by simp [live,min_eq_left hn]
    have h := List.pairwise_iff_getElem.mp tab.1 i j (by omega) (by omega) ij
    simp only [live,List.getElem_map,List.getElem_take,key_lt] at h
    rw [keys_at f ((ij.trans hj).trans_le hn),keys_at f (hj.trans_le hn)]; exact h
  let inRange (l r : Nat) := ∀ i, i < n.val → keys f i = key a → l ≤ i ∧ i < r
  have miss (l r : Nat) (le : r ≤ l) (h : inRange l r) : (0#u64).bv = totalFee os a := by
    symm; apply weight_zero
    intro m
    have e := (tab.2.1 a).mpr m
    simp only [live,List.map_map] at e
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp e
    obtain ⟨i,hi,rfl⟩ := List.mem_take_iff_getElem.mp hx
    obtain ⟨il,ir⟩ := h i (lt_of_lt_of_le hi (min_le_left _ _)) (by
      rw [keys_at f (lt_of_lt_of_le hi (min_le_right _ _))]; exact congrArg key eq)
    omega
  unfold total_fee total_fee_loop
  apply loop.spec_decr_nat (measure := fun (_,_,s) => s.val)
    (inv := fun (l,r,s) => r.val ≤ n.val ∧ r.val-l.val < 2^s.val ∧ inRange l.val r.val)
  · rintro ⟨l,r,s⟩ ⟨rn,sz,inv⟩
    simp only [total_fee_loop.body,gt_iff_lt,UScalar.lt_equiv,show (0#u32).val = 0 from rfl,
      ge_iff_le,UScalar.le_equiv]
    split
    case isFalse =>
      rw [show s.val = 0 by omega,pow_zero] at sz
      exact (WP.spec_ok _).mpr (miss _ _ (by omega) inv)
    rename_i pos
    split
    · rename_i le; exact (WP.spec_ok _).mpr (miss _ _ le inv)
    rename_i lt
    obtain ⟨s',es,vs⟩ := u32_sub_ok (x := s) (y := 1#u32) pos
    change s'.val = s.val-1 at vs
    rw [show s.val = s'.val+1 by omega,pow_succ] at sz
    obtain ⟨d,ed,vd⟩ := size_sub r l (by omega)
    obtain ⟨b,eb,vb⟩ := half d
    have max : f.length ≤ Usize.max := f.length_ineq
    obtain ⟨m,em,vm⟩ := size_add l b (by omega)
    have mn : m.val < n.val := by omega
    have mf := mn.trans_le hn
    simp only [es,ed,eb,em,bind_tc_ok,slice_len_ok,Slice.len_val,not_le.mpr mf,↓reduceIte,
      slice_index_usize_ok f m mf]
    apply WP.spec_bind (cmp _ _); rintro z ⟨hz,ze⟩
    change z < 0#i8 ↔ key a < key (fee f.val[m.val]).1 at hz
    rw [← keys_at _ mf] at hz
    split
    · rename_i e
      rw [WP.spec_ok,ze.mp e]
      exact tab.2.2 _ (mem _ mn)
    rename_i ne
    split
    · rename_i e
      simp only [WP.spec_ok]
      refine ⟨⟨mn.le,by omega,fun i hi eq => ⟨(inv _ hi eq).1,?_⟩⟩,by omega⟩
      have kt := hz.mp e
      rw [← eq] at kt
      exact lt_of_not_ge fun le => kt.not_ge (le.eq_or_lt.elim (by intro t; rw [t]) (fun t => (mono _ _ t hi).le))
    rename_i ge
    have gt : keys f m.val < key a := lt_of_le_of_ne (le_of_not_gt (mt hz.mpr ge)) (by
      rw [keys_at f mf]; exact fun h => ne (ze.mpr (key_inj h.symm)))
    obtain ⟨j,ej,vj⟩ := size_add m 1#usize (mf.trans_le max)
    change j.val = m.val+1 at vj
    simp only [ej,bind_tc_ok,WP.spec_ok]
    refine ⟨⟨rn,by omega,fun i hi eq => ⟨?_,(inv _ hi eq).2⟩⟩,by omega⟩
    rw [← eq] at gt
    have : m.val < i := lt_of_not_ge fun le =>
      gt.not_ge (le.eq_or_lt.elim (by intro t; rw [t]) (fun t => (mono _ _ t mn).le))
    omega
  · exact ⟨le_rfl,by simpa using (hn.trans f.length_ineq).trans_lt size64,fun _ hi _ => ⟨Nat.zero_le _,hi⟩⟩
end

end SimplicityCore.Verification.Elements
