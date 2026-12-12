/- Lifting one checked node push to the entire live payload invariant. -/
import SimplicityCore.Verification.InferCanonical
import SimplicityCore.Verification.BitMachine

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Types
open SimplicityCore.Verification.Node
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.BitMachine (PayloadsWf)
open Simplicity (Ty Term CoreJet)
open Simplicity.BitMachine (encode)
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section
variable {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len used : Std.Usize}
  {τ : Fin len.val → Ty} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
  {compact program buf : Bytes} {p q : Nat} {r : codec.BitReader} {w : codec.BitWriter}
  {si ti : Fin used.val → Fin len.val} {terms : ∀ i, Term CoreJet (τ (si i)) (τ (ti i))}

/-- All witness slices end at or before the writer cursor. -/
structure Stored (buf program : Bytes) (q : Nat) (nd : node.Node)
    {A B : Ty} (t : Term CoreJet A B) : Prop where
  witness : nd.op = node.OP_WITNESS → ∀ v, t = .witness v →
    nd.right.val = B.bitSize ∧ nd.left.val + nd.right.val ≤ q ∧
    CellsMatch buf nd.left.val (encode v)
  word : nd.op = node.OP_WORD → ∀ n bits (hs : Ty.unit = A) (ht : Ty.word n = B),
    t = castTerm hs ht (.word n bits) →
    nd.left.val + 2^n ≤ 8 * program.length ∧ nd.left.val + 2^n ≤ U32.max ∧
    CellsMatch program nd.left.val (encode ((Ty.wordEquiv n).invFun bits))

theorem Stored.other {nd : node.Node} {A B : Ty} {t : Term CoreJet A B}
    (hw : nd.op ≠ node.OP_WITNESS) (hc : nd.op ≠ node.OP_WORD) :
    Stored buf program q nd t := ⟨fun h => (hw h).elim,fun h => (hc h).elim⟩

theorem Stored.constWord {nd : node.Node} {A B : Ty} {n : Nat} {bits : BitVec (2^n)}
    (hs : Ty.unit = A) (ht : Ty.word n = B)
    (hop : nd.op ≠ node.OP_WITNESS)
    (hl : nd.left.val + 2^n ≤ 8 * program.length) (hm : nd.left.val + 2^n ≤ U32.max)
    (he : CellsMatch program nd.left.val (encode ((Ty.wordEquiv n).invFun bits))) :
    Stored buf program q nd (castTerm hs ht (.word n bits)) := by
  subst A B
  refine ⟨fun h => (hop h).elim,?_⟩
  intro _ m v _ h e
  have hi := congrArg Ty.bitSize h
  rw [Ty.word_bitSize,Ty.word_bitSize] at hi
  obtain rfl : m = n := Nat.pow_right_injective (by decide : 2 ≤ 2) hi
  obtain rfl : bits = v := Term.word.inj e
  exact ⟨hl,hm,he⟩

theorem Stored.transport {nd nd' : node.Node} {A B A' B' : Ty}
    {t : Term CoreJet A B} {t' : Term CoreJet A' B'} (h : Stored buf program q nd t)
    (hn : nd' = nd) (ha : A' = A) (hb : B' = B) (he : HEq t' t) :
    Stored buf program q nd' t' := by
  subst nd' A' B'; cases he; exact h

theorem Stored.write {nd : node.Node} {A B : Ty} {t : Term CoreJet A B}
    {buf' : Bytes} {bs : List Bool} (h : Stored buf program q nd t) (hw : Writes buf q bs buf') :
    Stored buf' program (q+bs.length) nd t := by
  refine ⟨fun hop v he => ?_,h.word⟩
  obtain ⟨hl,hb,hc⟩ := h.witness hop v he
  refine ⟨hl,by omega,fun j hj b hget => ?_⟩
  rw [Simplicity.BitMachine.encode_length] at hj
  rw [hw.frame _ (.inl (by omega))]
  exact hc _ (by rw [Simplicity.BitMachine.encode_length]; exact hj) _ hget

def Ready (tys : Slice types.TyEntry) (tmrs : Slice Digest) {len : Std.Usize}
    (τ : Fin len.val → Ty) (compact program : Bytes)
    (ns : Slice node.Node) (rs : Slice node.NodeRoots) (used : Std.Usize)
    (r : codec.BitReader) (w : codec.BitWriter) (buf : Bytes) :=
  ∃ p q, r = reader p ∧ w = writer q ∧ Room compact p 0 ∧ q < 2^32 ∧ q ≤ 8 * buf.length ∧
    ∃ si ti terms, WfNodeArena CoreJet.jetRoot coreJetId tys tmrs len.val τ ns rs used.val si ti terms ∧
      ∀ i (hi : i.val < ns.length), Stored buf program q (ns.val[i.val]'hi) (terms i)

def Assembled (canonical : Prop) (tys : Slice types.TyEntry) (tmrs : Slice Digest) (len : Std.Usize)
    (ns : Slice node.Node) (rs : Slice node.NodeRoots) (used : Std.Usize) (buf program : Bytes) :=
  ∃ τ si ti terms, WfNodeArena CoreJet.jetRoot coreJetId tys tmrs len.val τ ns rs used.val si ti terms ∧
    PayloadsWf τ ns used.val si ti terms buf program ∧ (canonical → Function.Injective τ)

theorem Ready.finish {canonical : Prop} (hu : canonical → Function.Injective τ)
    (h : Ready tys tmrs τ compact program ns rs used r w buf) :
    Assembled canonical tys tmrs len ns rs used buf program := by
  obtain ⟨_,q,_,_,_,hq,hb,si,ti,terms,hwf,hs⟩ := h
  refine ⟨_,_,_,_,hwf,⟨fun i hi v hop he => ?_,fun i hi n bits ha hb hop he =>
    (hs i hi).word hop n bits ha hb he⟩,hu⟩
  obtain ⟨h1,h2,h3⟩ := (hs i hi).witness hop v he
  exact ⟨h1,h2.trans hb,h2.trans (by rw [u32_max_eq]; omega),h3⟩

theorem Ready.initial (h : WfTyArena tys tmrs len.val τ) :
    Ready tys tmrs τ compact program ns rs 0#usize (reader 0) (writer 0) buf :=
  ⟨0,0,rfl,rfl,⟨Nat.zero_le _,by decide⟩,by decide,Nat.zero_le _,_,_,_,
    WfNodeArena.empty CoreJet.jetRoot coreJetId h ns rs,fun i => Fin.elim0 i⟩

theorem Ready.push {idx ns' rs' used' nd a b term}
    (hp : Room compact p 0) (hq : q < 2^32) (hb : q ≤ 8 * buf.length)
    (hw : WfNodeArena CoreJet.jetRoot coreJetId tys tmrs len.val τ ns rs used.val si ti terms)
    (hs : ∀ i (hi : i.val < ns.length), Stored buf program q (ns.val[i.val]'hi) (terms i))
    (push : PushOk CoreJet.jetRoot coreJetId tys tmrs len.val τ ns rs used.val si ti terms
      idx ns' rs' used' nd a b term)
    (hn : Stored buf program q nd term) :
    Ready tys tmrs τ compact program ns' rs' used' (reader p) (writer q) buf := by
  obtain ⟨hl,si',ti',ts',_,⟨_,he⟩,pref,old,ha,hc,ht,wf⟩ := push
  refine ⟨p,q,rfl,rfl,hp,hq,hb,si',ti',ts',wf,fun i hi => ?_⟩
  by_cases h : i.val < used.val
  · have hn := h.trans_le hw.len_le_nodes
    obtain ⟨hs',ht',hd⟩ := old i.val h
    exact (hs ⟨_,h⟩ hn).transport
      (pref.eq_at _ h hn (h.trans_le hw.len_le_roots)).1 (congrArg τ hs') (congrArg τ ht') hd
  · obtain rfl : i = ⟨used.val,by rw [hl]; exact Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
    exact hn.transport he (congrArg τ ha) (congrArg τ hc) ht

theorem wordAt (program : Bytes) (pos n : Nat) :
    ∃ w : BitVec (2^n), CellsMatch program pos (encode ((Ty.wordEquiv n).invFun w)) := by
  refine ⟨BitVec.ofFn (fun i => bitAt program (pos + (2^n-1-i.val))),?_⟩
  rw [cellsMatch_word_iff]
  intro k hk
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_ofFn]
  simp only [show 2^n - 1 - (2^n - 1 - k) = k by omega]

end

section
/- A successful append determines a typed Core term and preserves all earlier payloads. -/
variable {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len used : Std.Usize}
  {τ : Fin len.val → Ty} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
  {compact program buf : Bytes} {p q : Nat} {r : codec.BitReader} {w : codec.BitWriter}
  {si ti : Fin used.val → Fin len.val} {terms : ∀ i, Term CoreJet (τ (si i)) (τ (ti i))}

private theorem cast_pos (n : Nat) (h : n < 2^32) :
    (UScalar.cast .U32 (writer n).pos).val = n := by
  rw [writer,UScalar.cast_val_eq]
  change (u64 n).val % 2^32 = n
  rw [val64 (by omega),Nat.mod_eq_of_lt h]

local macro "use_push " spec:term " at " run:ident " as " pat:rcasesPat : tactic =>
  `(tactic| (
    obtain ⟨res,_,_,_,he,hpost⟩ := $spec
    rw [he,bind_tc_ok] at $run:ident
    cases res <;> cases $run:ident
    obtain $pat := hpost))

local macro "plain_push " push:ident " using " spec:term " at " run:ident " as " pat:rcasesPat : tactic =>
  `(tactic| (
    use_push $spec at $run:ident as $pat
    refine Ready.push ?_ ?_ ?_ ?_ ?_ $push:ident (.other ?_ ?_)
    all_goals first | assumption | (simp only [global_simps]; decide)))

theorem append_preserves {n : codec.WireNode} {s t : Std.U32} {wire hidden network map work}
    {idx : Std.U32} {ns' rs' used' r' w' buf' work'}
    (hn : WordSpan program n)
    (hcore : core.slice.Slice.is_empty network = ok true)
    (h : Ready tys tmrs τ compact program ns rs used r w buf)
    (run : infer.append n s t wire hidden network map program compact r w buf work tys tmrs len
      ns rs used = ok (.Ok idx,r',w',buf',work',ns',rs',used')) :
    Ready tys tmrs τ compact program ns' rs' used' r' w' buf' := by
  obtain ⟨p,q,rfl,rfl,hp,hq,hb,si,ti,terms,wf,hs⟩ := h
  obtain ⟨l,hl,_⟩ := WP.spec_imp_exists (live_total map n.left)
  obtain ⟨j,hj,_⟩ := WP.spec_imp_exists (live_total map n.right)
  simp only [infer.append,hl,hj,bind_tc_ok] at run
  split at run
  · plain_push h using node_push_iden_refines len used wf s at run as ⟨_,h⟩
  · plain_push h using node_push_unit_refines len used wf s t at run as ⟨_,_,_,h⟩
  · plain_push h using node_push_injl_refines len used wf l t at run as ⟨_,_,_,_,h⟩
  · plain_push h using node_push_injr_refines len used wf l t at run as ⟨_,_,_,_,h⟩
  · plain_push h using node_push_take_refines len used wf l s at run as ⟨_,_,_,_,h⟩
  · plain_push h using node_push_drop_refines len used wf l s at run as ⟨_,_,_,_,h⟩
  · plain_push h using node_push_pair_refines len used wf l j t at run as ⟨_,_,_,_,_,h⟩
  · plain_push h using node_push_comp_refines len used wf l j at run as ⟨_,_,_,h⟩
  · plain_push h using node_push_disconnect_refines len used wf l j t at run as
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩
  · simp only [lift,slice_len_ok,bind_tc_ok] at run
    split at run
    · cases run
    split at run
    · cases run
    obtain ⟨a,_,run⟩ := bind_success run
    obtain ⟨b,_,run⟩ := bind_success run
    split at run
    · split at run
      · cases run
      obtain ⟨x,_,run⟩ := bind_success run
      plain_push h using node_push_assertr_refines len used wf x j s at run as ⟨_,_,_,_,_,_,_,h⟩
    split at run
    · split at run
      · cases run
      obtain ⟨x,_,run⟩ := bind_success run
      plain_push h using node_push_assertl_refines len used wf l x s at run as ⟨_,_,_,_,_,_,_,h⟩
    plain_push h using node_push_case_refines len used wf l j s at run as ⟨_,_,_,_,_,_,_,_,_,_,h⟩
  · simp only [hcore,bind_tc_ok,↓reduceIte] at run
    plain_push h using node_push_core_jet_refines len used wf s t n.left at run as ⟨_,_,_,_,_,h⟩
  · rename_i tag
    obtain ⟨hwidth,hfit,hoff⟩ := hn (by unfold codec.WORD; exact tag)
    obtain ⟨bits,he⟩ := wordAt program n.left.val n.right.val
    obtain ⟨digest,hd,hh⟩ := word_cmr_refines _ _ bits hwidth hfit he
    simp only [hd,bind_tc_ok] at run
    use_push node_push_word_refines len used wf s t n.right n.left digest bits hh at run as
      ⟨_,_,_,ha,ht,push⟩
    exact Ready.push hp hq hb wf hs push
      (.constWord ha ht (by simp only [global_simps]; decide) hfit hoff he)
  · simp only [lift,bind_tc_ok] at run
    obtain ⟨⟨res,r1,ws,w1,out⟩,hw,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok digest =>
      dsimp only [Std.uncurry] at run
      let off := UScalar.cast .U32 (writer q).pos
      obtain ⟨width,hd,run⟩ := bind_success run
      by_cases ht : t.val < len.val
      · obtain ⟨v,hread,rfl,hw',hc,rfl,hend,hh⟩ :=
          hash_compact_value_and_materialize_refines wf.wf_ty ht hp hq hw
        have hv : width.val = (τ ⟨t.val,ht⟩).bitSize := by
          rw [sub32 (by rw [cast_pos _ hq,cast_pos _ hend]; omega),
            cast_pos _ hq,cast_pos _ hend,Nat.add_sub_cancel_left,ok.injEq] at hd
          rw [← hd,val32 (by omega)]
        use_push node_push_witness_refines len used wf s t off width digest (fun _ => v)
          (fun _ => hh) at run as ⟨_,_,push⟩
        have hh' := hw'.reads.room.1
        rw [padded_length] at hh'
        refine Ready.push hread.room hend hh' wf (fun i hi => ?_) push ?_
        · simpa only [padded_length] using (hs i hi).write hw'
        · refine ⟨fun _ b he => ?_,fun hop => ?_⟩
          obtain rfl : v = b := Term.witness.inj he
          have ho : off.val = q := cast_pos _ hq
          exact ⟨hv,by dsimp only; rw [ho,hv],by dsimp only; rw [ho]; exact hc⟩
          exact absurd hop (by simp only [global_simps]; decide)
      · use_push node_push_witness_refines len used wf s t off width digest
          (fun ht' => (ht ht').elim) (fun ht' => (ht ht').elim) at run as ⟨_,ht',_⟩
        exact (ht ht').elim
  · obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨⟨res,entropy⟩,_,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok a =>
      obtain ⟨⟨res,_⟩,_,run⟩ := bind_success run
      cases res with
      | Err _ => cases run
      | Ok b =>
        dsimp only [Std.uncurry] at run
        plain_push h using node_push_fail_refines len used wf s t a b at run as ⟨_,_,h⟩
  · cases run

end

end SimplicityCore.Verification.Infer
