import SimplicityCore.Verification.BitMachineState
import SimplicityCore.Verification.InferCatalog

/-! Lifting one checked node push to the entire live payload invariant. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Jets SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Types SimplicityCore.Verification.Node SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.BitMachine (PayloadsWf)
open Simplicity (Ty Term)
open Simplicity.BitMachine (encode)
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-! ### Payload storage and arena invariants -/

section
variable {cat : Catalog} {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len used : Std.Usize}
  {τ : Fin len.val → Ty} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
  {compact program buf : Bytes} {p q : Nat} {r : codec.BitReader} {w : codec.BitWriter}
  {si ti : Fin used.val → Fin len.val} {terms : ∀ i, Term cat.J (τ (si i)) (τ (ti i))} {J : Ty → Ty → Type}

structure Stored (buf program : Bytes) (q : Nat) (nd : node.Node) {A B : Ty} (t : Term J A B) : Prop where
  witness : nd.op = node.OP_WITNESS → ∀ v, t = .witness v →
    nd.right.val = B.bitSize ∧ nd.left.val + nd.right.val ≤ q ∧ CellsMatch buf nd.left.val (encode v)
  word : nd.op = node.OP_WORD → ∀ n bits (hs : Ty.unit = A) (ht : Ty.word n = B),
    t = castTerm hs ht (.word n bits) →
    nd.left.val + 2^n ≤ 8 * program.length ∧ nd.left.val + 2^n ≤ U32.max ∧
      CellsMatch program nd.left.val (encode ((Ty.wordEquiv n).invFun bits))

theorem Stored.other {nd : node.Node} {A B : Ty} {t : Term J A B} (hw : nd.op ≠ node.OP_WITNESS) (hc : nd.op ≠ node.OP_WORD) :
    Stored buf program q nd t := ⟨fun h => (hw h).elim, fun h => (hc h).elim⟩

theorem Stored.constWord {nd : node.Node} {A B : Ty} {n : Nat} {bits : BitVec (2^n)} (hs : Ty.unit = A) (ht : Ty.word n = B)
    (hop : nd.op ≠ node.OP_WITNESS) (hl : nd.left.val + 2^n ≤ 8 * program.length) (hm : nd.left.val + 2^n ≤ U32.max)
    (he : CellsMatch program nd.left.val (encode ((Ty.wordEquiv n).invFun bits))) :
    Stored (J := J) buf program q nd (castTerm hs ht (.word n bits)) := by
  subst A B
  refine ⟨fun h => (hop h).elim, fun _ m v _ h e => ?_⟩

  have hi := congrArg Ty.bitSize h
  rw [Ty.word_bitSize, Ty.word_bitSize] at hi
  obtain rfl : m = n := Nat.pow_right_injective (by decide : 2 ≤ 2) hi
  obtain rfl : bits = v := Term.word.inj e
  exact ⟨hl, hm, he⟩

theorem Stored.transport {nd nd' : node.Node} {A B A' B' : Ty} {t : Term J A B} {t' : Term J A' B'}
    (h : Stored buf program q nd t) (hn : nd' = nd) (ha : A' = A) (hb : B' = B) (he : HEq t' t) :
    Stored buf program q nd' t' := by
  subst nd' A' B'
  cases he
  exact h

theorem Stored.write {nd : node.Node} {A B : Ty} {t : Term J A B} {buf' : Bytes} {bs : List Bool}
    (h : Stored buf program q nd t) (hw : Writes buf q bs buf') : Stored buf' program (q+bs.length) nd t := by
  refine ⟨fun hop v he => ?_, h.word⟩
  obtain ⟨hl, hb, hc⟩ := h.witness hop v he
  refine ⟨hl, by omega, fun j hj b hget => ?_⟩
  rw [Simplicity.BitMachine.encode_length] at hj
  rw [hw.frame _ (.inl (by omega))]
  exact hc _ ((Simplicity.BitMachine.encode_length _).symm ▸ hj) _ hget

def segment : {A B : Ty} → Term J A B → List Bool
  | _, _, .witness v => Simplicity.Codec.compactEncode v
  | _, _, _ => []

private theorem segment_cast {A A' B B'} (ha : A = A') (hb : B = B') (t : Term J A B) : segment (castTerm ha hb t) = segment t := by
  subst ha hb
  rfl

private theorem segment_eq {A A' B B'} {t : Term J A B} {u : Term J A' B'} (ha : A = A') (hb : B = B') (he : HEq t u) :
    segment t = segment u := by
  subst ha hb
  cases he
  rfl

def Assignment {n : Nat} (d : Bytes) (p : Nat) (f : Fin n → List Bool) :=
  Reads d 0 (List.ofFn f).flatten ∧ (List.ofFn f).flatten.length = p

private theorem Assignment.push {m n : Nat} {d : Bytes} {f : Fin m → List Bool} {g : Fin n → List Bool} {xs : List Bool}
    (h : Assignment d p f) (step : Reads d p xs) (size : n = m+1) (old : ∀ i (hi : i < m), g ⟨i, by omega⟩ = f ⟨i, hi⟩)
    (last : g ⟨m, by omega⟩ = xs) : Assignment d (p + xs.length) g := by
  subst n
  have eq : (fun i : Fin m => g i.castSucc) = f := funext fun i => old _ i.isLt

  unfold Assignment
  rw [List.ofFn_succ', eq, List.concat_eq_append, List.flatten_append]
  have e : g (Fin.last m) = xs := last
  simp only [e, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, h.2]
  exact ⟨h.1.append (by rwa [Nat.zero_add, h.2]), trivial⟩

def wireTag (op : Std.U32) : Std.U32 :=
  [8#u32, 9#u32, 4#u32, 5#u32, 6#u32, 7#u32, 0#u32, 1#u32, 1#u32, 1#u32, 2#u32, 3#u32, 14#u32, 10#u32, 16#u32, 24#u32][op.val]?.getD core.num.U32.MAX

structure Added (n : codec.WireNode) (idx : Std.U32) (used used' : Std.Usize) (ns ns' : Slice node.Node) : Prop where
  index : idx.val = used.val
  size : used'.val = used.val + 1
  last : ∃ nd, ns'.val[used.val]? = some nd ∧ n.tag = wireTag nd.op
  old : ∀ i, i < used.val → ns'.val[i]? = ns.val[i]?

def Ready (cat : Catalog) (tys : Slice types.TyEntry) (tmrs : Slice Digest) {len : Std.Usize} (τ : Fin len.val → Ty)
    (compact program : Bytes) (ns : Slice node.Node) (rs : Slice node.NodeRoots) (used : Std.Usize)
    (r : codec.BitReader) (w : codec.BitWriter) (buf : Bytes) :=
  ∃ p q, r = reader p ∧ w = writer q ∧ Room compact p 0 ∧ q < 2^32 ∧ q ≤ 8 * buf.length ∧
    ∃ si ti terms, WfNodeArena cat.root cat.id tys tmrs len.val τ ns rs used.val si ti terms ∧
      Assignment compact p (fun i => segment (terms i)) ∧
      ∀ i (hi : i.val < ns.length), Stored buf program q (ns.val[i.val]'hi) (terms i)

def AssembledFor (cat : Catalog) (canonical : Prop) (tys : Slice types.TyEntry) (tmrs : Slice Digest) (len : Std.Usize)
    (ns : Slice node.Node) (rs : Slice node.NodeRoots) (used : Std.Usize) (buf program compact : Bytes) :=
  ∃ τ si ti terms, WfNodeArena cat.root cat.id tys tmrs len.val τ ns rs used.val si ti terms ∧
    PayloadsWf τ ns used.val si ti terms buf program ∧ (canonical → Function.Injective τ) ∧
    ∃ p, Assignment compact p (fun i => segment (terms i))

abbrev Assembled := AssembledFor .core

theorem Ready.finish {canonical : Prop} (hu : canonical → Function.Injective τ)
    (h : Ready cat tys tmrs τ compact program ns rs used r w buf) :
    AssembledFor cat canonical tys tmrs len ns rs used buf program compact := by
  obtain ⟨_, q, _, _, _, hq, hb, si, ti, terms, hwf, asgn, hs⟩ := h
  refine ⟨_, _, _, _, hwf, ⟨fun i hi v hop he => ?_, fun i hi n bits ha hb hop he => (hs i hi).word hop n bits ha hb he⟩, hu, _, asgn⟩

  obtain ⟨h1, h2, h3⟩ := (hs i hi).witness hop v he
  exact ⟨h1, h2.trans hb, h2.trans (by
    rw [u32_max_eq]
    omega), h3⟩

theorem Ready.initial (h : WfTyArena tys tmrs len.val τ) :
    Ready cat tys tmrs τ compact program ns rs 0#usize (reader 0) (writer 0) buf :=
  ⟨0, 0, rfl, rfl, ⟨Nat.zero_le _, by decide⟩, by decide, Nat.zero_le _, _, _, _,
    WfNodeArena.empty cat.root cat.id h ns rs, by
      simp [Assignment]
      exact ⟨⟨Nat.zero_le _, by decide⟩, fun _ h => by cases h⟩, fun i => Fin.elim0 i⟩

theorem Ready.push {n : codec.WireNode} {p₀ : Nat} {idx ns' rs' used' nd a b term}
    (hp : Room compact p 0) (hq : q < 2^32) (hb : q ≤ 8 * buf.length)
    (hw : WfNodeArena cat.root cat.id tys tmrs len.val τ ns rs used.val si ti terms)
    (hs : ∀ i (hi : i.val < ns.length), Stored buf program q (ns.val[i.val]'hi) (terms i))
    (push : PushOk cat.root cat.id tys tmrs len.val τ ns rs used.val si ti terms idx ns' rs' used' nd a b term)
    (hn : Stored buf program q nd term) (asgn : Assignment compact p₀ (fun i => segment (terms i)))
    (hread : Reads compact p₀ (segment term)) (hp' : p₀ + (segment term).length = p) (tag : n.tag = wireTag nd.op) :
    Ready cat tys tmrs τ compact program ns' rs' used' (reader p) (writer q) buf ∧ Added n idx used used' ns ns' := by
  obtain ⟨hl, si', ti', ts', hid, ⟨hlast, he⟩, pref, old, ha, hc, ht, wf⟩ := push
  refine ⟨⟨p, q, rfl, rfl, hp, hq, hb, si', ti', ts', wf, ?_, fun i hi => ?_⟩,
    hid, hl, ⟨nd, by rw [List.getElem?_eq_getElem hlast, he], tag⟩, fun i hi => ?_⟩

  · rw [← hp']
    refine asgn.push hread hl (fun i hi =>
      let ⟨x, y, z⟩ := old i hi
      segment_eq (congrArg τ x) (congrArg τ y) z) (segment_eq (congrArg τ ha) (congrArg τ hc) ht)

  · by_cases h : i.val < used.val
    · have hn := h.trans_le hw.len_le_nodes
      obtain ⟨hs', ht', hd⟩ := old i.val h
      exact (hs ⟨_, h⟩ hn).transport (pref.eq_at _ h hn (h.trans_le hw.len_le_roots)).1 (congrArg τ hs') (congrArg τ ht') hd

    · obtain rfl : i = ⟨used.val, hl.symm ▸ Nat.lt_succ_self _⟩ := Fin.ext (by
        simp
        omega)
      exact hn.transport he (congrArg τ ha) (congrArg τ hc) ht

  · have h := hi.trans_le hw.len_le_nodes
    have h' : i < ns'.length := pref.nodes_len.symm ▸ h
    rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h', (pref.eq_at _ hi h (hi.trans_le hw.len_le_roots)).1]

theorem wordAt (program : Bytes) (pos n : Nat) : ∃ w : BitVec (2^n), CellsMatch program pos (encode ((Ty.wordEquiv n).invFun w)) := by
  refine ⟨BitVec.ofFn (fun i => bitAt program (pos + (2^n-1-i.val))), ?_⟩
  rw [cellsMatch_word_iff]
  intro k hk
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_ofFn]
  simp only [show 2^n - 1 - (2^n - 1 - k) = k by omega]
end

/-! ### Node append preservation -/

section
variable {cat : Catalog} {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len used : Std.Usize}
  {τ : Fin len.val → Ty} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
  {compact program buf : Bytes} {p q : Nat} {r : codec.BitReader} {w : codec.BitWriter}
  {si ti : Fin used.val → Fin len.val} {terms : ∀ i, Term cat.J (τ (si i)) (τ (ti i))}

private theorem cast_pos (n : Nat) (h : n < 2^32) : (UScalar.cast .U32 (writer n).pos).val = n := by
  rw [writer, UScalar.cast_val_eq]
  change (u64 n).val % 2^32 = n
  rw [val64 (by omega), Nat.mod_eq_of_lt h]

local macro "use_push " spec:term " at " run:ident " as " pat:rcasesPat : tactic =>
  `(tactic|
    (obtain ⟨res, _, _, _, he, hpost⟩ := $spec
     rw [he, bind_tc_ok] at $run:ident
     cases res <;> cases $run:ident
     obtain $pat := hpost))

local macro "plain_push " push:ident " using " spec:term " at " run:ident " as " pat:rcasesPat : tactic =>
  `(tactic|
    (use_push $spec at $run:ident as $pat
     refine Ready.push ?_ ?_ ?_ ?_ ?_ $push:ident (.other ?_ ?_) (by assumption) ?_ ?_ ?_
     all_goals
       first
         | assumption
         | simp only [global_simps]
           decide
         | try rw [segment_cast]
           exact ⟨by assumption, fun _ h => by cases h⟩
         | try rw [segment_cast]
           rfl
         | simp only [global_simps, wireTag]
           assumption))

theorem append_preserves {n : codec.WireNode} {s t : Std.U32} {wire hidden network map work}
    {idx : Std.U32} {ns' rs' used' r' w' buf' work'} (hn : WordSpan program n) (table : cat.table network)
    (h : Ready cat tys tmrs τ compact program ns rs used r w buf)
    (run : infer.append n s t wire hidden network map program compact r w buf work tys tmrs len ns rs used =
      ok (.Ok idx, r', w', buf', work', ns', rs', used')) :
    Ready cat tys tmrs τ compact program ns' rs' used' r' w' buf' ∧ Added n idx used used' ns ns' := by
  obtain ⟨p, q, rfl, rfl, hp, hq, hb, si, ti, terms, wf, asgn, hs⟩ := h
  obtain ⟨l, hl, _⟩ := WP.spec_imp_exists (live_total map n.left)
  obtain ⟨j, hj, _⟩ := WP.spec_imp_exists (live_total map n.right)
  simp only [infer.append, hl, hj, bind_tc_ok] at run

  split at run
  · plain_push h using node_push_iden_refines len used wf s at run as ⟨_, h⟩
  · plain_push h using node_push_unit_refines len used wf s t at run as ⟨_, _, _, h⟩
  · plain_push h using node_push_injl_refines len used wf l t at run as ⟨_, _, _, _, h⟩
  · plain_push h using node_push_injr_refines len used wf l t at run as ⟨_, _, _, _, h⟩
  · plain_push h using node_push_take_refines len used wf l s at run as ⟨_, _, _, _, h⟩
  · plain_push h using node_push_drop_refines len used wf l s at run as ⟨_, _, _, _, h⟩
  · plain_push h using node_push_pair_refines len used wf l j t at run as ⟨_, _, _, _, _, h⟩
  · plain_push h using node_push_comp_refines len used wf l j at run as ⟨_, _, _, h⟩
  · plain_push h using node_push_disconnect_refines len used wf l j t at run as ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩

  · simp only [lift, slice_len_ok, bind_tc_ok] at run
    split at run
    · cases run
    split at run
    · cases run
    obtain ⟨a, _, run⟩ := bind_success run
    obtain ⟨b, _, run⟩ := bind_success run

    split at run
    · split at run
      · cases run
      obtain ⟨x, _, run⟩ := bind_success run
      plain_push h using node_push_assertr_refines len used wf x j s at run as ⟨_, _, _, _, _, _, _, h⟩

    split at run
    · split at run
      · cases run
      obtain ⟨x, _, run⟩ := bind_success run
      plain_push h using node_push_assertl_refines len used wf l x s at run as ⟨_, _, _, _, _, _, _, h⟩

    plain_push h using node_push_case_refines len used wf l j s at run as ⟨_, _, _, _, _, _, _, _, _, _, h⟩

  · cases cat with
    | core =>
      change core.slice.Slice.is_empty network = ok true at table
      simp only [core.slice.Slice.is_empty, slice_len_ok, bind_tc_ok, UScalar.eq_equiv, Slice.len_val,
        ok.injEq, decide_eq_true_eq] at table
      simp only [slice_len_ok, bind_tc_ok, UScalar.eq_equiv, Slice.len_val, table, jets.elements.ELEMENTS_JET_COUNT,
          jets.bitcoin.BITCOIN_JET_COUNT] at run
      plain_push h using node_push_core_jet_refines len used wf s t n.left at run as ⟨_, _, _, _, _, h⟩

    | bitcoin =>
      change network = bitcoinTable at table
      subst network
      simp only [slice_len_ok, bind_tc_ok, UScalar.eq_equiv, Slice.len_val, bitcoinTable_size, jets.elements.ELEMENTS_JET_COUNT,
          jets.bitcoin.BITCOIN_JET_COUNT] at run
      plain_push h using node_push_bitcoin_jet_refines len used wf s t n.left at run as ⟨_, _, _, _, h⟩

    | elements =>
      change network = elementsTable at table
      subst network
      simp only [slice_len_ok, bind_tc_ok, UScalar.eq_equiv, Slice.len_val, elementsTable_size,
        jets.elements.ELEMENTS_JET_COUNT] at run
      plain_push h using node_push_elements_jet_refines len used wf s t n.left at run as ⟨_, _, _, _, h⟩

  · rename_i tag
    obtain ⟨hwidth, hfit, hoff⟩ := hn (by
      unfold codec.WORD
      exact tag)
    obtain ⟨bits, he⟩ := wordAt program n.left.val n.right.val
    obtain ⟨digest, hd, hh⟩ := word_cmr_refines _ _ bits hwidth hfit he
    simp only [hd, bind_tc_ok] at run

    use_push node_push_word_refines len used wf s t n.right n.left digest bits hh at run as ⟨_, _, _, ha, ht, push⟩
    exact Ready.push hp hq hb wf hs push (.constWord ha ht (by
      simp only [global_simps]
      decide) hfit hoff he) asgn
      (by
        rw [segment_cast]
        exact ⟨hp, fun _ h => by cases h⟩)
      (by
        rw [segment_cast]
        rfl)
      (by
        simp only [global_simps, wireTag]
        exact tag)

  · simp only [lift, bind_tc_ok] at run
    obtain ⟨⟨res, r1, ws, w1, out⟩, hw, run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok digest =>
      dsimp only [Std.uncurry] at run
      let off := UScalar.cast .U32 (writer q).pos
      obtain ⟨width, hd, run⟩ := bind_success run

      by_cases ht : t.val < len.val
      · obtain ⟨v, hread, rfl, hw', hc, rfl, hend, hh⟩ := hash_compact_value_and_materialize_refines wf.wf_ty ht hp hq hw
        have hv : width.val = (τ ⟨t.val, ht⟩).bitSize := by
          rw [sub32 (by
              rw [cast_pos _ hq, cast_pos _ hend]
              omega), cast_pos _ hq, cast_pos _ hend, Nat.add_sub_cancel_left, ok.injEq] at hd
          rw [← hd, val32 (by omega)]

        use_push node_push_witness_refines len used wf s t off width digest (fun _ => v) (fun _ => hh) at run as ⟨_, _, push⟩
        have hh' := hw'.reads.room.1
        rw [padded_length] at hh'
        refine Ready.push hread.room hend hh' wf (fun i hi => by simpa only [padded_length] using (hs i hi).write hw') push
          ⟨fun _ b he => ?_, fun hop => absurd hop (by
            simp only [global_simps]
            decide)⟩
          asgn hread rfl (by
            simp only [global_simps, wireTag]
            assumption)

        obtain rfl : v = b := Term.witness.inj he
        have ho : off.val = q := cast_pos _ hq
        exact ⟨hv, by rw [ho, hv], by simpa only [ho] using hc⟩

      · use_push node_push_witness_refines len used wf s t off width digest (fun ht' => (ht ht').elim)
          (fun ht' => (ht ht').elim) at run as ⟨_, ht', _⟩
        exact (ht ht').elim

  · obtain ⟨_, _, run⟩ := bind_success run
    obtain ⟨_, _, run⟩ := bind_success run
    obtain ⟨⟨res, entropy⟩, _, run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok a =>
      obtain ⟨⟨res, _⟩, _, run⟩ := bind_success run
      cases res with
      | Err _ => cases run
      | Ok b =>
        dsimp only [Std.uncurry] at run
        plain_push h using node_push_fail_refines len used wf s t a b at run as ⟨_, _, h⟩

  · cases run
end

end SimplicityCore.Verification.Infer
