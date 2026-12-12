/- Live arena construction for standalone Core. -/
import SimplicityCore.Verification.InferAppend
import SimplicityCore.Verification.CodecDecode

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

variable {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len used : Std.Usize}
  {τ : Fin len.val → Ty} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
  {compact program buf : Bytes} {p q : Nat} {r : codec.BitReader} {w : codec.BitWriter}
  {si ti : Fin used.val → Fin len.val} {terms : ∀ i, Term CoreJet (τ (si i)) (τ (ti i))}
variable {wire : Slice codec.WireNode} {count : Std.U32}
  {hidden network : Slice Digest} {vars : Slice infer.Var} {work map : Slice Std.U32}

@[local step] private theorem append_step (n : codec.WireNode) (s t : Std.U32)
    (hn : WordSpan program n) (hcore : core.slice.Slice.is_empty network = ok true)
    (h : Ready tys tmrs τ compact program ns rs used r w buf) :
    infer.append n s t wire hidden network map program compact r w buf work tys tmrs len ns rs used
      ⦃ fun (res,r',w',buf',_,ns',rs',used') =>
        match res with
        | .Ok _ => Ready tys tmrs τ compact program ns' rs' used' r' w' buf'
        | .Err _ => True ⦄ := by
  obtain ⟨⟨res,_,_,_,_,_,_,_⟩,he,_⟩ := WP.spec_imp_exists
    (append_total n s t wire hidden network map program compact r w buf work tys tmrs len ns rs used)
  rw [he,WP.spec_ok]
  cases res with
  | Ok _ => exact append_preserves hn hcore h he
  | Err _ => trivial

theorem build_loop (redeem : Bool) (hsp : WordSpans program wire count.val)
    (hcore : core.slice.Slice.is_empty network = ok true)
    (ht : WfTyArena tys tmrs len.val τ) :
    (if redeem then infer.assemble_loop0 else infer.assemble_loop1)
      wire count hidden program compact network vars work map tys tmrs ns rs buf len 0#usize
      (reader 0) (writer 0) count
      ⦃ fun (_,_,ns',rs',buf',used',r',w',res) =>
          match res with
          | .Ok _ => Ready tys tmrs τ compact program ns' rs' used' r' w' buf'
          | .Err _ => True ⦄ := by
  split <;>
    first | unfold infer.assemble_loop0 | unfold infer.assemble_loop1
  all_goals
    apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,_,_,_,n) => n.val)
      (inv := fun (_,_,ns,rs,buf,used,r,w,n) =>
        n.val ≤ count.val ∧ Ready tys tmrs τ compact program ns rs used r w buf)
    · rintro ⟨ws,m,ns,rs,buf,u,r,w,n⟩ ⟨hle,h⟩
      first | unfold infer.assemble_loop0.body | unfold infer.assemble_loop1.body
      dsimp only
      split
      · rename_i hn
        obtain ⟨k,hk,hk'⟩ := u32_sub_ok (x := n) (y := 1#u32) hn
        change k.val = n.val - 1 at hk'
        change 0 < n.val at hn
        have hv : (u32 (count.val-n.val)).val = count.val-n.val :=
          val32 (by have : count.val < 2^32 := count.hBounds; omega)
        simp only [sub32 hle,hk,bind_tc_ok,lift,slice_len_ok]
        split
        · exact (WP.spec_ok _).mpr trivial
        rename_i hw
        rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq,hv] at hw
        have hi := Nat.lt_of_not_ge hw
        have span := hsp _ hi (by omega)
        simp only [slice_index_eq wire ((U32.cast_Usize_val_eq _).trans hv) hi,bind_tc_ok]
        wire_steps
      · exact (WP.spec_ok _).mpr h
    · exact ⟨le_rfl,Ready.initial ht⟩

/-- The record-level entry point trusts word offsets. The byte decoder
establishes this condition before it calls the builder. -/
private theorem assemble_sound {mode : codec.Mode} {tree : Slice infer.Branch}
    {sizes : infer.Lengths} {vs ws tr m ys ms ns' rs' buf'}
    (hsp : WordSpans program wire count.val)
    (hcore : core.slice.Slice.is_empty network = ok true)
    (run : infer.assemble wire count hidden program compact mode network vars work tree
      map tys tmrs ns rs buf = ok (.Ok sizes,vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    Assembled (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31)) ys ms sizes.types ns' rs' sizes.nodes buf' program := by
  obtain ⟨⟨res,v1,ws1,tr1,ys1,ms1⟩,he,ht⟩ := WP.spec_imp_exists
    (infer_types_sound (vars := vars) (work := work) (tree := tree)
      (tys := tys) (tmrs := tmrs) wire count)
  have hr : codec.BitReader.new 0#u64 = ok (reader 0) := rfl
  have hw : codec.BitWriter.new 0#u64 = ok (writer 0) := rfl
  simp only [infer.assemble,hcore,bind_tc_ok,↓reduceIte,he,Std.uncurry,hr,hw] at run
  cases res with
  | Err _ => cases run
  | Ok l =>
    obtain ⟨τ,wf,inj⟩ := ht
    obtain ⟨⟨_,_,_,_,_,_,_,_,status⟩,hl,post⟩ := WP.spec_imp_exists
      (build_loop (hidden := hidden) (vars := v1) (work := ws1) (map := map)
        (compact := compact) (ns := ns) (rs := rs) (buf := buf)
        (match mode with | .Redeem => true | .Expression => false) hsp hcore wf)
    cases mode <;> simp only [Bool.false_eq_true,↓reduceIte] at hl
    all_goals
      simp only [hl,bind_tc_ok,Std.uncurry] at run
      cases status <;> dsimp only at post run
      all_goals repeat' first
        | solve | cases run; exact Ready.finish (fun h => inj h.1 h.2) post
        | solve | cases run
        | split at run
        | obtain ⟨_,_,run⟩ := bind_success run

-- The split keeps all published type roots in the untouched first slice.
private theorem scratch_preserves_tmrs {head tail : Slice Digest}
    {back : Slice Digest × Slice Digest → Slice Digest} (scratch : Slice Digest)
    (h : WfTyArena tys tmrs len.val τ)
    (hs : core.slice.Slice.split_at_mut tmrs len = ok ((head,tail),back)) :
    WfTyArena tys (back (head,scratch)) len.val τ := by
  simp only [core.slice.Slice.split_at_mut, rust_primitives.slice.slice_split_at_mut,
    Aeneas.Std.core.slice.Slice.split_at_mut, h.len_le_tmrs, ↓reduceDIte, bind_tc_ok,
    Std.uncurry] at hs
  cases hs
  dsimp only
  split
  · have hl : (tmrs.val.splitAt len.val).1.length = len.val := by
      rw [List.splitAt_eq, List.length_take, Nat.min_eq_left h.len_le_tmrs]
    refine ⟨h.len_le_tys, ?_, fun i => ?_⟩
    · simp only [Slice.length, List.length_append, hl]; omega
    · dsimp only
      rw [List.getElem_append_left (by rw [hl]; exact i.isLt)]
      simpa only [List.splitAt_eq, List.getElem_take] using h.entry_wf i
  · exact h

/-- Maximal sharing only uses the unused suffix of the TMR arena. -/
theorem infer_and_build_arena_sound {mode : codec.Mode} {tree : Slice infer.Branch}
    {sizes : infer.Lengths} {vs ws tr m ys ms ns' rs' buf'}
    (hsp : WordSpans program wire count.val)
    (hcore : core.slice.Slice.is_empty network = ok true)
    (run : infer.infer_and_build_arena wire count hidden program compact mode network vars work tree
      map tys tmrs ns rs buf = ok (.Ok sizes,vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    Assembled (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31)) ys ms sizes.types ns' rs' sizes.nodes buf' program := by
  unfold infer.infer_and_build_arena at run
  obtain ⟨⟨res,_,_,_,_,_,_,_,_,_⟩,ha,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok sz =>
    have h := assemble_sound hsp hcore ha
    cases mode with
    | Expression => cases run; exact h
    | Redeem =>
      simp only [Std.uncurry, slice_len_ok, bind_tc_ok] at run
      split at run
      · cases run
      obtain ⟨⟨⟨_,_⟩,_⟩,hs,run⟩ := bind_success run
      obtain ⟨⟨res,scratch,_⟩,_,run⟩ := bind_success run
      cases res with
      | Err _ => cases run
      | Ok _ =>
        cases run
        obtain ⟨τ,si,ti,terms,wf,hp,hu⟩ := h
        exact ⟨τ,si,ti,terms,{wf with wf_ty := scratch_preserves_tmrs scratch wf.wf_ty hs},hp,hu⟩

/-- No type, node, hash, offset, or payload assumption on the input bytes.
An empty commitment table selects the checked Core catalog. -/
theorem decode_and_build_arena_sound {mode : codec.Mode} {leadingZero : Bool}
    {tree : Slice infer.Branch} {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (hcore : core.slice.Slice.is_empty network = ok true)
    (run : infer.decode_and_build_arena program compact mode leadingZero network wire hidden
      vars work tree map tys tmrs ns rs buf =
      ok (.Ok sizes,wire',hidden',vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    Assembled (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31)) ys ms sizes.types ns' rs' sizes.nodes buf' program := by
  simp only [infer.decode_and_build_arena,infer.decode_for_assembly,hcore,bind_tc_ok,↓reduceIte] at run
  split at run <;> (
    obtain ⟨⟨res,_,_,_⟩,he,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok pair =>
      obtain ⟨n,u⟩ := pair
      obtain ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,hb,run⟩ := bind_success run
      cases run
      exact infer_and_build_arena_sound (decode_wire_dag_checked he).1.spans hcore hb)

def coreNetwork : Slice Digest := ⟨[],Nat.zero_le _⟩

theorem coreNetwork_empty : core.slice.Slice.is_empty coreNetwork = ok true := by
  simp only [core.slice.Slice.is_empty,slice_len_ok,bind_tc_ok]
  rw [decide_eq_true (UScalar.eq_of_val_eq (by rw [Slice.len_val]; rfl))]

/-- The conservative allocation for a workspace of up to N wire nodes,
capped at the format limit. Only the type and variable slots matter here. -/
def varCapacity (n : Nat) := 6 * min n 8000000 + 141

def initialVars (n : Nat) : Slice infer.Var :=
  ⟨List.replicate (varCapacity n) infer.EMPTY_VAR,by
    rw [List.length_replicate]; apply usize_small_le_max; unfold varCapacity; omega⟩

def initialTypes (n : Nat) : Slice types.TyEntry :=
  ⟨List.replicate (varCapacity n + 1) ⟨0#u32,0#u32,0#u32,0#u32⟩,by
    rw [List.length_replicate]; apply usize_small_le_max; unfold varCapacity; omega⟩

/-- Both wire selectors and both modes, with the standard Core workspace.
All other buffers may contain arbitrary data. A successful call alone
supplies the typing, canonical indices and execution payloads. -/
theorem decode_core_arena_sound {mode : codec.Mode} {leadingZero : Bool} {n : Nat}
    {tree : Slice infer.Branch} {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (run : infer.decode_and_build_arena program compact mode leadingZero coreNetwork wire hidden
      (initialVars n) work tree map (initialTypes n) tmrs ns rs buf =
      ok (.Ok sizes,wire',hidden',vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    ∃ τ si ti terms, WfTyArena ys ms sizes.types.val τ ∧ Function.Injective τ ∧
      WfNodeArena CoreJet.jetRoot coreJetId ys ms sizes.types.val τ ns' rs' sizes.nodes.val si ti terms ∧
      PayloadsWf τ ns' sizes.nodes.val si ti terms buf' program := by
  obtain ⟨τ,si,ti,terms,hw,hp,hu⟩ := decode_and_build_arena_sound coreNetwork_empty run
  refine ⟨τ,si,ti,terms,hw.wf_ty,hu ⟨kinds_empty _ ?_,.inl ?_⟩,hw,hp⟩
  · apply usize_small_le_max; unfold varCapacity; omega
  · change (List.replicate (varCapacity n + 1) _).length ≤ _
    rw [List.length_replicate]; unfold varCapacity; omega

open SimplicityCore.Verification.BitMachine

/-- For any live root and any scratch contents, the runtime resource checks
and the input cells suffice. All typing, jet and payload facts come from the
successful Core assembly and the checked catalog. -/
theorem decode_core_exec_sound {mode : codec.Mode} {leadingZero : Bool}
    {tree : Slice infer.Branch} {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (run : infer.decode_and_build_arena program compact mode leadingZero coreNetwork wire hidden
      vars work tree map tys tmrs ns rs buf =
      ok (.Ok sizes,wire',hidden',vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    ∃ τ si ti terms, WfNodeArena CoreJet.jetRoot coreJetId ys ms sizes.types.val τ
        ns' rs' sizes.nodes.val si ti terms ∧
      ∀ (root : Std.U32) (hi : root.val < sizes.nodes.val)
        (bounds bs : Slice analysis.NodeBounds) (b : analysis.NodeBounds) (tc tf : Std.U32)
        (cells : Bytes) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
        (steps : Std.U32) (a : (τ (si ⟨root.val,hi⟩)).Sem),
      sizes.nodes.val ≤ bounds.length →
      analysis.compute_bounds_into ys sizes.types ns' sizes.nodes
        (Array.to_slice jets.catalog.CORE_JET_COSTS) bounds = ok (.Ok (),bs) →
      bs.val[root.val]? = some b →
      (∃ nd, ns'.val[root.val]? = some nd ∧ analysis.total_cells ys sizes.types nd b = ok (.Ok tc)) →
      analysis.total_frames b = ok (.Ok tf) →
      CellsMatch cells 0 (encode a) → tc.val ≤ 8*cells.length → tf.val ≤ min rf.length wf.length →
      b.max_stack.val ≤ cs.length → b.cost.val < U32.max → b.cost.val / 20 + 1 ≤ steps.val →
      ∃ res cells' rf' wf' cs',
        bit_machine.exec_into ys sizes.types ns' rs' sizes.nodes root buf' program cells rf wf cs steps =
          ok (res,cells',rf',wf',cs') ∧
        match Simplicity.eval CoreJet.jetSem () (terms ⟨root.val,hi⟩) a with
        | some v => ∃ f, res = core.result.Result.Ok f ∧
            f.start.val = (τ (si ⟨root.val,hi⟩)).bitSize ∧
            f.cursor.val = f.start.val + (τ (ti ⟨root.val,hi⟩)).bitSize ∧
            CellsMatch cells' f.start.val (encode v)
        | none => res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
            res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
            res = core.result.Result.Err bit_machine.ExecError.JetFailed := by
  obtain ⟨τ,si,ti,terms,hw,hp,_⟩ := decode_and_build_arena_sound coreNetwork_empty run
  refine ⟨τ,si,ti,terms,hw,?_⟩
  rintro root hi bounds bs b tc tf cells rf wf cs steps a hlen hc hb ⟨nd,hn,htc⟩ htf ha hz hf hs hu hsteps
  rw [List.getElem?_eq_getElem (hi.trans_le hw.len_le_nodes),Option.some.injEq] at hn
  subst nd
  obtain ⟨res,cells',rf',wf',cs',he,post⟩ :=
    exec_into_with_computed_bounds_of_cost CoreJetCompatible.coreJet hw hp root hi
      _ coreJetCosts_wf bounds bs hlen hc b hb tc tf htc htf cells rf wf cs steps a ha hz hf hs hu hsteps
  refine ⟨_,_,_,_,_,he,?_⟩
  split at post <;> rename_i hv <;> rw [hv]
  · obtain ⟨f,hr,hstart,hcursor,_,_,_,_,_,_,hm,_⟩ := post
    exact ⟨f,hr,hstart,by rwa [hstart],by rwa [hstart]⟩
  · exact post

end SimplicityCore.Verification.Infer
