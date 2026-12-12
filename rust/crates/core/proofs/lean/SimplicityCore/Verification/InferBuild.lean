/- Live arena construction for the checked Core and Bitcoin catalogs. -/
import SimplicityCore.Verification.InferAppend
import SimplicityCore.Verification.CodecOrder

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

variable {cat : Catalog} {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len used : Std.Usize}
  {τ : Fin len.val → Ty} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
  {compact program buf : Bytes} {p q : Nat} {r : codec.BitReader} {w : codec.BitWriter}
  {si ti : Fin used.val → Fin len.val} {terms : ∀ i, Term cat.J (τ (si i)) (τ (ti i))}
variable {wire : Slice codec.WireNode} {count : Std.U32}
  {hidden network : Slice Digest} {vars : Slice infer.Var} {work map : Slice Std.U32}

/-- Number of non-hidden wire entries strictly before index i. -/
def rank (wire : Wire) : Nat → Nat
  | 0 => 0
  | i+1 => if wire.val[i]?.map codec.WireNode.tag = some codec.HIDDEN
      then rank wire i else rank wire i + 1

structure Mapping (wire : Wire) (map : Slice Std.U32) (ns : Slice node.Node)
    (count used : Nat) : Prop where
  size : used = rank wire count
  entry : ∀ i, i < count → ∃ n id, wire.val[i]? = some n ∧ map.val[i]? = some id ∧
    if n.tag = codec.HIDDEN then id = core.num.U32.MAX
    else id.val = rank wire i ∧ id.val < used ∧
      ∃ nd, ns.val[id.val]? = some nd ∧ n.tag = wireTag nd.op

private theorem Mapping.write {k : Nat} {j : Std.Usize} {id : Std.U32}
    {n : codec.WireNode} {ns' : Slice node.Node} {used' : Std.Usize}
    (m : Mapping wire map ns k used.val)
    (hj : j.val = k) (hm : k < map.length) (hn : wire.val[k]? = some n)
    (step : if n.tag = codec.HIDDEN then id = core.num.U32.MAX ∧ used' = used ∧ ns' = ns
      else Added n id used used' ns ns') :
    Mapping wire (map.set j id) ns' (k+1) used'.val := by
  have shape : used'.val = rank wire (k+1) ∧ used.val ≤ used'.val ∧
      ∀ i, i < used.val → ns'.val[i]? = ns.val[i]? := by
    simp only [rank,hn,Option.map_some,Option.some.injEq]
    split at step
    · rename_i h
      rw [if_pos h,step.2.1,step.2.2]
      exact ⟨m.size,le_rfl,fun _ _ => rfl⟩
    · rename_i h
      rw [if_neg h,step.size]
      exact ⟨by rw [m.size],Nat.le_succ _,step.old⟩
  refine ⟨shape.1,?_⟩
  intro i hi
  rw [Slice.set_val_eq,hj]
  by_cases e : i = k
  · subst i
    refine ⟨n,id,hn,List.getElem?_set_self hm,?_⟩
    split at step <;> rename_i h <;> simp only [h,↓reduceIte]
    · exact step.1
    · rw [step.index,step.size]
      exact ⟨m.size,Nat.lt_succ_self _,step.last⟩
  · obtain ⟨x,y,hx,hy,h⟩ := m.entry i (by omega)
    refine ⟨x,y,hx,by rwa [List.getElem?_set_ne (Ne.symm e)],?_⟩
    split at h <;> rename_i ht <;> simp only [ht,↓reduceIte]
    · exact h
    · rw [shape.2.2 _ h.2.1]
      exact ⟨h.1,h.2.1.trans_le shape.2.1,h.2.2⟩

@[local step] private theorem append_step (n : codec.WireNode) (s t : Std.U32)
    (hn : WordSpan program n) (table : cat.table network) (check : cat.accepts tys n s t)
    (h : Ready cat tys tmrs τ compact program ns rs used r w buf) :
    infer.append n s t wire hidden network map program compact r w buf work tys tmrs len ns rs used
      ⦃ fun (res,r',w',buf',_,ns',rs',used') =>
        match res with
        | .Ok id => Ready cat tys tmrs τ compact program ns' rs' used' r' w' buf' ∧ Added n id used used' ns ns'
        | .Err _ => True ⦄ := by
  obtain ⟨⟨res,_,_,_,_,_,_,_⟩,he,_⟩ := WP.spec_imp_exists
    (append_total n s t wire hidden network map program compact r w buf work tys tmrs len ns rs used)
  rw [he,WP.spec_ok]
  cases res with
  | Ok _ => exact append_preserves hn table check h he
  | Err _ => trivial

theorem build_loop (redeem : Bool) (hsp : WordSpans program wire count.val)
    (table : cat.table network)
    (ht : WfTyArena tys tmrs len.val τ) :
    (if redeem then infer.assemble_loop0 else infer.assemble_loop1)
      wire count hidden program compact network vars work map tys tmrs ns rs buf len 0#usize
      (reader 0) (writer 0) count
      ⦃ fun (_,m,ns',rs',buf',used',r',w',res) =>
          match res with
          | .Ok _ => ArrowChecks cat wire count.val vars tys →
              Ready cat tys tmrs τ compact program ns' rs' used' r' w' buf' ∧
              Mapping wire m ns' count.val used'.val
          | .Err _ => True ⦄ := by
  by_cases check : ArrowChecks cat wire count.val vars tys
  case neg =>
    split
    · obtain ⟨⟨_,_,_,_,_,_,_,_,e⟩,he,_⟩ := WP.spec_imp_exists
        (assemble_loop0_total wire count hidden program compact network vars work map tys tmrs
          ns rs buf len 0#usize (reader 0) (writer 0) count)
      rw [he,WP.spec_ok]; cases e <;> simp [check]
    · obtain ⟨⟨_,_,_,_,_,_,_,_,e⟩,he,_⟩ := WP.spec_imp_exists
        (assemble_loop1_total wire count hidden program compact network vars work map tys tmrs
          ns rs buf len 0#usize (reader 0) (writer 0) count)
      rw [he,WP.spec_ok]; cases e <;> simp [check]
  split <;>
    first | unfold infer.assemble_loop0 | unfold infer.assemble_loop1
  all_goals
    apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,_,_,_,n) => n.val)
      (inv := fun (_,m,ns,rs,buf,used,r,w,n) =>
        n.val ≤ count.val ∧ Ready cat tys tmrs τ compact program ns rs used r w buf ∧
        Mapping wire m ns (count.val-n.val) used.val)
    · rintro ⟨ws,m,ns,rs,buf,u,r,w,n⟩ ⟨hle,h,mp⟩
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
        split
        · exact (WP.spec_ok _).mpr trivial
        rename_i hmap
        let j := UScalar.cast .Usize (u32 (count.val-n.val))
        have hj : j.val = count.val-n.val := (U32.cast_Usize_val_eq _).trans hv
        have hm : j.val < m.length := by
          rw [ge_iff_le,UScalar.le_equiv,Slice.len_val] at hmap
          exact Nat.lt_of_not_ge hmap
        have he := List.getElem?_eq_getElem (l := wire.val) hi
        have eq : count.val-k.val = count.val-n.val+1 := by omega
        split
        · rename_i tag
          rw [slice_update_ok m j _ hm,bind_tc_ok,WP.spec_ok]
          dsimp only
          rw [eq]
          exact ⟨⟨by omega,h,mp.write hj (hj ▸ hm) he (by rw [if_pos tag]; exact ⟨rfl,rfl,rfl⟩)⟩,
            by omega⟩
        rename_i live
        obtain ⟨src,hs,_⟩ := WP.spec_imp_exists (src_total (u32 (count.val-n.val)))
        obtain ⟨tgt,ht,_⟩ := WP.spec_imp_exists (tgt_total (u32 (count.val-n.val)))
        obtain ⟨a,ha,_⟩ := WP.spec_imp_exists (get_total vars src)
        obtain ⟨b,hb,_⟩ := WP.spec_imp_exists (get_total vars tgt)
        obtain ⟨⟨res,_,_,_,_,_,_,_⟩,hr,post⟩ := WP.spec_imp_exists
          (append_step (wire := wire) (hidden := hidden) (map := m) (work := ws)
            _ a.mark b.mark span table (check _ hi (by omega) _ _ _ _ hs ht ha hb) h)
        simp only [hs,ht,ha,hb,bind_tc_ok,hr,Std.uncurry]
        split_ifs
        all_goals first
          | exact (WP.spec_ok _).mpr trivial
          | (cases res
             case Err => exact (WP.spec_ok _).mpr trivial
             dsimp only
             rw [slice_update_ok m j _ hm,bind_tc_ok,WP.spec_ok]
             dsimp only at post ⊢
             rw [eq]
             exact ⟨⟨by omega,post.1,mp.write hj (hj ▸ hm) he (by rw [if_neg live]; exact post.2)⟩,
               by omega⟩)
      · rename_i hz
        rw [Nat.eq_zero_of_not_pos (show ¬ 0 < n.val from hz),Nat.sub_zero] at mp
        exact (WP.spec_ok _).mpr (fun _ => ⟨h,mp⟩)
    · refine ⟨le_rfl,Ready.initial ht,?_⟩
      rw [Nat.sub_self]
      exact ⟨rfl,fun i hi => by omega⟩

/-- The record-level entry point trusts word offsets. The byte decoder
establishes this condition before it calls the builder. -/
private theorem assemble_sound {mode : codec.Mode} {tree : Slice infer.Branch}
    {sizes : infer.Lengths} {vs ws tr m ys ms ns' rs' buf'}
    (hsp : WordSpans program wire count.val)
    (table : cat.table network)
    (run : infer.assemble wire count hidden program compact mode network vars work tree
      map tys tmrs ns rs buf = ok (.Ok sizes,vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    sizes.wire = count ∧ (ArrowChecks cat wire count.val vs ys →
      AssembledFor cat (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31))
        ys ms sizes.types ns' rs' sizes.nodes buf' program compact ∧
      Mapping wire m ns' count.val sizes.nodes.val) := by
  let profile := if Slice.len network = jets.elements.ELEMENTS_JET_COUNT then codec.Profile.Elements
    else if Slice.len network = jets.bitcoin.BITCOIN_JET_COUNT then .Bitcoin else .Core false
  have hp : (if Slice.len network = jets.elements.ELEMENTS_JET_COUNT then ok codec.Profile.Elements
      else if Slice.len network = jets.bitcoin.BITCOIN_JET_COUNT then ok .Bitcoin else ok (.Core false))
      = (ok profile : RustM _) := by unfold profile; split_ifs <;> rfl
  obtain ⟨⟨res,v1,ws1,tr1,ys1,ms1⟩,he,ht⟩ := WP.spec_imp_exists
    (infer_types_sound profile (vars := vars) (work := work) (tree := tree)
      (tys := tys) (tmrs := tmrs) wire count)
  have hr : codec.BitReader.new 0#u64 = ok (reader 0) := rfl
  have hw : codec.BitWriter.new 0#u64 = ok (writer 0) := rfl
  obtain ⟨valid,hv,_⟩ := WP.spec_imp_exists (valid_catalog_total network)
  simp only [infer.assemble,hv,slice_len_ok,hp,bind_tc_ok,he,Std.uncurry,hr,hw] at run
  cases valid
  · cases run
  simp only [↓reduceIte] at run
  cases res with
  | Err _ => cases run
  | Ok l =>
    obtain ⟨τ,wf,inj⟩ := ht
    obtain ⟨⟨_,_,_,_,_,_,_,_,status⟩,hl,post⟩ := WP.spec_imp_exists
      (build_loop (hidden := hidden) (vars := v1) (work := ws1) (map := map)
        (compact := compact) (ns := ns) (rs := rs) (buf := buf)
        (match mode with | .Redeem => true | .Expression => false) hsp table wf)
    cases mode <;> simp only [Bool.false_eq_true,↓reduceIte] at hl
    all_goals
      simp only [hl,bind_tc_ok,Std.uncurry] at run
      cases status <;> dsimp only at post run
      all_goals repeat' first
        | solve | cases run; exact ⟨rfl,fun check => ⟨Ready.finish (fun h => inj h.1 h.2) (post check).1,(post check).2⟩⟩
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
    (table : cat.table network)
    (run : infer.infer_and_build_arena wire count hidden program compact mode network vars work tree
      map tys tmrs ns rs buf = ok (.Ok sizes,vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    sizes.wire = count ∧ (ArrowChecks cat wire count.val vs ys →
      AssembledFor cat (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31))
        ys ms sizes.types ns' rs' sizes.nodes buf' program compact ∧
      Mapping wire m ns' count.val sizes.nodes.val) := by
  unfold infer.infer_and_build_arena at run
  obtain ⟨⟨res,_,_,_,_,_,_,_,_,_⟩,ha,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok sz =>
    have result := assemble_sound hsp table ha
    cases mode with
    | Expression => cases run; exact result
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
        refine ⟨result.1,fun check => ?_⟩
        obtain ⟨⟨τ,si,ti,terms,wf,hp,hu⟩,rest⟩ := result.2 check
        exact ⟨⟨τ,si,ti,terms,{wf with wf_ty := scratch_preserves_tmrs scratch wf.wf_ty hs},hp,hu⟩,rest⟩

/-- No type, node, hash, offset, or payload assumption on the input bytes.
An empty commitment table selects the checked Core catalog. -/
theorem decode_and_build_arena_sound {mode : codec.Mode} {leadingZero : Bool}
    {tree : Slice infer.Branch} {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (hcore : core.slice.Slice.is_empty network = ok true)
    (run : infer.decode_and_build_arena program compact mode leadingZero network wire hidden
      vars work tree map tys tmrs ns rs buf =
      ok (.Ok sizes,wire',hidden',vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    Assembled (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31)) ys ms sizes.types ns' rs' sizes.nodes buf' program compact ∧
    Mapping wire' m ns' sizes.wire.val sizes.nodes.val ∧
    Simplicity.Codec.ValidWireDag (records wire' sizes.wire.val) ∧ sizes.wire.val ≤ wire'.length := by
  simp only [infer.decode_and_build_arena,infer.decode_for_assembly,hcore,bind_tc_ok,↓reduceIte] at run
  split at run <;> (
    obtain ⟨⟨res,_,_,_⟩,he,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok pair =>
      obtain ⟨n,u⟩ := pair
      obtain ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,hb,run⟩ := bind_success run
      cases run
      obtain ⟨valid,spans⟩ := decode_wire_dag_sound he
      obtain ⟨eq,build⟩ := infer_and_build_arena_sound (cat := .core) spans hcore hb
      obtain ⟨built,mp⟩ := build core_checks
      rw [eq]
      exact ⟨built,mp,valid,(canonical_sound (decode_wire_dag_checked he).2).2.2.1⟩)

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
  obtain ⟨⟨τ,si,ti,terms,hw,hp,hu,_⟩,_⟩ := decode_and_build_arena_sound coreNetwork_empty run
  refine ⟨τ,si,ti,terms,hw.wf_ty,hu ⟨kinds_empty _ ?_,.inl ?_⟩,hw,hp⟩
  · apply usize_small_le_max; unfold varCapacity; omega
  · change (List.replicate (varCapacity n + 1) _).length ≤ _
    rw [List.length_replicate]; unfold varCapacity; omega

open SimplicityCore.Verification.BitMachine

/-- Canonical decoding excludes a hidden root. Consequently its mapped
index is exactly the last live slot, even with intervening hidden rows. -/
def RootMapping (wire : Wire) (m : Slice Std.U32) (ns : Slice node.Node) (n used : Nat) :=
  ∃ w root nd, wire.val[n-1]? = some w ∧ m.val[n-1]? = some root ∧
    root.val + 1 = used ∧ ns.val[root.val]? = some nd ∧ w.tag = wireTag nd.op

theorem Mapping.root {n k jets : Nat} (mp : Mapping wire map ns n k)
    (valid : Simplicity.Codec.ValidWireDag (records wire n) jets) (hw : n ≤ wire.length) :
    0 < k ∧ RootMapping wire map ns n k := by
  have pos := valid.count.1
  have live := valid.root
  rw [records_length hw] at pos live
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨w,id,he,hm,h⟩ := mp.entry n (Nat.lt_succ_self _)
    have ht : w.tag ≠ codec.HIDDEN := by
      intro eq
      apply live
      refine ⟨record w,?_,?_⟩
      · simp only [records,List.getElem?_map,Nat.add_sub_cancel,
          List.getElem?_take_of_lt (Nat.lt_succ_self n),he,Option.map_some]
      · rw [record,eq,codec.HIDDEN]; rfl
    rw [if_neg ht] at h
    obtain ⟨idx,lt,nd,hn,tag⟩ := h
    refine ⟨Nat.zero_lt_of_lt lt,w,id,nd,he,hm,?_,hn,tag⟩
    simp only [mp.size,rank,he,Option.map_some,Option.some.injEq,ht,↓reduceIte,idx]

/-- The final wire record selects the same term, via the published map,
whose typed children, roots and compact witness stream the machine uses. -/
def TypedRootFor (cat : Catalog) (wire : Wire) (map : Slice Std.U32) (n : Nat) (ns : Slice node.Node)
    (rs : Slice node.NodeRoots) (compact : Bytes) {m l : Nat} (τ : Fin l → Ty)
    (si ti : Fin m → Fin l) (terms : ∀ i, Term cat.J (τ (si i)) (τ (ti i))) :=
  ∃ (w : codec.WireNode) (id : Std.U32) (nd : node.Node) (rt : node.NodeRoots) (h : id.val < m), wire.val[n-1]? = some w ∧ map.val[n-1]? = some id ∧
    id.val+1 = m ∧ ns.val[id.val]? = some nd ∧ w.tag = wireTag nd.op ∧
    rs.val[id.val]? = some rt ∧
    NodeOpWf cat.id τ id.val (fun k hk => si ⟨k,hk.trans h⟩)
      (fun k hk => ti ⟨k,hk.trans h⟩) (fun k hk => terms ⟨k,hk.trans h⟩)
      nd (si ⟨_,h⟩) (ti ⟨_,h⟩) (terms ⟨_,h⟩) ∧
    toBytesList rt.cmr = (Simplicity.Merkle.cmr cat.root (terms ⟨_,h⟩)).toBytes ∧
    (∃ p, Assignment compact p (fun i => segment (terms i)))

abbrev TypedRoot := TypedRootFor .core

theorem typed_root {n : Nat}
    (hw : WfNodeArena cat.root cat.id tys tmrs len.val τ ns rs used.val si ti terms)
    (root : RootMapping wire map ns n used.val)
    (assignment : ∃ p, Assignment compact p (fun i => segment (terms i))) :
    TypedRootFor cat wire map n ns rs compact τ si ti terms := by
  obtain ⟨w,id,nd,ew,ei,last,en,tag⟩ := root
  have hi : id.val < used.val := by omega
  have hn := hi.trans_le hw.len_le_nodes
  rw [List.getElem?_eq_getElem hn,Option.some.injEq] at en
  subst nd
  obtain ⟨_,_,_,_,op,cmr,_⟩ := hw.entry_wf ⟨_,hi⟩
  exact ⟨w,id,_,_,hi,ew,ei,last,List.getElem?_eq_getElem hn,tag,
    List.getElem?_eq_getElem (hi.trans_le hw.len_le_roots),op,cmr,assignment⟩

/-- Resource-checked execution from any live node, with the final wire
mapped to the typed root of the program. -/
def Executes (cat : Catalog) {Env : Type} (profile : bit_machine.Environment)
    (js : Simplicity.JetSem cat.J Env) (env : Env) (costs : Slice Std.U32)
    (sizes : infer.Lengths) (wire' : Wire) (m : Slice Std.U32) (ys : Slice types.TyEntry)
    (ms : Slice Digest) (ns' : Slice node.Node) (rs' : Slice node.NodeRoots)
    (buf' program compact : Bytes) : Prop :=
    ∃ τ si ti terms, WfNodeArena cat.root cat.id ys ms sizes.types.val τ
        ns' rs' sizes.nodes.val si ti terms ∧
      0 < sizes.nodes.val ∧ Mapping wire' m ns' sizes.wire.val sizes.nodes.val ∧
      RootMapping wire' m ns' sizes.wire.val sizes.nodes.val ∧
      TypedRootFor cat wire' m sizes.wire.val ns' rs' compact τ si ti terms ∧
      PayloadsWf τ ns' sizes.nodes.val si ti terms buf' program ∧
      ∀ (root : Std.U32) (hi : root.val < sizes.nodes.val)
        (bounds bs : Slice analysis.NodeBounds) (b : analysis.NodeBounds) (tc tf : Std.U32)
        (cells : Bytes) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
        (steps : Std.U32) (a : (τ (si ⟨root.val,hi⟩)).Sem),
      sizes.nodes.val ≤ bounds.length →
      analysis.compute_bounds_into ys sizes.types ns' sizes.nodes
        costs bounds = ok (.Ok (),bs) →
      bs.val[root.val]? = some b →
      (∃ nd, ns'.val[root.val]? = some nd ∧ analysis.total_cells ys sizes.types nd b = ok (.Ok tc)) →
      analysis.total_frames b = ok (.Ok tf) →
      CellsMatch cells 0 (encode a) → tc.val ≤ 8*cells.length → tf.val ≤ min rf.length wf.length →
      b.max_stack.val ≤ cs.length → b.cost.val < U32.max → b.cost.val / 20 + 1 ≤ steps.val →
      ∃ res cells' rf' wf' cs',
        bit_machine.run profile ys sizes.types ns' rs' sizes.nodes root buf' program cells rf wf cs steps =
          ok (res,cells',rf',wf',cs') ∧
        match Simplicity.eval js env (terms ⟨root.val,hi⟩) a with
        | some v => ∃ f, res = core.result.Result.Ok f ∧
            f.start.val = (τ (si ⟨root.val,hi⟩)).bitSize ∧
            f.cursor.val = f.start.val + (τ (ti ⟨root.val,hi⟩)).bitSize ∧
            CellsMatch cells' f.start.val (encode v)
        | none => res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
            res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
            res = core.result.Result.Err bit_machine.ExecError.JetFailed

theorem assembled_exec {Env : Type} {profile : bit_machine.Environment}
    {js : Simplicity.JetSem cat.J Env} {env : Env} {costs : Slice Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost cat.J} {sizes : infer.Lengths}
    {wire' m ys ms ns' rs' buf' canonical limit}
    (compat : JetCompatible profile js env cat.id) (roots : js.toJetRoot = cat.root)
    (cost_ok : SimplicityCore.Verification.Analysis.JetCostsWf cat.id jc costs)
    (built : AssembledFor cat canonical ys ms sizes.types ns' rs' sizes.nodes buf' program compact)
    (mp : Mapping wire' m ns' sizes.wire.val sizes.nodes.val)
    (valid : Simplicity.Codec.ValidWireDag (records wire' sizes.wire.val) limit)
    (le : sizes.wire.val ≤ wire'.length) :
    Executes cat profile js env costs sizes wire' m ys ms ns' rs' buf' program compact := by
  obtain ⟨τ,si,ti,terms,hw,hp,_,assignment⟩ := built
  obtain ⟨pos,root⟩ := mp.root valid le
  refine ⟨τ,si,ti,terms,hw,pos,mp,root,typed_root hw root assignment,hp,?_⟩
  rintro root hi bounds bs b tc tf cells rf wf cs steps a hlen hc hb ⟨nd,hn,htc⟩ htf ha hz hf hs hu hsteps
  rw [List.getElem?_eq_getElem (hi.trans_le hw.len_le_nodes),Option.some.injEq] at hn
  subst nd
  obtain ⟨res,cells',rf',wf',cs',he,post⟩ :=
    exec_into_with_computed_bounds_of_cost compat (by rw [roots]; exact hw) hp root hi
      _ cost_ok bounds bs hlen hc b hb tc tf htc htf cells rf wf cs steps a ha hz hf hs hu hsteps
  refine ⟨_,_,_,_,_,he,?_⟩
  split at post <;> rename_i hv <;> rw [hv]
  · obtain ⟨f,hr,hstart,hcursor,_,_,_,_,_,_,hm,_⟩ := post
    exact ⟨f,hr,hstart,by rwa [hstart],by rwa [hstart]⟩
  · exact post

/-- For any live root and any scratch contents, the runtime resource checks
and the input cells suffice. All typing, jet and payload facts come from the
successful Core assembly and the checked catalog. -/
theorem decode_core_exec_sound {mode : codec.Mode} {leadingZero : Bool}
    {tree : Slice infer.Branch} {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (run : infer.decode_and_build_arena program compact mode leadingZero coreNetwork wire hidden
      vars work tree map tys tmrs ns rs buf =
      ok (.Ok sizes,wire',hidden',vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    Executes .core .Core CoreJet.jetSem () (Array.to_slice jets.catalog.CORE_JET_COSTS)
      sizes wire' m ys ms ns' rs' buf' program compact := by
  obtain ⟨built,mp,valid,le⟩ := decode_and_build_arena_sound coreNetwork_empty run
  exact assembled_exec CoreJetCompatible.coreJet rfl coreJetCosts_wf built mp valid le

end SimplicityCore.Verification.Infer
