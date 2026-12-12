/- End-to-end replay, CMR preservation, and coverage soundness for pruned programs. -/
import SimplicityCore.Verification.WireSharing
import SimplicityCore.Verification.TrackedBitMachine
import SimplicityCore.Verification.CodecDecode
import SimplicityCore.Verification.Prune

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Codec
open SimplicityCore.Verification
open simplicity_core

namespace SimplicityCore.Verification.Prune

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

open Sha256 BitMachine

private theorem cleared (m : Bytes) : prune.fill m 0#u8 ⦃ fun out => ∀ i (hi : i < out.length), out.val[i] = 0#u8 ⦄ := by
  rw [prune.fill, slice_len_ok, bind_tc_ok, prune.fill_loop]
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val)
    (inv := fun (s, n) => n.val ≤ s.length ∧ ∀ i (hi : i < s.length), n.val ≤ i → s.val[i] = 0#u8)
  · rintro ⟨s, n⟩ ⟨le, prev⟩
    unfold prune.fill_loop.body
    dsimp only
    split
    · rename_i hn
      change 0 < n.val at hn
      obtain ⟨k, hk, vk, _⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := n) (y := 1#usize) hn)
      change k.val = n.val - 1 at vk
      have lt : k.val < s.length := by omega
      simp only [hk, bind_tc_ok, slice_len_ok, UScalar.lt_equiv, Slice.len_val, lt, ↓reduceIte, slice_update_ok s k _ lt, WP.spec_ok]
      refine ⟨⟨by rw [Slice.set_length]; omega, fun i h l => ?_⟩, by omega⟩
      simp only [Slice.set_val_eq]
      by_cases e : k.val = i
      · subst i
        simp
      · rw [List.getElem_set_ne e]
        exact prev i (by rwa [Slice.set_length] at h) (by omega)
    · rename_i hz
      exact (WP.spec_ok _).mpr (fun i hi => prev i hi ((Nat.le_of_not_gt hz).trans (Nat.zero_le _)))
  · exact ⟨by rw [Slice.len_val], fun i hi h => (by rw [Slice.len_val] at h; omega)⟩

/-- The ordinary executor succeeds in the same environment as the trace.
The trace starts from a cleared mask and accounts for the returned flags. -/
def ReplayFor (env : bit_machine.Environment) (size : infer.Lengths) (idx : Std.U32) (ty : Slice types.TyEntry)
    (ns : Slice node.Node) (roots : Slice node.NodeRoots) (buf program c : Bytes)
    (a b : Frames) (t : Stack) (fuel : Std.U32) (m : Bytes) :=
  ∃ (c₀ : Bytes) (a₀ b₀ : Frames) (t₀ : Stack) (f : bit_machine.Frame) (m₀ : Bytes),
    (match env with
     | .Core => bit_machine.exec_into ty size.types ns roots size.nodes idx buf program c₀ a₀ b₀ t₀ fuel
     | .Bitcoin btc => bit_machine.exec_into_bitcoin ty size.types ns roots size.nodes idx buf program c₀ a₀ b₀ t₀ fuel btc
     | .Elements elm => bit_machine.exec_into_elements ty size.types ns roots size.nodes idx buf program c₀ a₀ b₀ t₀ fuel elm) =
      ok (.Ok f, c, a, b, t) ∧
    (∀ i (hi : i < m₀.length), m₀.val[i] = 0#u8) ∧
    Executed env ty size.types ns roots size.nodes buf program idx c₀ a₀ b₀ t₀ fuel m₀ m

abbrev Replay := ReplayFor .Core

def machine : prune.Run → bit_machine.Environment
  | .Core _ => .Core
  | .Bitcoin btc => .Bitcoin btc
  | .Elements elm => .Elements elm

theorem run_replays {env size idx ty ns roots buf program c₀ a₀ b₀ t₀ fuel m₀ f c a b t m}
    (run : prune.run env size idx ty ns roots buf program c₀ a₀ b₀ t₀ fuel m₀ = ok (.Ok f, c, a, b, t, m)) :
    ReplayFor (machine env) size idx ty ns roots buf program c a b t fuel m := by
  obtain ⟨mask, hm, zero⟩ := WP.spec_imp_exists (cleared m₀)
  rw [prune.run, hm, bind_tc_ok] at run
  have he : bit_machine.run_tracked (machine env) ty size.types ns roots size.nodes idx buf program c₀ a₀ b₀ t₀ fuel mask =
      ok (.Ok f, c, a, b, t, m) := by cases env <;> exact run
  have cap : size.nodes.val ≤ mask.length := by
    by_contra h
    have bad : size.nodes > Slice.len mask := by rwa [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, ← not_le]
    simp only [bit_machine.run_tracked, slice_len_ok, lift, bind_tc_ok, bad, ↓reduceIte] at he
    split_ifs at he <;> cases he
  obtain ⟨eq, tr⟩ := run_tracked_erases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap he
  refine ⟨c₀, a₀, b₀, t₀, f, mask, ?_, zero, tr f rfl⟩
  cases env <;> exact eq

def OriginalFor (p w : Bytes) (prof : codec.Profile) (net : Slice Digest) (cmr : Digest) : Prop :=
  ∃ wire hidden map n u wire₁ hidden₁ map₁ vs ws tr ys ms ns rs buf
      sz vs₁ ws₁ tr₁ map₂ ys₁ ms₁ ns₁ rs₁ buf₁ i original,
    prune.decode p prof net wire hidden map = ok (.Ok (n, u), wire₁, hidden₁, map₁) ∧
    infer.assemble wire₁ n hidden₁ p w .Redeem net vs ws tr map₁ ys ms ns rs buf =
      ok (.Ok sz, vs₁, ws₁, tr₁, map₂, ys₁, ms₁, ns₁, rs₁, buf₁) ∧
    core.num.Usize.wrapping_sub sz.nodes 1#usize = ok i ∧ Slice.index_usize rs₁ i = ok original ∧ original.cmr = cmr

abbrev Original (p w : Bytes) (lz : Bool) := OriginalFor p w (.Core lz)

def Encoded (data : Bytes) (bits : Std.U64) (p : Bytes) : Prop :=
  ∃ size, prune.bytes bits = ok size ∧
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8) data { «end» := size } = ok p

def StrictFor (p w : Bytes) (prof : codec.Profile) (net : Slice Digest) (sz : infer.Lengths)
    (wire : Wire) (hidden : Slice Digest) (map : Slice Std.U32)
    (ys : Slice types.TyEntry) (ns : Slice node.Node) (rs : Slice node.NodeRoots) (buf : Bytes) : Prop :=
  ∃ wire₀ hidden₀ vs ws tr m tys tmrs nodes roots pad vs₁ ws₁ tr₁ ms₁,
    prune.strict p w prof net wire₀ hidden₀ vs ws tr m tys tmrs nodes roots pad =
      ok (.Ok sz, wire, hidden, vs₁, ws₁, tr₁, map, ys, ms₁, ns, rs, buf)

abbrev Strict (p w : Bytes) (lz : Bool) := StrictFor p w (.Core lz)

def CanonicalFor (prof : codec.Profile) (sz : infer.Lengths) (wire : Wire) (hidden : Slice Digest)
    (map : Slice Std.U32) (rs : Slice node.NodeRoots) : Prop :=
  Simplicity.Codec.ValidWireDag (records wire sz.wire.val) (jetCount prof) ∧
    ∃ ids : Fin sz.wire.val → Simplicity.Admission.Identity,
      Radix.Identities wire hidden map rs ids ∧ Simplicity.Admission.MaximalSharing ids

abbrev Canonical := CanonicalFor (.Core false)

private theorem wire_count {p w net wire n hidden vs ws tr m tys tmrs nodes roots pad sz vs₁ ws₁ tr₁ map ys ms₁ ns rs buf}
    (h : infer.assemble wire n hidden p w .Redeem net vs ws tr m tys tmrs nodes roots pad =
      ok (.Ok sz, vs₁, ws₁, tr₁, map, ys, ms₁, ns, rs, buf)) : sz.wire = n := by
  unfold infer.assemble at h
  obtain ⟨b, _, h⟩ := bind_success h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨⟨r, _, _, _, _, _⟩, _, h⟩ := bind_success h
  cases r
  case Err => cases h
  repeat' first
    | solve | cases h; rfl
    | solve | cases h
    | (obtain ⟨⟨_, _, _, _, _, _, _, _, status⟩, _, h⟩ := bind_success h
       cases status)
    | (obtain ⟨r, _, h⟩ := bind_success h
       casesm core.result.Result _ _)
    | obtain ⟨_, _, h⟩ := bind_success h
    | split at h

private theorem build_checked {prof p w net wire n hidden vs ws tr m tys tmrs nodes roots pad sz vs₁ ws₁ tr₁ map ys ms₁ ns rs buf}
    (hb : infer.infer_and_build_arena wire n hidden p w .Redeem net vs ws tr m tys tmrs nodes roots pad =
      ok (.Ok sz, vs₁, ws₁, tr₁, map, ys, ms₁, ns, rs, buf))
    (valid : Simplicity.Codec.ValidWireDag (records wire n.val) (jetCount prof)) :
    CanonicalFor prof sz wire hidden map rs := by
  unfold infer.infer_and_build_arena at hb
  obtain ⟨⟨res, _, _, _, _, _, _, _, _, _⟩, ha, hb⟩ := bind_success hb
  cases res with
  | Err _ => cases hb
  | Ok _ =>
    simp only [Std.uncurry, slice_len_ok, bind_tc_ok] at hb
    split at hb
    · cases hb
    obtain ⟨⟨⟨_, _⟩, _⟩, _, hb⟩ := bind_success hb
    obtain ⟨⟨res, _, _⟩, hs, hb⟩ := bind_success hb
    cases res <;> cases hb
    obtain ⟨ids, p, q, _⟩ := Radix.check_wire_sharing_refines hs (by simp)
    unfold CanonicalFor
    rw [wire_count ha]
    exact ⟨valid, ids, p, q rfl⟩

theorem StrictFor.checked {p w prof net sz wire hidden map ys ns rs buf}
    (h : StrictFor p w prof net sz wire hidden map ys ns rs buf) : CanonicalFor prof sz wire hidden map rs := by
  obtain ⟨wire₀, hidden₀, vs, ws, tr, m, tys, tmrs, nodes, roots, pad, vs₁, ws₁, tr₁, ms₁, run⟩ := h
  cases prof <;> simp only [prune.strict, infer.decode_and_build_arena, infer.assemble_bitcoin_program_into,
    infer.assemble_elements_program_into, lift, bind_tc_ok] at run
  all_goals
    obtain ⟨⟨res, _, _, _⟩, hd, run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok pair =>
      obtain ⟨n, u⟩ := pair
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, hb, run⟩ := bind_success run
      cases run
      apply build_checked hb
      first
      | exact (decode_profile_sound hd).1
      | unfold infer.decode_for_assembly at hd
        split at hd
        · exact (decode_wire_dag_sound hd).1
        obtain ⟨b, _, hd⟩ := bind_success hd
        cases b with
        | false => cases hd
        | true =>
          simp only [↓reduceIte] at hd
          exact (decode_wire_dag_sound hd).1

theorem Strict.checked {p w lz net sz wire hidden map ys ns rs buf} (h : Strict p w lz net sz wire hidden map ys ns rs buf) :
    Canonical sz wire hidden map rs := StrictFor.checked (prof := .Core lz) h

local macro "ok_bind " h:rcasesPat " at " run:ident : tactic =>
  `(tactic| (obtain ⟨⟨r, _⟩, $h, $run:ident⟩ := bind_success $run:ident
             cases r
             case Err => cases $run:ident
             try dsimp only [Std.uncurry] at $run:ident))
local macro "ok_guard " h:rcasesPat " at " run:ident : tactic =>
  `(tactic| (obtain ⟨$h, $run:ident⟩ := guard_passed $run:ident (by intro h; cases h)))

/-- The single replay contract for the three public pruning entry points. -/
def Sound (prof : codec.Profile) (env : bit_machine.Environment) (net : Slice Digest)
    (p w : Bytes) (out : prune.Pruned) (wire : Wire) (hidden : Slice Digest) (map : Slice Std.U32)
    (ys : Slice types.TyEntry) (ns : Slice node.Node) (rs : Slice node.NodeRoots) (buf c : Bytes)
    (a b : Frames) (t : Stack) (fuel : Std.U32) (mask po wo : Bytes) : Prop :=
  OriginalFor p w prof net out.roots.cmr ∧ Admission.Coverage ns mask out.decoded.nodes.val ∧
  ∃ prog wit i, Encoded po out.program_bits prog ∧ Encoded wo out.witness_bits wit ∧
    StrictFor prog wit prof net out.decoded wire hidden map ys ns rs buf ∧ CanonicalFor prof out.decoded wire hidden map rs ∧
    core.num.Usize.wrapping_sub out.decoded.nodes 1#usize = ok i ∧ Slice.index_usize rs i = ok out.roots ∧
    ReplayFor env out.decoded (UScalar.cast .U32 i) ys ns rs buf prog c a b t fuel mask

/-- Both assembly passes load the last row after checking the workspace bound. -/
private theorem checked_root {α : Type} {out : α} {bad : RustM α}
    {n : Std.Usize} {roots : Slice node.NodeRoots} {next : Std.Usize → node.NodeRoots → RustM α}
    (run : (do
      let i ← core.num.Usize.wrapping_sub n 1#usize
      if i ≥ Slice.len roots then bad
      else
        let root ← Slice.index_usize roots i
        next i root) = ok out)
    (fail : bad ≠ ok out) :
    ∃ i root, core.num.Usize.wrapping_sub n 1#usize = ok i ∧
      Slice.index_usize roots i = ok root ∧ next i root = ok out := by
  obtain ⟨i, last, run⟩ := bind_success run
  obtain ⟨_, run⟩ := guard_passed run fail
  obtain ⟨root, lookup, run⟩ := bind_success run
  exact ⟨i, root, last, lookup, run⟩

/-- A digest comparison succeeds exactly when all 256 bits agree. -/
private theorem checked_digest {α : Type} {out : α} {bad next : RustM α} {a b : Digest}
    (run : (do
      let d ← prune.difference a b
      if d != 256#u32 then bad else next) = ok out)
    (fail : bad ≠ ok out) : prune.difference a b = ok 256#u32 ∧ next = ok out := by
  obtain ⟨d, diff, run⟩ := bind_success run
  obtain ⟨same, run⟩ := guard_passed run fail
  simp only [bne_iff_ne, not_not] at same
  exact ⟨same ▸ diff, run⟩

/-- The last assembled row supplies the commitment against which replay is checked. -/
private theorem original_of_decode_assemble
    {p w prof net wire hidden map n u wire₁ hidden₁ map₁ vs ws tr ys ms ns rs buf
      sz vs₁ ws₁ tr₁ map₂ ys₁ ms₁ ns₁ rs₁ buf₁ i root}
    (decode : prune.decode p prof net wire hidden map = ok (.Ok (n, u), wire₁, hidden₁, map₁))
    (assemble : infer.assemble wire₁ n hidden₁ p w .Redeem net vs ws tr map₁ ys ms ns rs buf =
      ok (.Ok sz, vs₁, ws₁, tr₁, map₂, ys₁, ms₁, ns₁, rs₁, buf₁))
    (last : core.num.Usize.wrapping_sub sz.nodes 1#usize = ok i)
    (lookup : Slice.index_usize rs₁ i = ok root) : OriginalFor p w prof net root.cmr :=
  ⟨wire, hidden, map, n, u, wire₁, hidden₁, map₁, vs, ws, tr, ys, ms, ns, rs, buf,
    sz, vs₁, ws₁, tr₁, map₂, ys₁, ms₁, ns₁, rs₁, buf₁, i, root, decode, assemble, last, lookup, rfl⟩

/-- After rebuilding, the program and witness are both truncated to their
encoded lengths. Only those two prefixes are passed to the strict decoder. -/
private theorem encoded_of_rebuild {α : Type} {out : α} {po wo : Bytes} {pb wb : Std.U64}
    {badProgram badWitness : RustM α} {check : Bytes → Bytes → RustM α}
    (run : (do
      let p ← prune.bytes pb
      let w ← prune.bytes wb
      if p > Slice.len po then badProgram
      else if w > Slice.len wo then badWitness
      else
        let prog ← core.Slice.Insts.CoreOpsIndexIndex.index
          (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8) po { «end» := p }
        let wit ← core.Slice.Insts.CoreOpsIndexIndex.index
          (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8) wo { «end» := w }
        check prog wit) = ok out)
    (hp : badProgram ≠ ok out) (hw : badWitness ≠ ok out) :
    ∃ prog wit, Encoded po pb prog ∧ Encoded wo wb wit ∧ check prog wit = ok out := by
  obtain ⟨p, ep, run⟩ := bind_success run
  obtain ⟨w, ew, run⟩ := bind_success run
  obtain ⟨_, run⟩ := guard_passed run hp
  obtain ⟨_, run⟩ := guard_passed run hw
  obtain ⟨prog, sp, run⟩ := bind_success run
  obtain ⟨wit, sw, run⟩ := bind_success run
  exact ⟨prog, wit, ⟨p, ep, sp⟩, ⟨w, ew, sw⟩, run⟩

/-- A strict decode checks sharing. The final root comparison, tracked run
and coverage check certify the returned program in the same environment. -/
private theorem strict_replay_of_check
    {prof env net p w cmr po wo pb wb prog wit sz wire hidden map ys ns rs buf i root
      wire₀ hidden₀ vs ws tr m tys tmrs nodes roots pad vs₁ ws₁ tr₁ ms₁
      c₀ a₀ b₀ t₀ fuel mask₀ frame c a b t mask}
    (original : OriginalFor p w prof net cmr)
    (program : Encoded po pb prog) (witness : Encoded wo wb wit)
    (decode : prune.strict prog wit prof net wire₀ hidden₀ vs ws tr m tys tmrs nodes roots pad =
      ok (.Ok sz, wire, hidden, vs₁, ws₁, tr₁, map, ys, ms₁, ns, rs, buf))
    (last : core.num.Usize.wrapping_sub sz.nodes 1#usize = ok i)
    (lookup : Slice.index_usize rs i = ok root)
    (same : prune.difference root.cmr cmr = ok 256#u32)
    (play : prune.run env sz (UScalar.cast .U32 i) ys ns rs buf prog c₀ a₀ b₀ t₀ fuel mask₀ =
      ok (.Ok frame, c, a, b, t, mask))
    (covered : admission.check_coverage ns sz.nodes mask = ok (.Ok ())) :
    Sound prof (machine env) net p w ⟨pb, wb, sz, root⟩ wire hidden map ys ns rs buf c a b t fuel mask po wo := by
  have strict : StrictFor prog wit prof net sz wire hidden map ys ns rs buf :=
    ⟨wire₀, hidden₀, vs, ws, tr, m, tys, tmrs, nodes, roots, pad, vs₁, ws₁, tr₁, ms₁, decode⟩
  have coverage := (Admission.check_coverage_refines ..).mp covered
  rw [← difference_eq same] at original
  exact ⟨original, coverage, prog, wit, i, program, witness, strict, strict.checked, last, lookup, run_replays play⟩

private theorem prune_program_into_sound {prof}
    {p w env net wire hidden vs ws tr map ys ms ns rs buf c a b t fuel mask keys stack retained cmrs fresh po wo}
    {out wire' hidden' vs' ws' tr' map' ys' ms' ns' rs' buf' c' a' b' t' mask' keys' stack' retained' cmrs' fresh' po' wo'}
    (hp : prune.profile env = ok prof)
    (run : prune.prune_program_into p w env net wire hidden vs ws tr map ys ms ns rs buf c a b t fuel
      mask keys stack retained cmrs fresh po wo =
      ok (.Ok out, wire', hidden', vs', ws', tr', map', ys', ms', ns', rs', buf', c', a', b', t', mask', keys', stack',
        retained', cmrs', fresh', po', wo')) :
    Sound prof (machine env) net p w out wire' hidden' map' ys' ns' rs' buf' c' a' b' t' fuel mask' po' wo' := by
  rw [prune.prune_program_into, hp, bind_tc_ok] at run
  ok_bind decode at run
  ok_bind assemble at run
  simp only [slice_len_ok, bind_tc_ok, lift] at run
  obtain ⟨_, _, index, lookup, run⟩ := checked_root run (by intro h; cases h)
  have original := original_of_decode_assemble decode assemble index lookup

  -- Trace the shared program and project its retained witnesses.
  ok_bind shared at run
  obtain ⟨_, rootIndex, run⟩ := bind_success run
  repeat ok_bind _ at run
  obtain ⟨_, size, run⟩ := bind_success run
  ok_guard _ at run
  obtain ⟨_, projected, run⟩ := bind_success run

  -- Rebuild checks the original commitment before the final encoding.
  ok_bind rebuilt at run
  obtain ⟨_, run⟩ := checked_digest run (by intro h; cases h)
  repeat ok_bind _ at run
  ok_guard _ at run
  obtain ⟨_, slice, run⟩ := bind_success run
  ok_bind encoded at run
  obtain ⟨prog, wit, program, witness, run⟩ := encoded_of_rebuild run
    (by intro h; cases h)
    (by intro h; cases h)

  ok_bind strict at run
  obtain ⟨_, _, hi, actual, run⟩ := checked_root run (by intro h; cases h)
  obtain ⟨cmr, run⟩ := checked_digest run (by intro h; cases h)
  obtain ⟨_, run⟩ := checked_digest run (by intro h; cases h)
  ok_bind play at run
  obtain ⟨status, covered, run⟩ := bind_success run
  cases status <;> cases run
  exact strict_replay_of_check original program witness strict hi actual cmr play covered

theorem prune_core_program_into_sound
    {p w lz net wire hidden vs ws tr map ys ms ns rs buf c a b t fuel mask keys stack retained cmrs fresh po wo}
    {out wire' hidden' vs' ws' tr' map' ys' ms' ns' rs' buf' c' a' b' t' mask' keys' stack' retained' cmrs' fresh' po' wo'}
    (run : prune.prune_core_program_into p w lz net wire hidden vs ws tr map ys ms ns rs buf c a b t fuel
      mask keys stack retained cmrs fresh po wo =
      ok (.Ok out, wire', hidden', vs', ws', tr', map', ys', ms', ns', rs', buf', c', a', b', t', mask', keys', stack',
        retained', cmrs', fresh', po', wo')) :
    Original p w lz net out.roots.cmr ∧ Admission.Coverage ns' mask' out.decoded.nodes.val ∧
    ∃ prog wit i, Encoded po' out.program_bits prog ∧ Encoded wo' out.witness_bits wit ∧
      Strict prog wit lz net out.decoded wire' hidden' map' ys' ns' rs' buf' ∧ Canonical out.decoded wire' hidden' map' rs' ∧
      core.num.Usize.wrapping_sub out.decoded.nodes 1#usize = ok i ∧ Slice.index_usize rs' i = ok out.roots ∧
      Replay out.decoded (UScalar.cast .U32 i) ys' ns' rs' buf' prog c' a' b' t' fuel mask' :=
  prune_program_into_sound (env := .Core lz) (prof := .Core lz) rfl run

theorem prune_bitcoin_program_into_sound
    {p w btc wire hidden vs ws tr map ys ms ns rs buf c a b t fuel mask keys stack retained cmrs fresh po wo}
    {out wire' hidden' vs' ws' tr' map' ys' ms' ns' rs' buf' c' a' b' t' mask' keys' stack' retained' cmrs' fresh' po' wo'}
    (run : prune.prune_bitcoin_program_into p w btc wire hidden vs ws tr map ys ms ns rs buf c a b t fuel
      mask keys stack retained cmrs fresh po wo =
      ok (.Ok out, wire', hidden', vs', ws', tr', map', ys', ms', ns', rs', buf', c', a', b', t', mask', keys', stack',
        retained', cmrs', fresh', po', wo')) :
    Sound .Bitcoin (.Bitcoin btc) (Array.to_slice jets.catalog.bitcoin.BITCOIN_JET_CMRS)
      p w out wire' hidden' map' ys' ns' rs' buf' c' a' b' t' fuel mask' po' wo' :=
  prune_program_into_sound (env := .Bitcoin btc) (prof := .Bitcoin) rfl run

theorem prune_elements_program_into_sound
    {p w elm wire hidden vs ws tr map ys ms ns rs buf c a b t fuel mask keys stack retained cmrs fresh po wo}
    {out wire' hidden' vs' ws' tr' map' ys' ms' ns' rs' buf' c' a' b' t' mask' keys' stack' retained' cmrs' fresh' po' wo'}
    (run : prune.prune_elements_program_into p w elm wire hidden vs ws tr map ys ms ns rs buf c a b t fuel
      mask keys stack retained cmrs fresh po wo =
      ok (.Ok out, wire', hidden', vs', ws', tr', map', ys', ms', ns', rs', buf', c', a', b', t', mask', keys', stack',
        retained', cmrs', fresh', po', wo')) :
    Sound .Elements (.Elements elm) (Array.to_slice jets.catalog.elements.ELEMENTS_JET_CMRS)
      p w out wire' hidden' map' ys' ns' rs' buf' c' a' b' t' fuel mask' po' wo' :=
  prune_program_into_sound (env := .Elements elm) (prof := .Elements) rfl run

end SimplicityCore.Verification.Prune
