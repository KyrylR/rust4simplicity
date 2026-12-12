import SimplicityCore.Verification.WireSharing
import SimplicityCore.Verification.TrackedBitMachine
import SimplicityCore.Verification.AdmissionFold
import SimplicityCore.Verification.CodecEncode
import SimplicityCore.Verification.InferBuild

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification
open simplicity_core

namespace SimplicityCore.Verification.Prune

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

open Sha256 BitMachine

private theorem split_lt (x : Std.U32) (d : Std.U8) (h : x.val < 32)
    {k : Std.U32} (run : (do
      let p ← core.num.U32.wrapping_mul x 8#u32
      let n ← codec.log2 (UScalar.cast .U32 d)
      core.num.U32.wrapping_add p (n ^^^ 7#u32)) = ok k) :
    k.val < 256 := by
  have hd : (UScalar.cast .U32 d).val < 256 := by rw [U8.cast_U32_val_eq]; exact d.hBounds
  have hlog : (UScalar.cast .U32 d).val.log2 < 8 := by
    by_cases he : (UScalar.cast .U32 d).val = 0
    · simp [he]
    exact (Nat.log2_lt he).2 hd
  have hx : ∀ i : Fin 8, (u32 i.val ^^^ 7#u32).val < 8 := by decide +kernel
  have hy := hx ⟨_,hlog⟩
  rw [show core.num.U32.wrapping_mul x 8#u32 = ok ⟨x.bv * (8#u32).bv⟩ from rfl,
    bind_tc_ok,log2_refines,bind_tc_ok,u32_wrap_add] at run
  cases run
  rw [Admission.wrap_val, Simplicity.Admission.wrap]
  change ((x.bv * (8#u32).bv).toNat + _) % 2^32 < 256
  rw [BitVec.toNat_mul,UScalar.bv_toNat,UScalar.bv_toNat]
  dsimp only at hy
  change ((x.val * 8) % 2^32 + _) % 2^32 < 256
  omega

private theorem suffix {a b : Digest} (n : Std.U32) (hn : n.val ≤ 32)
    (run : prune.difference_loop a b n = ok 256#u32) :
    ∀ j (hj : j < 32), 32 - n.val ≤ j →
      a.val[j]'(by rw [a.property]; exact hj) = b.val[j]'(by rw [b.property]; exact hj) := by
  induction n using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf with
  | h n ih =>
    intro j hj lo
    have pos : n > 0#u32 := by change 0 < n.val; omega
    obtain ⟨k,hk,vk⟩ := u32_sub_ok (x := n) (y := 1#u32) pos
    change k.val = n.val - 1 at vk
    let x := u32 ((31#u32).val-k.val)
    have vx : x.val = 32-n.val := by
      change (u32 (31-k.val)).val = _
      rw [val32 (by omega)]; omega
    have hx : x.val < 32 := by omega
    let i := UScalar.cast .Usize x
    have vi : i.val = x.val := U32.cast_Usize_val_eq _
    have hi : i.val < (32#usize).val := by change i.val < 32; omega
    rw [prune.difference_loop,loop.eq_1] at run
    simp only [prune.difference_loop.body.eq_def a b n,pos,↓reduceIte,hk,bind_tc_ok,
      sub32 (show k.val ≤ (31#u32).val by change k.val ≤ 31; omega),lift] at run
    rw [and31 hx,array_index_eq a i hi,bind_tc_ok,array_index_eq b i hi,bind_tc_ok] at run
    let d := a.val[i.val]'(by rw [a.property]; exact hi) ^^^ b.val[i.val]'(by rw [b.property]; exact hi)
    by_cases hd : d != 0#u8
    · rw [if_pos hd] at run
      simp only [show core.num.U32.wrapping_mul x 8#u32 = ok ⟨x.bv * (8#u32).bv⟩ from rfl,
        bind_tc_ok,log2_refines,u32_wrap_add] at run
      have bound := split_lt x d hx (k := 256#u32) (by
        rw [show core.num.U32.wrapping_mul x 8#u32 = ok ⟨x.bv * (8#u32).bv⟩ from rfl,
          bind_tc_ok,log2_refines,bind_tc_ok,u32_wrap_add]
        exact run)
      exact False.elim (Nat.lt_irrefl 256 bound)
    rw [if_neg hd] at run
    by_cases eq : j = i.val
    · subst j
      simp only [d,bne_iff_ne,not_not,u8_eq_iff] at hd
      apply (u8_eq_iff _ _).2
      exact BitVec.xor_eq_zero_iff.mp hd
    exact ih k (show k.val < n.val by omega) (by omega) run j hj (by omega)

theorem difference_eq {a b : Digest} (h : prune.difference a b = ok 256#u32) : a = b := by
  apply Subtype.ext
  apply List.ext_getElem
  · rw [a.property,b.property]
  intro j hj _
  rw [a.property] at hj
  exact suffix 32#u32 (by decide) h j hj (Nat.zero_le _)

private theorem cleared (m : Bytes) : prune.fill m 0#u8
    ⦃ fun out => ∀ i (hi : i < out.length), out.val[i] = 0#u8 ⦄ := by
  rw [prune.fill,slice_len_ok,bind_tc_ok,prune.fill_loop]
  apply loop.spec_decr_nat (measure := fun (_,n) => n.val)
    (inv := fun (s,n) => n.val ≤ s.length ∧ ∀ i (hi : i < s.length), n.val ≤ i → s.val[i] = 0#u8)
  · rintro ⟨s,n⟩ ⟨le,prev⟩
    unfold prune.fill_loop.body
    dsimp only
    split
    · rename_i hn
      change 0 < n.val at hn
      obtain ⟨k,hk,vk,_⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := n) (y := 1#usize) hn)
      change k.val = n.val-1 at vk
      have lt : k.val < s.length := by omega
      simp only [hk,bind_tc_ok,slice_len_ok,UScalar.lt_equiv,Slice.len_val,lt,↓reduceIte,
        slice_update_ok s k _ lt,WP.spec_ok]
      refine ⟨⟨by rw [Slice.set_length]; omega,?_⟩,by omega⟩
      intro i h l
      simp only [Slice.set_val_eq]
      by_cases e : k.val = i
      · subst i; simp
      · rw [List.getElem_set_ne e]; exact prev i (by rwa [Slice.set_length] at h) (by omega)
    · rename_i hz
      exact (WP.spec_ok _).mpr (fun i hi => prev i hi ((Nat.le_of_not_gt hz).trans (Nat.zero_le _)))
  · exact ⟨by rw [Slice.len_val],fun i hi h => False.elim (by rw [Slice.len_val] at h; omega)⟩

def Replay (size : infer.Lengths) (idx : Std.U32) (ty : Slice types.TyEntry)
    (ns : Slice node.Node) (roots : Slice node.NodeRoots) (buf program c : Bytes)
    (a b : Frames) (t : Stack) (fuel : Std.U32) (m : Bytes) :=
  ∃ c₀ a₀ b₀ t₀ f m₀,
    bit_machine.exec_into ty size.types ns roots size.nodes idx buf program c₀ a₀ b₀ t₀ fuel =
      ok (.Ok f,c,a,b,t) ∧
    (∀ i (hi : i < m₀.length), m₀.val[i] = 0#u8) ∧
    Executed .Core ty size.types ns roots size.nodes buf program idx c₀ a₀ b₀ t₀ fuel m₀ m

theorem run_replays {size idx ty ns roots buf program c₀ a₀ b₀ t₀ fuel m₀ c a b t m}
    (run : prune.run size idx ty ns roots buf program c₀ a₀ b₀ t₀ fuel m₀ =
      ok (.Ok (),c,a,b,t,m)) : Replay size idx ty ns roots buf program c a b t fuel m := by
  obtain ⟨mask,hm,zero⟩ := WP.spec_imp_exists (cleared m₀)
  rw [prune.run,hm,bind_tc_ok] at run
  obtain ⟨⟨r,_,_,_,_,_⟩,he,run⟩ := bind_success run
  cases r with
  | Err _ => cases run
  | Ok f =>
    cases run
    have cap : size.nodes.val ≤ mask.length := by
      by_contra h
      have bad : size.nodes > Slice.len mask := by rwa [gt_iff_lt,UScalar.lt_equiv,Slice.len_val,← not_le]
      simp only [bit_machine.exec_into_tracked,bit_machine.run_tracked,slice_len_ok,lift,bind_tc_ok,bad,↓reduceIte] at he
      split_ifs at he <;> cases he
    obtain ⟨eq,tr⟩ := exec_into_tracked_erases _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap he
    exact ⟨_,_,_,_,_,_,eq,zero,tr f rfl⟩

/-- The original commitment is selected before representative selection
or witness projection modifies any live node. -/
def Original (p w : Bytes) (lz : Bool) (net : Slice Digest) (cmr : Digest) : Prop :=
  ∃ wire hidden map n u wire₁ hidden₁ map₁ vs ws tr ys ms ns rs buf
      sz vs₁ ws₁ tr₁ map₂ ys₁ ms₁ ns₁ rs₁ buf₁ i original,
    infer.decode_for_assembly p .Redeem lz net wire hidden map =
      ok (.Ok (n,u),wire₁,hidden₁,map₁) ∧
    infer.assemble wire₁ n hidden₁ p w .Redeem net vs ws tr map₁ ys ms ns rs buf =
      ok (.Ok sz,vs₁,ws₁,tr₁,map₂,ys₁,ms₁,ns₁,rs₁,buf₁) ∧
    core.num.Usize.wrapping_sub sz.nodes 1#usize = ok i ∧
    Slice.index_usize rs₁ i = ok original ∧ original.cmr = cmr

def Encoded (data : Bytes) (bits : Std.U64) (p : Bytes) : Prop :=
  ∃ size, prune.bytes bits = ok size ∧
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8)
      data { «end» := size } = ok p

def Strict (p w : Bytes) (lz : Bool) (net : Slice Digest) (sz : infer.Lengths)
    (wire : Wire) (hidden : Slice Digest) (map : Slice Std.U32)
    (ys : Slice types.TyEntry) (ns : Slice node.Node) (rs : Slice node.NodeRoots)
    (buf : Bytes) : Prop :=
  ∃ wire₀ hidden₀ vs ws tr m tys tmrs nodes roots pad vs₁ ws₁ tr₁ ms₁,
    infer.decode_and_build_arena p w .Redeem lz net wire₀ hidden₀ vs ws tr m tys tmrs nodes roots pad =
      ok (.Ok sz,wire,hidden,vs₁,ws₁,tr₁,map,ys,ms₁,ns,rs,buf)

def Canonical (sz : infer.Lengths) (wire : Wire) (hidden : Slice Digest)
    (map : Slice Std.U32) (rs : Slice node.NodeRoots) :=
  Simplicity.Codec.ValidWireDag (records wire sz.wire.val) ∧
    ∃ ids : Fin sz.wire.val → Simplicity.Admission.Identity,
      Radix.Identities wire hidden map rs ids ∧ Simplicity.Admission.MaximalSharing ids

private theorem wire_count {p w net wire n hidden vs ws tr m tys tmrs nodes roots pad
    sz vs₁ ws₁ tr₁ map ys ms₁ ns rs buf}
    (h : infer.assemble wire n hidden p w .Redeem net vs ws tr m tys tmrs nodes roots pad =
      ok (.Ok sz,vs₁,ws₁,tr₁,map,ys,ms₁,ns,rs,buf)) : sz.wire = n := by
  unfold infer.assemble at h
  obtain ⟨b,_,h⟩ := bind_success h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  case false => cases h
  case true =>
    obtain ⟨_,_,h⟩ := bind_success h
    obtain ⟨_,_,h⟩ := bind_success h
    obtain ⟨⟨r,_,_,_,_,_⟩,_,h⟩ := bind_success h
    cases r
    case Err => cases h
    repeat' first
      | solve | cases h; rfl
      | solve | cases h
      | (obtain ⟨⟨_,_,_,_,_,_,_,_,status⟩,_,h⟩ := bind_success h; cases status)
      | (obtain ⟨r,_,h⟩ := bind_success h; casesm core.result.Result _ _)
      | obtain ⟨_,_,h⟩ := bind_success h
      | split at h

theorem Strict.checked {p w lz net sz wire hidden map ys ns rs buf}
    (h : Strict p w lz net sz wire hidden map ys ns rs buf) :
    Canonical sz wire hidden map rs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,run⟩ := h
  unfold infer.decode_and_build_arena at run
  obtain ⟨⟨res,_,_,_⟩,hd,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok pair =>
    obtain ⟨n,u⟩ := pair
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,hb,run⟩ := bind_success run
    cases run
    have valid : Simplicity.Codec.ValidWireDag (records wire n.val) := by
      unfold infer.decode_for_assembly at hd
      split at hd
      · exact (decode_wire_dag_sound hd).1
      obtain ⟨b,_,hd⟩ := bind_success hd
      cases b
      · cases hd
      exact (decode_wire_dag_sound hd).1
    unfold infer.infer_and_build_arena at hb
    obtain ⟨⟨res,_,_,_,_,_,_,_,_,_⟩,ha,hb⟩ := bind_success hb
    cases res with
    | Err _ => cases hb
    | Ok _ =>
      simp only [Std.uncurry,slice_len_ok,bind_tc_ok] at hb
      split at hb
      · cases hb
      obtain ⟨⟨⟨_,_⟩,_⟩,_,hb⟩ := bind_success hb
      obtain ⟨⟨res,_,_⟩,hs,hb⟩ := bind_success hb
      cases res <;> cases hb
      obtain ⟨ids,p,q,_⟩ := Radix.check_wire_sharing_refines hs (by simp)
      unfold Canonical; rw [wire_count ha]
      exact ⟨valid,ids,p,q rfl⟩

theorem guard_passed {α : Type} {c : Prop} [Decidable c] {x y z : α}
    (h : (if c then x else y) = z) (ne : x ≠ z) : ¬ c ∧ y = z := by
  split at h
  · exact (ne h).elim
  · exact ⟨by assumption,h⟩

theorem prune_core_program_into_sound {p w lz net wire hidden vs ws tr map ys ms ns rs buf
    c a b t fuel mask keys stack retained cmrs fresh po wo}
    {out wire' hidden' vs' ws' tr' map' ys' ms' ns' rs' buf'
     c' a' b' t' mask' keys' stack' retained' cmrs' fresh' po' wo'}
    (run : prune.prune_core_program_into p w lz net wire hidden vs ws tr map ys ms ns rs buf
      c a b t fuel mask keys stack retained cmrs fresh po wo =
      ok (.Ok out,wire',hidden',vs',ws',tr',map',ys',ms',ns',rs',buf',
        c',a',b',t',mask',keys',stack',retained',cmrs',fresh',po',wo')) :
    Original p w lz net out.roots.cmr ∧
    Admission.Coverage ns' mask' out.decoded.nodes.val ∧
    ∃ prog wit i, Encoded po' out.program_bits prog ∧ Encoded wo' out.witness_bits wit ∧
      Strict prog wit lz net out.decoded wire' hidden' map' ys' ns' rs' buf' ∧
      Canonical out.decoded wire' hidden' map' rs' ∧
      core.num.Usize.wrapping_sub out.decoded.nodes 1#usize = ok i ∧
      Slice.index_usize rs' i = ok out.roots ∧
      Replay out.decoded (UScalar.cast .U32 i) ys' ns' rs' buf' prog c' a' b' t' fuel mask' := by
  unfold prune.prune_core_program_into at run
  obtain ⟨⟨res,_,_,_⟩,hd,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok pair =>
    obtain ⟨n,u⟩ := pair
    obtain ⟨⟨res,_,_,_,_,_,_,_,_,_⟩,ha,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok sz =>
      obtain ⟨last,hl,run⟩ := bind_success run
      simp only [slice_len_ok,bind_tc_ok,lift] at run
      obtain ⟨_,run⟩ := guard_passed run (by intro h; cases h)
      obtain ⟨old,ho,run⟩ := bind_success run
      obtain ⟨⟨r,_,_,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨_,_,run⟩ := bind_success run
      obtain ⟨⟨r,_,_,_,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨⟨r,_,_,_,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨⟨r,_,_,_,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨⟨r,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨_,_,run⟩ := bind_success run
      obtain ⟨_,run⟩ := guard_passed run (by intro h; cases h)
      obtain ⟨_,_,run⟩ := bind_success run
      obtain ⟨⟨r,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨_,_,run⟩ := bind_success run
      obtain ⟨_,run⟩ := guard_passed run (by intro h; cases h)
      obtain ⟨⟨r,_,_,_,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨⟨r,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      dsimp only [Std.uncurry] at run
      obtain ⟨_,run⟩ := guard_passed run (by intro h; cases h)
      obtain ⟨_,_,run⟩ := bind_success run
      obtain ⟨⟨r,_,_⟩,_,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨_,ep,run⟩ := bind_success run
      obtain ⟨_,ew,run⟩ := bind_success run
      obtain ⟨_,run⟩ := guard_passed run (by intro h; cases h)
      obtain ⟨_,run⟩ := guard_passed run (by intro h; cases h)
      obtain ⟨_,sp,run⟩ := bind_success run
      obtain ⟨_,sw,run⟩ := bind_success run
      obtain ⟨⟨r,_,_,_,_,_,_,_,_,_,_,_⟩,dec,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨_,hi,run⟩ := bind_success run
      obtain ⟨_,run⟩ := guard_passed run (by intro h; cases h)
      obtain ⟨_,actual,run⟩ := bind_success run
      obtain ⟨_,diff,run⟩ := bind_success run
      obtain ⟨eq,run⟩ := guard_passed run (by intro h; cases h)
      simp only [bne_iff_ne,not_not] at eq
      rw [eq] at diff
      obtain ⟨_,_,run⟩ := bind_success run
      obtain ⟨_,run⟩ := guard_passed run (by intro h; cases h)
      obtain ⟨⟨r,_,_,_,_,_⟩,play,run⟩ := bind_success run
      cases r
      case Err => cases run
      obtain ⟨r,cov,run⟩ := bind_success run
      cases r <;> cases run
      have strict : Strict _ _ lz net _ _ _ _ _ _ _ _ :=
        ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dec⟩
      refine ⟨?_,(Admission.check_coverage_refines ..).mp cov,_,_,_,
        ⟨_,ep,sp⟩,⟨_,ew,sw⟩,strict,strict.checked,hi,actual,run_replays play⟩
      · exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hd,ha,hl,ho,
          (difference_eq diff).symm⟩

end SimplicityCore.Verification.Prune
