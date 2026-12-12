import SimplicityCore.Verification.InferIntern

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Types
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-! ### Type arena preservation through the solver -/

section

open Patricia

variable {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len : Std.Usize}
  {tree : Slice infer.Branch} {root : Std.U32} {vars : Slice infer.Var} {work : Slice Std.U32}

attribute [local step] intern_preserves

@[local step] theorem visit_preserves (h : HasTypes tys tmrs len) (x : Std.U32) :
    infer.visit vars tys tmrs len tree root x
      ⦃ fun (_,_,ys,ms,l,_,_) => HasTypes ys ms l ∧ ys.length = tys.length ⦄ := by
  unfold infer.visit
  wire_steps

@[local step] theorem freeze_loop_preserves (h : HasTypes tys tmrs len) (start sp steps : Std.U32) :
    infer.freeze_loop vars work tys tmrs len tree root start sp steps
      ⦃ fun (_,_,_,ys,ms,l,_,_) => HasTypes ys ms l ∧ ys.length = tys.length ⦄ := by
  unfold infer.freeze_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, n) => n.val)
    (inv := fun (_,_,ys,ms,l,_,_,_,_) => HasTypes ys ms l ∧ ys.length = tys.length)
  · rintro ⟨vs,ws,ys,ms,l,tr,rt,k,n⟩ ⟨hw,hcap⟩
    unfold infer.freeze_loop.body
    dsimp only at hw hcap ⊢
    wire_steps
  · exact ⟨h,rfl⟩

@[local step] theorem freeze_preserves (h : HasTypes tys tmrs len) (start : Std.U32) :
    infer.freeze vars work tys tmrs len tree root start
      ⦃ fun (_,_,_,ys,ms,l,_,_) => HasTypes ys ms l ∧ ys.length = tys.length ⦄ := by
  unfold infer.freeze
  wire_steps

@[local step] theorem endpoints_preserve (h : HasTypes tys tmrs len) (endpoints rest : Std.U32) :
    infer.infer_types_for_loop1 vars work tree tys tmrs len root endpoints rest
      ⦃ fun (_,_,_,ys,ms,_,l) => HasTypes ys ms l ∧ ys.length = tys.length ⦄ := by
  unfold infer.infer_types_for_loop1
  apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,_,_,n) => n.val)
    (inv := fun (_,_,_,ys,ms,l,_,_) => HasTypes ys ms l ∧ ys.length = tys.length)
  · rintro ⟨vs,ws,tr,ys,ms,l,rt,n⟩ ⟨hw,hcap⟩
    unfold infer.infer_types_for_loop1.body
    dsimp only at hw hcap ⊢
    wire_steps
  · exact ⟨h,rfl⟩

/-- The solver returns an arena in topological order with exact bit widths
and type Merkle roots. Scratch buffers and the initial type slots are arbitrary. -/
theorem infer_types_refines (profile : codec.Profile) (wire : Slice codec.WireNode) (count : Std.U32) :
    infer.infer_types_for profile wire count vars work tree tys tmrs
      ⦃ fun (res,_,_,_,ys,ms) =>
          match res with
          | .Ok l => HasTypes ys ms l ∧ ys.length = tys.length
          | .Err _ => True ⦄ := by
  have empty : WfTyArena tys tmrs (0#usize).val (fun _ => .unit) :=
    ⟨Nat.zero_le _,Nat.zero_le _,fun i => (Nat.not_lt_zero _ i.isLt).elim⟩
  obtain ⟨res,ys,ms,l,he,hy,_,h⟩ := ty_push_unit_refines _ _ _ _ empty
  unfold infer.infer_types_for
  simp only [he,bind_tc_ok,Std.uncurry]
  cases res with
  | Err _ => wire_steps
  | Ok _ =>
    obtain ⟨_,_,_,_,_,_,hw⟩ := h
    have ht : HasTypes ys ms l := ⟨_,hw⟩
    wire_steps

end

/-! ### The four variable kinds are closed under path compression, union
and constraint generation. This invariant does not constrain marks,
ranks, child indices or the initial contents of the work stack. -/

def Kinds (vs : Slice infer.Var) :=
  ∀ j (h : j < vs.length), (vs.val[j]'h).kind.val ≤ 3

theorem kinds_empty (n : Nat) (h : n ≤ Usize.max) :
    Kinds ⟨List.replicate n infer.EMPTY_VAR,by rwa [List.length_replicate]⟩ := by
  intro j hj
  simp only [List.getElem_replicate,infer.EMPTY_VAR,infer.FREE]
  decide

variable {vs : Slice infer.Var} {ws : Slice Std.U32} {wire : Slice codec.WireNode}
  {k : Std.U32}

@[local step] theorem get_kind (h : Kinds vs) (i : Std.U32) :
    infer.get vs i ⦃ fun v => v.kind.val ≤ 3 ⦄ := by
  simp only [infer.get,lift,bind_tc_ok,slice_len_ok]
  split
  · rename_i hi
    rw [UScalar.lt_equiv,Slice.len_val] at hi
    rw [slice_index_eq vs (show (UScalar.cast .Usize i).val = _ from rfl) hi,WP.spec_ok]
    exact h _ hi
  · rw [WP.spec_ok]; unfold infer.EMPTY_VAR infer.FREE; decide

@[local step] theorem set_kind (h : Kinds vs) (i : Std.U32)
    (v : infer.Var) (hv : v.kind.val ≤ 3) : infer.set vs i v ⦃ Kinds ⦄ := by
  simp only [infer.set,lift,bind_tc_ok,slice_len_ok]
  split
  · rename_i hi
    rw [UScalar.lt_equiv,Slice.len_val] at hi
    rw [slice_update_ok vs _ v hi,WP.spec_ok]
    intro j hj
    rw [Slice.set_length] at hj
    simp only [Slice.set_val_eq,List.getElem_set]
    split <;> first | exact hv | exact h j hj
  · exact (WP.spec_ok _).mpr h

macro "kind_steps" : tactic => `(tactic|
  (wire_steps <;> first | assumption | (simp only [global_simps, infer.EMPTY_VAR] <;> decide)))

@[local step] theorem init_kind (h : Kinds vs) (i a b : Std.U32) (hk : k.val ≤ 3) :
    infer.init vs i k a b ⦃ Kinds ⦄ := by
  unfold infer.init; kind_steps

@[local step] theorem find_loop_kind (h : Kinds vs) (x levels : Std.U32) :
    infer.find_loop vs x levels ⦃ fun p => Kinds p.2 ⦄ := by
  unfold infer.find_loop
  apply loop.spec_decr_nat (measure := fun (_,_,n) => n.val) (inv := fun p => Kinds p.1)
  · rintro ⟨vars,x,n⟩ hv
    unfold infer.find_loop.body
    dsimp only at hv ⊢
    kind_steps
  · exact h

@[local step] theorem find_kind (h : Kinds vs) (x : Std.U32) :
    infer.find vs x ⦃ fun p => Kinds p.2 ⦄ := by
  unfold infer.find; exact find_loop_kind h x _

@[local step] theorem alias_kind (h : Kinds vs) (i p : Std.U32) :
    infer.alias vs i p ⦃ Kinds ⦄ := by
  unfold infer.alias; kind_steps

@[local step] theorem shape_kind (h : Kinds vs) (i : Std.U32) (sh : jets.catalog.TyShape) :
    infer.seed_shape vs i sh ⦃ Kinds ⦄ := by
  induction sh <;> unfold infer.seed_shape <;> kind_steps

local macro "seed_kinds " nm:ident " => " fn:ident bd:ident : command =>
  `(@[local step] private theorem $nm {xs : Slice infer.Var} (h : Kinds xs) (n : Std.U32) :
      $fn xs n ⦃ Kinds ⦄ := by
    unfold $fn
    apply loop.spec_decr_nat (measure := fun (_,k) => k.val) (inv := fun p => Kinds p.1)
    · rintro ⟨vars,k⟩ hv
      unfold $bd
      dsimp only at hv ⊢
      kind_steps
    · exact h)

seed_kinds seed0_kind => infer.seed_loop0 infer.seed_loop0.body
seed_kinds seed1_kind => infer.seed_loop1 infer.seed_loop1.body
seed_kinds seed2_kind => infer.seed_loop2 infer.seed_loop2.body

@[local step] theorem seed_kind (h : Kinds vs) : infer.seed vs ⦃ Kinds ⦄ := by
  unfold infer.seed; kind_steps

@[local step] private theorem link_kind (h : Kinds vs) (a b : infer.Var)
    (ha : a.kind.val ≤ 3) (hb : b.kind.val ≤ 3) : infer.link vs a b ⦃ Kinds ⦄ := by
  unfold infer.link; kind_steps

@[local step] private theorem merge_kind (h : Kinds vs) (x y b : Std.U32) (hk : k.val ≤ 3) :
    infer.merge vs x y k b ⦃ fun p => Kinds p.2 ⦄ := by
  unfold infer.merge; kind_steps

@[local step] private theorem equation_loop_kind (h : Kinds vs) (x y b steps sp : Std.U32)
    (hk : k.val ≤ 3) :
    infer.equation_loop vs ws x y k b steps sp ⦃ fun p => Kinds p.2.1 ⦄ := by
  unfold infer.equation_loop
  apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,n,_) => n.val)
    (inv := fun (vs,_,_,_,k,_,_) => Kinds vs ∧ k.val ≤ 3)
  · rintro ⟨vars,w,x,y,k,n,sp⟩ ⟨hv,hh⟩
    unfold infer.equation_loop.body
    dsimp only at hv hh ⊢
    wire_steps
    all_goals try casesm core.option.Option _ <;> wire_steps
    all_goals exact ⟨by assumption,by unfold infer.FREE; decide,by omega⟩
  · exact ⟨h,hk⟩

@[local step] private theorem equation_kind (h : Kinds vs) (x y b : Std.U32) (hk : k.val ≤ 3) :
    infer.equation vs ws x y k b ⦃ fun p => Kinds p.2.1 ⦄ := by
  unfold infer.equation; wire_steps

@[local step] private theorem bind_shape_kind (h : Kinds vs) (dst tmp : Std.U32) (shape : Std.U16) :
    infer.bind_shape vs dst tmp shape ⦃ Kinds ⦄ := by
  rcases shape with ⟨shape⟩
  unfold infer.bind_shape; kind_steps

@[local step] private theorem constrain_kind (profile : codec.Profile) (h : Kinds vs) (i : Std.U32) (n : codec.WireNode) :
    infer.constrain profile vs ws wire i n ⦃ fun p => Kinds p.2.1 ⦄ := by
  unfold infer.constrain; kind_steps

@[local step] theorem constraints_kind (profile : codec.Profile) (h : Kinds vs) (count left : Std.U32) :
    infer.infer_types_for_loop0 profile wire count vs ws left ⦃ fun p => Kinds p.1 ⦄ := by
  unfold infer.infer_types_for_loop0
  apply loop.spec_decr_nat (measure := fun (_,_,n) => n.val) (inv := fun p => Kinds p.1)
  · rintro ⟨vars,w,n⟩ hv
    unfold infer.infer_types_for_loop0.body
    dsimp only at hv ⊢
    kind_steps
  · exact h

open Patricia

variable {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len : Std.Usize}
  {tree : Slice infer.Branch} {root : Std.U32} {vars : Slice infer.Var} {work : Slice Std.U32}

@[local step] private theorem intern_step (h : Canon tys tmrs len tree root)
    (k a b : Std.U32) (hk : k.val ≤ 3) (hf : k ≠ infer.FREE) (hu : k ≠ types.TY_UNIT) :
    infer.intern tys tmrs len tree root k a b
      ⦃ fun (res,ys,ms,l,tr,rt) => match res with
        | .Ok _ => Canon ys ms l tr rt
        | .Err _ => True ⦄ := by
  have hb : Key.Binary ⟨k,a,b⟩ := by
    have h0 : k.val ≠ 0 := fun he => hu (UScalar.eq_of_val_eq (by unfold types.TY_UNIT; exact he))
    have h3 : k.val ≠ 3 := fun he => hf (UScalar.eq_of_val_eq (by unfold infer.FREE; exact he))
    unfold Key.Binary types.TY_SUM types.TY_PROD
    rcases show k.val = 1 ∨ k.val = 2 by omega with h1|h2
    · exact .inl (UScalar.eq_of_val_eq h1)
    · exact .inr (UScalar.eq_of_val_eq h2)
  obtain ⟨⟨res,_,_,_,_,_⟩,he,_⟩ := WP.spec_imp_exists (intern_total tys tmrs len tree root k a b)
  rw [he,WP.spec_ok]
  cases res with
  | Err _ => trivial
  | Ok _ => exact intern_canonical h hb he

@[local step] private theorem visit_canon (hv : Kinds vars) (h : Canon tys tmrs len tree root)
    (x : Std.U32) :
    infer.visit vars tys tmrs len tree root x
      ⦃ fun (res,vs,ys,ms,l,tr,rt) => match res with
        | .Ok _ => Kinds vs ∧ Canon ys ms l tr rt
        | .Err _ => True ⦄ := by
  unfold infer.visit
  wire_steps

@[local step] private theorem freeze_loop_canon (hv : Kinds vars) (h : Canon tys tmrs len tree root)
    (start sp steps : Std.U32) :
    infer.freeze_loop vars work tys tmrs len tree root start sp steps
      ⦃ fun (res,vs,_,ys,ms,l,tr,rt) => match res with
        | .Ok _ => Kinds vs ∧ Canon ys ms l tr rt
        | .Err _ => True ⦄ := by
  unfold infer.freeze_loop
  apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,_,_,_,n) => n.val)
    (inv := fun (vs,_,ys,ms,l,tr,rt,_,_) => Kinds vs ∧ Canon ys ms l tr rt)
  · rintro ⟨vs,ws,ys,ms,l,tr,rt,k,n⟩ ⟨hv,h⟩
    unfold infer.freeze_loop.body
    dsimp only at hv h ⊢
    wire_steps
  · exact ⟨hv,h⟩

@[local step] private theorem freeze_canon (hv : Kinds vars) (h : Canon tys tmrs len tree root)
    (start : Std.U32) :
    infer.freeze vars work tys tmrs len tree root start
      ⦃ fun (res,vs,_,ys,ms,l,tr,rt) => match res with
        | .Ok _ => Kinds vs ∧ Canon ys ms l tr rt
        | .Err _ => True ⦄ := by
  unfold infer.freeze
  wire_steps

@[local step] private theorem endpoints_canon (hv : Kinds vars) (h : Canon tys tmrs len tree root)
    (endpoints rest : Std.U32) :
    infer.infer_types_for_loop1 vars work tree tys tmrs len root endpoints rest
      ⦃ fun (_,_,_,ys,ms,res,l) => match res with
        | .Ok _ => ∃ τ, WfTyArena ys ms l.val τ ∧ (l.val ≤ 2^31 → Function.Injective τ)
        | .Err _ => True ⦄ := by
  unfold infer.infer_types_for_loop1
  apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,_,_,n) => n.val)
    (inv := fun (vs,_,tr,ys,ms,l,rt,_) => Kinds vs ∧ Canon ys ms l tr rt)
  · rintro ⟨vs,ws,tr,ys,ms,l,rt,n⟩ ⟨hv,h⟩
    unfold infer.infer_types_for_loop1.body
    dsimp only at hv h ⊢
    wire_steps
    obtain ⟨τ,hw⟩ := h.1
    exact ⟨τ,hw,fun hs => tyDenote_injective hw ((h.2 hs).canonical hw hs)⟩
  · exact ⟨hv,h⟩

/-- Successful inference from initialized variables returns a topological
arena. For lengths representable by the Patricia leaf format each semantic
type has a unique index. -/
theorem infer_types_canonical (profile : codec.Profile) (hv : Kinds vars) (wire : Slice codec.WireNode) (count : Std.U32) :
    infer.infer_types_for profile wire count vars work tree tys tmrs
      ⦃ fun (res,_,_,_,ys,ms) => match res with
        | .Ok l => ∃ τ, WfTyArena ys ms l.val τ ∧ (l.val ≤ 2^31 → Function.Injective τ)
        | .Err _ => True ⦄ := by
  have empty : WfTyArena tys tmrs (0#usize).val (fun _ => .unit) :=
    ⟨Nat.zero_le _,Nat.zero_le _,fun i => (Nat.not_lt_zero _ i.isLt).elim⟩
  obtain ⟨res,ys,ms,l,he,_,_,h⟩ := ty_push_unit_refines _ _ _ _ empty
  unfold infer.infer_types_for
  simp only [he,bind_tc_ok,Std.uncurry,marker_eq]
  cases res with
  | Err _ => wire_steps
  | Ok _ =>
    obtain ⟨hl,_,_,_,_,_,hw⟩ := h
    have ht : Canon ys ms l tree marker :=
      ⟨⟨_,hw⟩,fun _ => by rw [show l.val = 1 from hl]; exact Index.unit ..⟩
    wire_steps

/-- The type and root conclusions hold even for arbitrary scratch contents.
The extra uniqueness conclusion uses only the two representation invariants. -/
theorem infer_types_sound (profile : codec.Profile) (wire : Slice codec.WireNode) (count : Std.U32) :
    infer.infer_types_for profile wire count vars work tree tys tmrs
      ⦃ fun (res,_,_,_,ys,ms) => match res with
        | .Ok l => ∃ τ, WfTyArena ys ms l.val τ ∧
            (Kinds vars → tys.length ≤ 2^31 ∨ l.val ≤ 2^31 → Function.Injective τ)
        | .Err _ => True ⦄ := by
  obtain ⟨⟨res,_,_,_,_,_⟩,he,ht⟩ := WP.spec_imp_exists
    (infer_types_refines profile (vars := vars) (tys := tys) (tmrs := tmrs) (work := work) (tree := tree) wire count)
  rw [he,WP.spec_ok]
  cases res with
  | Err _ => trivial
  | Ok l =>
    obtain ⟨⟨τ,wf⟩,hy⟩ := ht
    by_cases hv : Kinds vars
    · have hh := infer_types_canonical profile (tys := tys) (tmrs := tmrs) (work := work) (tree := tree) hv wire count
      rw [he,WP.spec_ok] at hh
      obtain ⟨τ',wf',inj⟩ := hh
      exact ⟨τ',wf',fun _ hs => inj (hs.elim (fun h => wf'.len_le_tys.trans (hy.le.trans h)) id)⟩
    · exact ⟨τ,wf,fun h => (hv h).elim⟩

end SimplicityCore.Verification.Infer
