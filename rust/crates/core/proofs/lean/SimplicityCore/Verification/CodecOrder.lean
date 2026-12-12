/- The packed DFS stack is a continuation for first-visit postorder. -/
import SimplicityCore.Verification.CodecDecode

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Jets
open Simplicity.Codec
open simplicity_core

namespace SimplicityCore.Verification.Codec

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private abbrev Stack := Slice Std.U32
private def Ordered (l : List WireNode) := Postorder l 0 [l.length-1] l.length
private def frame (i e : Nat) := u32 (4*i+e)

private inductive Walk (l : List WireNode) (s : Stack) : Nat → Nat → Prop where
  | done : Ordered l → Walk l s 0 l.length
  | push {k i e next : Nat} {n : WireNode} :
      i + k < l.length → e ≤ 2 → l[i]? = some n →
      s.val[k]? = some (frame i e) →
      (Postorder l next (n.children.drop e) i → Walk l s k (i+1)) →
      Walk l s (k+1) next

variable {l : List WireNode} {s s' : Stack} {k i e next : Nat} {n : WireNode}
  {w : Wire} {count steps : Std.U32}

private theorem Walk.set (h : Walk l s k next) (j : Std.Usize) (x : Std.U32) (hj : k ≤ j.val) :
    Walk l (s.set j x) k next := by
  induction h with
  | done h => exact .done h
  | push hi he hn hs _ ih =>
    exact .push hi he hn (by rw [Slice.set_val_eq,List.getElem?_set_ne (by omega),hs])
      (fun post => ih post (by omega))

private theorem save {idx : Std.Usize} {v : Std.U32} (hi : idx.val = k) (hs : k < s.length) :
    (s.set idx v).val[k]? = some v := by
  rw [Slice.set_val_eq,hi,List.getElem?_set_self hs]

private theorem frame_shift {x : Std.U32} (h : x.val = i) :
    (x <<< 2#u32) = ok (frame i 0) := by
  rw [shl32 _ _ (by decide)]
  subst i
  congr 1
  apply UScalar.eq_of_val_eq
  change (x.bv <<< 2).toNat = (BitVec.ofNat 32 (4*x.val+0)).toNat
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,UScalar.bv_toNat]
  simp only [Nat.add_zero,show 2^2 = 4 by rfl,mul_comm]

private theorem unpack_frame (hi : i < 8000000) (he : e ≤ 2) :
    (frame i e >>> 2#u32) = ok (u32 i) ∧ frame i e &&& 3#u32 = u32 e ∧
    core.num.U32.wrapping_add (frame i e) 1#u32 = ok (frame i (e+1)) := by
  have hf : (frame i e).val = 4*i+e := val32 (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [shr32 (by decide),hf,Nat.shiftRight_eq_div_pow]
    congr 2
    change (4*i+e)/4 = i; omega
  · apply eq32
    rw [UScalar.val_and,hf]
    change (4*i+e) &&& (2^2 - 1) = e
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [inc32,hf]; rfl

private theorem stack_index {v : Std.U32} (hs : s.val[k]? = some v) (hk : k < 2^32) :
    let j := UScalar.cast .Usize (u32 k)
    k < s.length ∧ j.val = k ∧ ¬ j ≥ Slice.len s ∧ Slice.index_usize s j = ok v := by
  obtain ⟨h,he⟩ := List.getElem?_eq_some_iff.mp hs
  have hv := (U32.cast_Usize_val_eq (u32 k)).trans (val32 hk)
  refine ⟨h,hv,?_,(slice_index_eq s hv h).trans (congrArg ok he)⟩
  rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,hv]
  exact Nat.not_le.mpr h

private abbrev Action := ControlFlow (Stack × Std.U32 × Std.U32 × Std.U32)
  (core.result.Result Unit codec.CodecError × Stack)

private def stepPost (l : List WireNode) (steps : Std.U32) : Action → Prop
  | .cont (s,sp,c,fuel) => Walk l s sp.val c.val ∧ fuel.val < steps.val ∧ 0 < sp.val
  | .done (core.result.Result.Ok _,_) => Ordered l
  | .done (core.result.Result.Err _,_) => True

private theorem pop_frame {cursor fuel count : Std.U32}
    (hh : l.length ≤ 8000000)
    (hi : i+k < l.length) (hf : fuel.val < steps.val)
    (resume : Postorder l cursor.val [] i → Walk l s k (i+1)) :
    (if u32 i != cursor then ok (done (core.result.Result.Err codec.CodecError.Order,s))
     else do
       let next ← core.num.U32.wrapping_add cursor 1#u32
       if u32 k = 0#u32 then
         if next = count then ok (done (core.result.Result.Ok (),s)) else ok (done (core.result.Result.Err codec.CodecError.Order,s))
       else ok (cont (s,u32 k,next,fuel))) ⦃ stepPost l steps ⦄ := by
  simp only [bne_iff_ne]
  split
  · exact (WP.spec_ok _).mpr trivial
  rename_i h
  obtain rfl := not_not.mp h
  have hv := val32 (n := i) (by omega)
  rw [hv] at resume
  have hw := resume (.nil i)
  simp only [inc32,hv,bind_tc_ok]
  split
  · rename_i hz
    have hk : k = 0 := (val32 (by omega)).symm.trans (congrArg UScalar.val hz)
    subst k
    generalize i+1 = z at hw
    cases hw with
    | done h => split <;> simp only [WP.spec_ok,stepPost]; trivial
  · rw [WP.spec_ok,stepPost,val32 (by omega),val32 (by omega)]
    rename_i hn
    exact ⟨hw,hf,Nat.pos_of_ne_zero (fun hz => hn (by rw [hz]; rfl))⟩

private theorem child_frame {cursor fuel c : Std.U32} {idx : Std.Usize}
    (hh : l.length ≤ 8000000) (hi : i+k < l.length)
    (he : e < 2) (hn : l[i]? = some n) (hidx : idx.val = k) (hs : k < s.length)
    (hf : fuel.val < steps.val)
    (resume : Postorder l cursor.val (c.val :: n.children.drop (e+1)) i → Walk l s k (i+1)) :
    (let s1 := s.set idx (frame i (e+1))
     if c ≥ u32 i then ok (done (core.result.Result.Err codec.CodecError.Child,s1))
     else if c ≥ cursor then do
       let j := UScalar.cast .Usize (u32 (k+1))
       if j ≥ Slice.len s1 then ok (done (core.result.Result.Err codec.CodecError.Order,s1))
       else
         let x ← c <<< 2#u32
         let s2 ← Slice.update s1 j x
         let sp ← core.num.U32.wrapping_add (u32 (k+1)) 1#u32
         ok (cont (s2,sp,cursor,fuel))
     else ok (cont (s1,u32 (k+1),cursor,fuel))) ⦃ stepPost l steps ⦄ := by
  let s1 := s.set idx (frame i (e+1))
  have hparent {p} (h : Postorder l p (n.children.drop (e+1)) i →
      Postorder l cursor.val (c.val :: n.children.drop (e+1)) i) : Walk l s1 (k+1) p :=
    .push hi he hn (save hidx hs) (fun hc => (resume (h hc)).set _ _ hidx.ge)
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  rename_i hc
  rw [ge_iff_le,UScalar.le_equiv,val32 (by omega)] at hc
  split
  · rename_i hge
    split
    · exact (WP.spec_ok _).mpr trivial
    rename_i hroom
    let j := UScalar.cast .Usize (u32 (k+1))
    have hj : j.val = k+1 := (U32.cast_Usize_val_eq _).trans (val32 (by omega))
    have hr : j.val < s1.length := by
      change ¬ j ≥ Slice.len s1 at hroom
      rw [ge_iff_le,UScalar.le_equiv,Slice.len_val] at hroom; omega
    rw [frame_shift (x := c) rfl,bind_tc_ok,slice_update_ok s1 j _ hr,bind_tc_ok,
      inc32,val32 (by omega),bind_tc_ok,WP.spec_ok,stepPost,val32 (by omega)]
    have hcl : c.val < l.length := by omega
    refine ⟨.push (i := c.val) (e := 0) (n := l[c.val]) (by omega) (by decide)
      (List.getElem?_eq_getElem hcl) (save hj (hj.symm.trans_lt hr)) (fun h => ?_),hf,by omega⟩
    exact (hparent (p := c.val+1) (fun h' =>
      .visit hge (List.getElem?_eq_getElem hcl) h h')).set _ _ hj.ge
  · rename_i hlt
    rw [WP.spec_ok,stepPost,val32 (by omega)]
    exact ⟨hparent (fun h => .seen (Nat.lt_of_not_ge hlt) h),hf,by omega⟩

private theorem walk_step {cursor : Std.U32} {z : Wire} (hz : Agrees w z count.val)
    (hc : count.val ≤ w.length) (hl : l.length = count.val) (hh : l.length ≤ 8000000)
    (ext : Extends w count.val l) (hi : i+k < l.length) (he : e ≤ 2)
    (hn : l[i]? = some n) (hs : s.val[k]? = some (frame i e))
    (resume : Postorder l cursor.val (n.children.drop e) i → Walk l s k (i+1)) :
    codec.canonical_loop.body w count s (u32 (k+1)) cursor steps ⦃ stepPost l steps ⦄ ∧
    codec.canonical_loop.body z count s (u32 (k+1)) cursor steps =
      codec.canonical_loop.body w count s (u32 (k+1)) cursor steps := by
  have hi' : i < w.length := by omega
  have hv := val32 (n := i) (by omega)
  obtain ⟨hsize,hidx,hng,hget⟩ := stack_index hs (by omega)
  obtain ⟨hshr,hedge,hinc⟩ := unpack_frame (i := i) (by omega) he
  have htop : core.num.U32.wrapping_sub (u32 (k+1)) 1#u32 = ok (u32 k) := by
    rw [sub32 (by rw [val32 (by omega)]; exact Nat.le_add_left _ _),val32 (by omega)]; rfl
  have hlt : ¬ UScalar.cast .Usize (u32 i) ≥ Slice.len w := by
    rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq,hv]; omega
  let a := w.val[i]'hi'
  have ha : Slice.index_usize w (UScalar.cast .Usize (u32 i)) = ok a :=
    slice_index_eq w ((U32.cast_Usize_val_eq _).trans hv) hi'
  have hnode : n = record a := Option.some.inj (hn.symm.trans (ext i (by omega) hi'))
  subst n
  constructor
  case right =>
    have h := hz i (by omega)
    rw [List.getElem?_eq_getElem hi'] at h
    obtain ⟨hiZ,hz'⟩ := List.getElem?_eq_some_iff.mp h
    have hzlt : ¬ UScalar.cast .Usize (u32 i) ≥ Slice.len z := by
      rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq,hv]; exact Nat.not_le_of_lt hiZ
    have hgetZ := slice_index_eq z ((U32.cast_Usize_val_eq _).trans hv) hiZ
    by_cases hpos : steps > 0#u32
    · obtain ⟨_,hsub,_⟩ := u32_sub_ok (x := steps) (y := 1#u32) hpos
      simp only [codec.canonical_loop.body,hpos,↓reduceIte,hsub,htop,bind_tc_ok,lift,slice_len_ok,
        hng,hget,hshr,hlt,ha,hzlt,hgetZ,hz',a]
    · simp only [codec.canonical_loop.body,hpos,↓reduceIte]
  rw [codec.canonical_loop.body.eq_def]
  by_cases hpos : steps > 0#u32
  · rw [if_pos hpos]
    obtain ⟨fuel,hsub,hfuel⟩ := u32_sub_ok (x := steps) (y := 1#u32) hpos
    have hf : fuel.val < steps.val := by
      change steps.val > 0 at hpos
      change fuel.val = steps.val - 1 at hfuel
      omega
    simp only [hsub,htop,bind_tc_ok,lift,slice_len_ok,hng,hget,hshr,hlt,ha,hedge,hinc,
      Slice.index_mut_usize,Std.uncurry]
    have pop (h : (record a).children.drop e = []) :=
      pop_frame (count := count) hh hi hf (cursor := cursor)
        (fun post => resume (by rw [h]; exact post))
    have child (c : Std.U32) (h : e < 2)
        (hs' : (record a).children.drop e = c.val :: (record a).children.drop (e+1)) :=
      child_frame hh hi h hn hidx hsize hf (cursor := cursor) (c := c)
        (fun post => resume (by rw [hs']; exact post))
    have ht8 : a.tag < codec.IDEN ↔ a.tag.val < 8 := by unfold codec.IDEN; rfl
    have ht4 : a.tag ≤ codec.DISCONNECT ↔ a.tag.val < 4 := by
      rw [UScalar.le_equiv,show codec.DISCONNECT.val = 3 by unfold codec.DISCONNECT; decide]; omega
    have h20 : u32 2 ≠ 0#u32 := by decide
    have h21 : u32 2 ≠ 1#u32 := by decide
    rcases show e = 0 ∨ e = 1 ∨ e = 2 by omega with rfl|rfl|rfl
    · simp only [show u32 0 = 0#u32 from rfl,↓reduceIte,show (0#u32) ≠ 1#u32 by decide,
        ht8,bind_tc_ok]
      split
      · rename_i h8
        apply child a.left (by decide)
        simp only [record,WireNode.children,h8,↓reduceIte]; split <;> rfl
      · rename_i h8
        apply pop; simp [record,WireNode.children,h8,show ¬ a.tag.val < 4 by omega]
    · simp only [show u32 1 = 1#u32 from rfl,↓reduceIte,show (1#u32) ≠ 0#u32 by decide,
        ht4,bind_tc_ok]
      split
      · rename_i h4
        apply child a.right (by decide)
        simp [record,WireNode.children,h4]
      · rename_i h4
        apply pop; simp [record,WireNode.children,h4]; split <;> rfl
    · simp only [h20,h21,↓reduceIte]
      apply pop
      simp only [record,WireNode.children]; split_ifs <;> rfl
  · rw [if_neg hpos]; exact (WP.spec_ok _).mpr trivial

private theorem walk_loop {sp cursor : Std.U32} {z : Wire} (hz : Agrees w z count.val)
    (hsp' : 0 < sp.val)
    (hc : count.val ≤ w.length) (hl : l.length = count.val) (hh : l.length ≤ 8000000)
    (ext : Extends w count.val l) (walk : Walk l s sp.val cursor.val)
    (run : codec.canonical_loop w count s sp cursor steps = ok (.Ok (),s')) :
    Ordered l ∧ codec.canonical_loop z count s sp cursor steps = ok (.Ok (),s') := by
  induction steps using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf
      generalizing s sp cursor with
  | h steps ih =>
    generalize hsp : sp.val = depth at walk
    generalize hcursor : cursor.val = pos at walk
    cases walk with
    | done _ => omega
    | push hi he hn hs resume =>
      subst pos
      rw [eq32 hsp] at run ⊢
      obtain ⟨spec,eq⟩ := walk_step (steps := steps) hz hc hl hh ext hi he hn hs resume
      obtain ⟨action,hbody,post⟩ := WP.spec_imp_exists spec
      rw [codec.canonical_loop,loop.eq_1] at run ⊢
      simp only [eq,hbody]
      cases action with
      | done res =>
        obtain ⟨res,st⟩ := res
        simp only [hbody] at run
        cases run; exact ⟨post,rfl⟩
      | cont state =>
        obtain ⟨st,k,c,fuel⟩ := state
        simp only [hbody] at run
        exact ih fuel post.2.1 post.2.2 post.1 run

theorem canonical_replay {z : Wire} (hz : Agrees w z count.val)
    (run : codec.canonical w count s = ok (.Ok (),s')) :
    1 ≤ count.val ∧ count.val ≤ 8000000 ∧ count.val ≤ w.length ∧
    ¬ Simplicity.Codec.hidden (records w count.val) (count.val-1) ∧
    Postorder (records w count.val) 0 [count.val-1] count.val ∧
    codec.canonical z count s = ok (.Ok (),s') := by
  simp only [codec.canonical,lift,bind_tc_ok,slice_len_ok] at run
  split at run
  · cases run
  rename_i hn
  have hp : 1 ≤ count.val := Nat.pos_of_ne_zero (fun he => hn (UScalar.eq_of_val_eq he))
  split at run
  · cases run
  rename_i hb
  rw [gt_iff_lt,UScalar.lt_equiv,show codec.DAG_LEN_MAX.val = 8000000 by
    unfold codec.DAG_LEN_MAX; decide] at hb
  split at run
  · cases run
  rename_i hw
  split at run
  · cases run
  rename_i hs
  rw [gt_iff_lt,UScalar.lt_equiv,Slice.len_val,U32.cast_Usize_val_eq] at hw hs
  have hc := Nat.le_of_not_lt hw
  let i := count.val - 1
  have hv : (u32 i).val = i := val32 (by unfold i; omega)
  have hi : i < w.length := by unfold i; omega
  have hidx : ¬ UScalar.cast .Usize (u32 i) ≥ Slice.len w := by
    rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq,hv]; omega
  obtain ⟨b,hempty,run⟩ := bind_success run
  cases b
  case true => cases run
  rw [if_neg Bool.false_ne_true,sub32 (x := count) (y := 1#u32) hp,bind_tc_ok] at run
  rw [show count.val - (1#u32).val = i from rfl] at run
  rw [if_neg hidx,slice_index_eq w ((U32.cast_Usize_val_eq _).trans hv) hi,bind_tc_ok] at run
  split at run
  · cases run
  rename_i hroot
  have hs0 : (0#usize).val < s.length := by change 0 < s.length; omega
  rw [frame_shift hv,bind_tc_ok,slice_update_ok _ _ _ hs0,bind_tc_ok,u32_wrap_mul,bind_tc_ok] at run
  have hl := records_length hc
  have hr := records_extends w count.val i (by unfold i; omega) hi
  refine ⟨hp,Nat.le_of_not_lt hb,hc,?_,?_⟩
  · rintro ⟨n,hget,htag⟩
    obtain rfl := Option.some.inj (hget.symm.trans hr)
    exact hroot (UScalar.eq_of_val_eq (by unfold codec.HIDDEN; exact htag))
  · have walk : Walk (records w count.val) (s.set 0#usize (frame i 0)) 1 0 := by
      refine .push (i := i) (e := 0) (by unfold i; omega) (by decide) hr (save rfl hs0) ?_
      intro post
      have he : i+1 = (records w count.val).length := by unfold i; omega
      have goal : Ordered (records w count.val) := by
        unfold Ordered
        rw [hl]
        exact .visit (Nat.zero_le _) hr post (by rw [he,hl]; exact .nil _)
      rw [he]
      exact .done goal
    obtain ⟨ans,hloop⟩ := walk_loop hz (show 0 < (1#u32).val by decide) hc hl (by omega)
      (records_extends w count.val) (cursor := 0#u32) walk run
    unfold Ordered at ans
    rw [hl] at ans
    refine ⟨ans,?_⟩
    have hzroot := hz i (by unfold i; omega)
    rw [List.getElem?_eq_getElem hi] at hzroot
    obtain ⟨hiZ,hz'⟩ := List.getElem?_eq_some_iff.mp hzroot
    have hzlt : ¬ UScalar.cast .Usize (u32 i) ≥ Slice.len z := by
      rw [ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq,hv]; exact Nat.not_le_of_lt hiZ
    have hgetZ := slice_index_eq z ((U32.cast_Usize_val_eq _).trans hv) hiZ
    have h1 : ¬ count > codec.DAG_LEN_MAX := Nat.not_lt.mpr (by unfold codec.DAG_LEN_MAX; exact Nat.le_of_not_lt hb)
    have h2 : ¬ UScalar.cast .Usize count > Slice.len z := by
      rw [gt_iff_lt,UScalar.lt_equiv,Slice.len_val,U32.cast_Usize_val_eq]
      change i < z.length at hiZ
      unfold i at hiZ; omega
    have h3 : ¬ UScalar.cast .Usize count > Slice.len s := by
      rw [gt_iff_lt,UScalar.lt_equiv,Slice.len_val,U32.cast_Usize_val_eq]; exact hs
    simp only [codec.canonical,hn,h1,h2,h3,hempty,↓reduceIte,lift,bind_tc_ok,slice_len_ok,
      Bool.false_eq_true,sub32 (x := count) (y := 1#u32) hp,show count.val - (1#u32).val = i from rfl,
      hzlt,hgetZ,hz',hroot,frame_shift hv,slice_update_ok _ _ _ hs0,u32_wrap_mul]
    exact hloop

theorem canonical_sound (run : codec.canonical w count s = ok (.Ok (),s')) :
    1 ≤ count.val ∧ count.val ≤ 8000000 ∧ count.val ≤ w.length ∧
    ¬ Simplicity.Codec.hidden (records w count.val) (count.val-1) ∧
    Postorder (records w count.val) 0 [count.val-1] count.val := by
  obtain ⟨hp,hb,hw,hr,ho,_⟩ := canonical_replay (z := w) (fun _ _ => rfl) run
  exact ⟨hp,hb,hw,hr,ho⟩

theorem decode_profile_sound {d mode network wire hidden used hidden'}
    (run : codec.decode_profile d mode network wire hidden s =
      ok (.Ok (count,used),w,hidden',s')) :
    ValidWireDag (records w count.val) (jetCount network) ∧ WordSpans d w count.val := by
  obtain ⟨checked,hc⟩ := decode_profile_checked run
  obtain ⟨hp,hmax,hw,hr,ho⟩ := canonical_sound hc
  refine ⟨⟨?_,?_,checked.edges hw,checked.tags hw,?_⟩,checked.spans⟩
  · rw [records_length hw]; exact ⟨hp,hmax⟩
  · rwa [records_length hw]
  · rwa [records_length hw]

theorem decode_wire_dag_sound {d mode network wire hidden used hidden'}
    (run : codec.decode_wire_dag d mode network wire hidden s =
      ok (.Ok (count,used),w,hidden',s')) :
    ValidWireDag (records w count.val) ∧ WordSpans d w count.val :=
  decode_profile_sound (network := .Core network) run

end SimplicityCore.Verification.Codec
