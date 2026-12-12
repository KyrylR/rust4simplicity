/- Canonical postorder verification, closing, encoder soundness, and roundtrip. -/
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

section -- CodecOrder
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
end

section -- CodecEncode
section
variable {d out : Bytes} {r : codec.BitReader}

private theorem matched_eq (h : Matched d out (8*d.length)) : out = d := by
  apply Subtype.ext
  apply List.ext_getElem h.len
  intro j hj hk
  apply UScalar.eq_of_val_eq
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro k hlt
  change k < 8 at hlt
  have hh := h.bits (8*j+(7-k)) (by change j < d.length at hk; omega)
  simpa only [bitAt,show (8*j+(7-k))/8 = j by omega,show 7-(8*j+(7-k))%8 = k by omega,
    show j < out.length from hj,show j < d.length from hk,↓reduceDIte] using hh

private def pad (p : Std.U64) :=
  (⟨(0#u32).bv - (UScalar.cast .U32 p).bv⟩ : Std.U32) &&& 7#u32

private theorem pad_val (p : Std.U64) : (pad p).val = (8-p.val%8)%8 := by
  unfold pad
  rw [UScalar.val_and]
  change (0#32 - (UScalar.cast .U32 p).bv).toNat &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_sub,UScalar.bv_toNat,UScalar.cast_val_eq]
  change (2^32 - p.val%2^32 + 0) % 2^32 % 8 = _
  omega

private theorem close_field (hsize : r.pos.val + 8 < 2^64)
    (he : codec.BitReader.close r d = ok (.Ok ())) :
    r.pos.val + (pad r.pos).val = 8*d.length ∧ Reads d r.pos.val (field 0 (pad r.pos).val) := by
  have hpad := pad_val r.pos
  have hmax : (core.num.U64.MAX - 8#u64) = ok (u64 (2^64-9)) := rfl
  simp only [codec.BitReader.close,slice_len_ok,bind_tc_ok,hmax,lift,u32_wrap_sub] at he
  split at he
  case h_2 => cases he
  rename_i hr
  obtain ⟨b,hb,he⟩ := bind_success he
  cases b
  · cases he
  have hf := fits_iff.mp hb
  rw [Slice.len_val] at hf
  have read (hp : 8*d.length < r.pos.val+8) :
      r.pos.val + (pad r.pos).val = 8*d.length ∧
      (∀ t, codec.BitReader.read r d (pad r.pos) = ok (.Ok 0#u32,t) →
        Reads d r.pos.val (field 0 (pad r.pos).val)) := by
    have hx : r.pos.val + (pad r.pos).val = 8*d.length := by omega
    refine ⟨hx,fun t ht => ?_⟩
    obtain ⟨v,hv,hh⟩ := field_exists (d := d) (p := r.pos.val) (k := (pad r.pos).val)
      ⟨by omega,by omega⟩
    have h := read_field (by omega) hv hh
    rw [clean_reader hr,← eq32 (x := pad r.pos) rfl,ht] at h
    have eq : 0#u32 = u32 v := core.result.Result.Ok.inj (congrArg Prod.fst (RustM.ok.inj h))
    have hz := congrArg UScalar.val eq
    have hlt : v < 2^32 := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hv0 : v = 0 := (val32 hlt).symm.trans hz.symm
    rwa [hv0] at hh
  have hl : r.pos ≤ u64 (2^64-9) := by rw [UScalar.le_equiv,val64 (by decide)]; omega
  simp only [hl,↓reduceIte] at he
  obtain ⟨p,hp,he⟩ := bind_success he
  obtain ⟨b,hh,he⟩ := bind_success he
  cases b
  case true => cases he
  have hv : p.val = r.pos.val+8 := by
    rw [u64_wrap_add,ok.injEq] at hp
    rw [← hp]
    change (r.pos.bv+8#64).toNat = _
    rw [BitVec.toNat_add,UScalar.bv_toNat]; exact Nat.mod_eq_of_lt (by change r.pos.val+8 < 2^64; omega)
  have hne : 8*d.length < r.pos.val+8 := by
    by_contra! h
    rw [fits_ok (by rw [Slice.len_val,hv]; exact h)] at hh; cases hh
  specialize read hne
  obtain ⟨⟨res,t⟩,ht,he⟩ := bind_success he
  cases res with
  | Err _ => cases he
  | Ok v =>
    dsimp only [Std.uncurry] at he
    split at he <;> cases he
    subst v
    exact ⟨read.1,read.2 _ ht⟩

theorem close_length (hsize : r.pos.val + 8 < 2^64)
    (he : codec.BitReader.close r d = ok (.Ok ())) :
    r.pos.val ≤ 8*d.length ∧ 8*d.length < r.pos.val+8 := by
  have hl := (close_field hsize he).1
  have hp := pad_val r.pos
  omega

theorem finish_after_close (hsize : r.pos.val + 8 < 2^64)
    (he : codec.BitReader.close r d = ok (.Ok ())) (hm : Matched d out r.pos.val) :
    codec.BitWriter.finish (writer r.pos.val) out = ok (.Ok r.pos,d) := by
  obtain ⟨hl,hh⟩ := close_field hsize he
  have hsize : 8*d.length < 2^64 := by rw [← hl]; have := pad_val r.pos; omega
  let k := (pad r.pos).val
  have hk : k < 8 := by unfold k; rw [pad_val]; omega
  have hp : u64 r.pos.val = r.pos := UScalar.eq_of_val_eq (val64 r.pos.hBounds)
  have hroom : Room out r.pos.val k := by
    unfold Room k
    rw [hm.len,hl]
    exact ⟨le_rfl,hsize⟩
  obtain ⟨e,hput,hw⟩ := put_field 0#u32 (by omega : k ≤ 32) hroom
  have hc : Consumes d r (field 0 k) (reader (8*d.length)) := by
    refine ⟨?_,hh,by rw [field_length,hl]⟩
    unfold codec.BitReader.close at he
    split at he
    · assumption
    · cases he
  have hh' := hm.advance hc hw
  change Matched d e (u64 (8*d.length)).val at hh'
  rw [val64 hsize] at hh'
  have hout := matched_eq hh'
  subst e
  unfold k at hput
  rw [← eq32 (x := pad r.pos) rfl,hl] at hput
  have hf := fits_ok (n := Slice.len d) (p := u64 (8*d.length)) (by rw [Slice.len_val,val64 hsize])
  unfold pad writer at hput
  rw [hp] at hput
  simp only [codec.BitWriter.finish,writer,hp,lift,u32_wrap_sub,hput,
    bind_tc_ok,Std.uncurry,Bool.false_eq_true,↓reduceIte,slice_len_ok,hf]

end

section
/- The encoder independently checks the same structural rules on the exact wire slice. -/
variable {w : Wire} {d out out' : Bytes} {mode : codec.Mode} {network : Bool}
  {hidden : Slice Digest} {r r' : codec.BitWriter} {count left : Std.U32}
  {stack stack' : Slice Std.U32}

private theorem encode_tag {i n}
    (run : codec.encode_record r out d hidden mode (.Core network) i n = ok (.Ok (),r',out')) :
    ValidTag (.Core network) (record n) := by
  rw [codec.encode_record.eq_def,if_pos (show 0#u32 ≤ n.tag from Nat.zero_le _)] at run
  split at run
  · rename_i h
    exact .inl (le_trans (show n.tag.val ≤ 9 from h) (by decide))
  simp only [ValidTag,record]
  split at run
  · rename_i h; rw [h]; exact .inr (.inl rfl)
  · rename_i h; rw [h]; exact .inr (.inr (.inl rfl))
  · rename_i h
    obtain ⟨⟨_,_⟩,_,run⟩ := bind_success run
    simp only [Std.uncurry,codec.encode_jet,codec.encode_core_jet_code,lift,bind_tc_ok,slice_len_ok] at run
    split at run
    · cases run
    rename_i hlt
    rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val] at hlt
    simp only [Array.to_slice,Slice.length,codec.BY_ID.property] at hlt
    exact .inr (.inr (.inr (.inr ⟨by rw [h]; rfl,Nat.lt_of_not_ge hlt⟩)))
  · rename_i h
    split at run
    · cases run
    rename_i hlt
    exact .inr (.inr (.inr (.inl ⟨by rw [h]; rfl,Nat.lt_of_not_ge hlt⟩)))
  · rename_i h; rw [h]; exact .inl le_rfl
  · cases run

private theorem encode_rows (hc : count.val = w.length) (hle : left.val ≤ count.val)
    (run : codec.encode_profile_loop w hidden d mode (.Core network) out count r left = ok (out',r',.Ok ())) :
    ∀ j (hj : j < w.length), count.val-left.val ≤ j →
      let n := record (w.val[j]'hj)
      ValidTag (.Core network) n ∧ ValidEdges (records w count.val) j n := by
  induction left using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf
      generalizing out r with
  | h left ih =>
    intro j hj hge
    have hp : 0 < left.val := by omega
    obtain ⟨next,hs,hn⟩ := u32_sub_ok (x := left) (y := 1#u32) hp
    change next.val = left.val-1 at hn
    let i := count.val-left.val
    have hi : i < w.length := by unfold i; omega
    have hv := val32 (n := i) (by have : count.val < 2^32 := count.hBounds; unfold i; omega)
    have hl : ¬ UScalar.cast .Usize (u32 i) ≥ Slice.len w := by
      rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,hv]; omega
    let n := w.val[i]'hi
    have hg : Slice.index_usize w (UScalar.cast .Usize (u32 i)) = ok n :=
      slice_index_eq w ((U32.cast_Usize_val_eq _).trans hv) hi
    obtain ⟨status,he,_⟩ := WP.spec_imp_exists (check_edges_total w (u32 i) n)
    obtain ⟨⟨res,r1,out1⟩,hr,_⟩ := WP.spec_imp_exists (encode_record_total r out d hidden mode (.Core network) (u32 i) n)
    rw [codec.encode_profile_loop,loop.eq_1] at run
    unfold i at hg hl he hr
    simp only [codec.encode_profile_loop.body.eq_def w hidden d mode (.Core network) count out r left,
      show left > 0#u32 from hp,↓reduceIte,hs,sub32 hle,lift,bind_tc_ok,slice_len_ok,
      hl,hg,he,hr,Std.uncurry] at run
    cases status with
    | Err _ => cases run
    | Ok _ =>
      cases res with
      | Err _ => cases run
      | Ok _ =>
        by_cases h : j = i
        · subst j
          refine ⟨encode_tag hr,?_⟩
          have hcheck := @check_edges_sound w (records w count.val) (u32 i) n he
          rw [hv] at hcheck
          exact hcheck (fun k hk => records_extends w count.val k (by omega))
        · exact ih next (show next.val < left.val by omega) (by omega) run j hj (by unfold i at h; omega)

theorem encode_wire_dag_sound {size}
    (run : codec.encode_wire_dag w hidden d mode network stack out = ok (.Ok size,stack',out')) :
    ValidWireDag (records w w.length) := by
  simp only [codec.encode_wire_dag, codec.encode_profile,slice_len_ok,lift,bind_tc_ok] at run
  split at run
  · cases run
  rename_i hb
  rw [gt_iff_lt,UScalar.lt_equiv,U32.cast_Usize_val_eq,Slice.len_val,
    show codec.DAG_LEN_MAX.val = 8000000 by unfold codec.DAG_LEN_MAX; decide] at hb
  let c := UScalar.cast .U32 (Slice.len w)
  have hc : c.val = w.length := by
    unfold c; rw [UScalar.cast_val_eq,Slice.len_val]
    exact Nat.mod_eq_of_lt (by change w.length < 2^32; omega)
  obtain ⟨⟨res,_⟩,hcan,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok _ =>
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨⟨_,_⟩,_,run⟩ := bind_success run
    obtain ⟨⟨_,_,st⟩,hl,run⟩ := bind_success run
    cases st with
    | Err _ => cases run
    | Ok _ =>
      obtain ⟨hp,hm,_,hroot,ho⟩ := canonical_sound hcan
      have rows := encode_rows hc le_rfl hl
      unfold c at hc
      rw [hc] at hp hm hroot ho rows
      have per (i n) (he : (records w w.length)[i]? = some n) :
          ValidTag (.Core network) n ∧ ValidEdges (records w w.length) i n := by
        have hi := (List.getElem?_eq_some_iff.mp he).choose
        rw [records_length le_rfl] at hi
        rw [records_extends w w.length i hi hi,Option.some.injEq] at he
        rw [← he]; exact rows i hi (by omega)
      refine ⟨?_,?_,fun i n he => (per i n he).2,?_,?_⟩
      · rw [records_length le_rfl]; exact ⟨hp,hm⟩
      · rwa [records_length le_rfl]
      · intro n hn
        obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hn
        exact (per i n ((List.getElem?_eq_getElem hi).trans (congrArg some he))).1
      · rwa [records_length le_rfl]

/-- A decoder can be given more scratch rows than it needs. Only its live
prefix is a program for the encoder, which takes an exact slice. -/
def liveWire (w : Wire) (count : Std.U32) : Wire :=
  ⟨w.val.take count.val,by rw [List.length_take]; exact (Nat.min_le_right ..).trans w.property⟩

/-- An output buffer of the original byte length may contain arbitrary data.
Re-encoding the live records reconstructs every byte, including final padding.
The bit length excludes that padding. -/
theorem profile_roundtrip {profile : codec.Profile} {wire : Wire} {h : Slice Digest} {used}
    (run : codec.decode_profile d mode profile wire h stack =
      ok (.Ok (count,used),w,hidden,stack'))
    (hout : out.length = d.length) :
    ∃ size, codec.encode_profile (liveWire w count) hidden d mode profile stack out =
      ok (.Ok size,stack',d) ∧ size.val ≤ 8*d.length ∧ 8*d.length < size.val+8 := by
  obtain ⟨_,hc,r1,s,hn,rows,hclose⟩ := decoded_rows run
  let z := liveWire w count
  have hag : Agrees w z count.val := fun _ hi => List.getElem?_take_of_lt hi
  obtain ⟨_,hmax,hw,_,_,hcan⟩ := canonical_replay hag hc
  have hz : z.length = count.val := by
    change (w.val.take count.val).length = _
    rw [List.length_take,Nat.min_eq_left hw]
  have hcast : UScalar.cast .U32 (Slice.len z) = count := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,Slice.len_val,hz]
    exact Nat.mod_eq_of_lt count.hBounds
  have hle : ¬ Slice.len z > UScalar.cast .Usize codec.DAG_LEN_MAX := by
    rw [gt_iff_lt,UScalar.lt_equiv,Slice.len_val,hz,U32.cast_Usize_val_eq]
    unfold codec.DAG_LEN_MAX; exact Nat.not_lt.mpr hmax
  have hnat := (decode_natural_sound hn).2.2
  have hm : Matched d out (reader 0).pos.val :=
    ⟨hout,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨a,ha,hw'⟩ := emit_nat_refines count out _ (hm.room hnat)
  obtain ⟨b,hb,hm'⟩ := (rows.2.2 z hag).2 a (hm.advance hnat hw')
  have hsize : s.pos.val + 8 < 2^64 := by
    have hp := rows.1
    rw [hnat.pos,show (reader 0).pos.val = 0 from rfl] at hp
    have := nat_size count
    omega
  have hf := finish_after_close hsize hclose hm'
  dsimp only at ha
  rw [← hnat.pos] at ha
  refine ⟨s.pos,?_,?_⟩
  · change codec.encode_profile z _ _ _ _ _ _ = _
    simp only [codec.encode_profile,lift,bind_tc_ok,slice_len_ok,hle,↓reduceIte,hcast,hcan,
      Std.uncurry,show codec.BitWriter.new 0#u64 = ok (writer (reader 0).pos.val) from rfl,ha,hb,hf]
  · exact close_length hsize hclose

theorem wire_dag_roundtrip {wire : Wire} {h : Slice Digest} {used}
    (run : codec.decode_wire_dag d mode network wire h stack =
      ok (.Ok (count,used),w,hidden,stack'))
    (hout : out.length = d.length) :
    ∃ size, codec.encode_wire_dag (liveWire w count) hidden d mode network stack out =
      ok (.Ok size,stack',d) ∧ size.val ≤ 8*d.length ∧ 8*d.length < size.val+8 :=
  profile_roundtrip (profile := .Core network) run hout

end
end

end SimplicityCore.Verification.Codec
