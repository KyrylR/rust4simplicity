/- Refinement of the compact witness traversal. A pending stack describes
a sequence of semantic values, with one compact and one padded stream. -/
import SimplicityCore.Verification.CodecHash
import SimplicityCore.Verification.Types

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

open Simplicity (Ty)
open Simplicity.BitMachine (encode)
open SimplicityCore.Verification.Types
open SimplicityCore.Verification.Sha256

def padded {A : Ty} (v : A.Sem) := (encode v).map (·.getD false)

@[simp] theorem padded_length {A : Ty} (v : A.Sem) : (padded v).length = A.bitSize := by
  rw [padded,List.length_map,Simplicity.BitMachine.encode_length]

theorem padded_match {A : Ty} {v : A.Sem} {d : Bytes} {p : Nat} (h : Reads d p (padded v)) :
    CellsMatch d p (encode v) := by
  intro j hj b he
  rw [List.getElem?_eq_getElem hj,Option.some.injEq] at he
  rw [h.bits j (by rw [padded,List.length_map]; exact hj)]
  simp only [padded,List.getElem_map,he]
  rfl

theorem Reads.append {d p xs ys} (h : Reads d p xs) (g : Reads d (p+xs.length) ys) :
    Reads d p (xs ++ ys) := by
  obtain ⟨hr,hg⟩ := g
  refine ⟨by rw [List.length_append]; unfold Room; rw [← Nat.add_assoc]; exact hr, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hx : i < xs.length
  · rw [List.getElem_append_left hx,h.bits i hx]
  · rw [List.getElem_append_right (by omega),← hg,show p+xs.length+(i-xs.length)=p+i by omega]

private inductive Values : List Ty → List Bool → List Bool → Prop where
  | nil : Values [] [] []
  | cons {A : Ty} {ts xs ys} (v : A.Sem) : Values ts xs ys →
      Values (A::ts) (compactEncode v ++ xs) (padded v ++ ys)

private theorem empty_value (A : Ty) (hw : A.bitSize = 0) :
    ∃ v : A.Sem, compactEncode v = [] ∧ padded v = [] := by
  have hv (T : Ty) : Nonempty T.Sem := by
    induction T with
    | unit => exact ⟨()⟩
    | sum _ _ ih _ => exact ⟨.inl (Classical.choice ih)⟩
    | prod _ _ ih jh => exact ⟨(Classical.choice ih,Classical.choice jh)⟩
  let v := Classical.choice (hv A)
  refine ⟨v,List.eq_nil_of_length_eq_zero ?_,List.eq_nil_of_length_eq_zero ?_⟩
  · exact Nat.eq_zero_of_le_zero ((compactEncode_length v).trans hw.le)
  · rw [padded_length,hw]

private theorem Values.empty {ts xs ys A} (ha : Ty.bitSize A = 0) (h : Values ts xs ys) :
    Values (A::ts) xs ys := by
  obtain ⟨v,hc,hp⟩ := empty_value A ha
  simpa only [hc,hp,List.nil_append] using Values.cons v h

private theorem Values.pair {ts xs ys A B} (h : Values (A::B::ts) xs ys) :
    Values (.prod A B :: ts) xs ys := by
  cases h with
  | cons a ha =>
    cases ha with
    | cons b hb =>
      simpa only [padded,encode,List.map_append,compactEncode,Simplicity.Merkle.compactBits,
        List.append_assoc] using Values.cons (A := .prod A B) (a,b) hb

private theorem Values.sum {ts xs ys A B} (bit : Bool)
    (h : Values ((if bit then B else A)::ts) xs ys) :
    Values (.sum A B :: ts) (bit::xs)
      ((bit :: List.replicate (max A.bitSize B.bitSize - (if bit then B else A).bitSize) false) ++ ys) := by
  cases bit <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
  · cases h with
    | cons a ha =>
      simpa [padded,encode,compactEncode,Simplicity.Merkle.compactBits,Ty.padL]
        using Values.cons (A := .sum A B) (.inl a) ha
  · cases h with
    | cons b hb =>
      simpa [padded,encode,compactEncode,Simplicity.Merkle.compactBits,Ty.padR]
        using Values.cons (A := .sum A B) (.inr b) hb

private def size (ts : List Ty) := (ts.map Ty.bitSize).sum
@[simp] private theorem size_cons (A ts) : size (A::ts) = Ty.bitSize A + size ts := by simp [size]

private theorem pad (n : Nat) (hn : n < 2^32) : Emits (List.replicate n false)
    (fun w d => codec.hash_compact_value_and_materialize_loop0_loop0 w d (u32 n)) := by
  induction n with
  | zero =>
    intro d p hr
    refine ⟨d,?_,Writes.nil hr⟩
    dsimp only
    rw [codec.hash_compact_value_and_materialize_loop0_loop0,loop.eq_1]
    rfl
  | succ n ih =>
    intro d p hr
    rw [List.length_replicate] at hr
    obtain ⟨b,hb,hw⟩ := emit_bit false d p (by change Room d p 1; unfold Room at *; constructor <;> omega)
    obtain ⟨e,he,hw'⟩ := ih (by omega) b (p+1) (by
      rw [List.length_replicate]; unfold Room at *; rw [hw.len]; constructor <;> omega)
    refine ⟨e,?_,by rw [List.replicate_succ]; exact hw.append hw'⟩
    dsimp only at hb he ⊢
    rw [List.length_replicate,show p+(n+1) = p+1+n by omega]
    rw [List.length_replicate] at he
    rw [show u32 false.toNat = 0#u32 from rfl] at hb
    rw [codec.hash_compact_value_and_materialize_loop0_loop0,loop.eq_1]
    simp only [codec.hash_compact_value_and_materialize_loop0_loop0.body.eq_def _ _ (u32 (n+1)),
      positive32 hn, ↓reduceIte,dec32 hn,bind_tc_ok,hb,Std.uncurry]
    exact he

theorem next_bit {d : Bytes} {p : Nat} (hr : Room d p 0) :
    (∃ b, Reads d p [b] ∧ codec.BitReader.bits (reader p) d 1#u32 =
      ok (u32 b.toNat, reader (p+1))) ∨
    ∃ v r err, codec.BitReader.bits (reader p) d 1#u32 = ok (v,r) ∧ r.error = .Some err := by
  by_cases h : Room d p 1
  · have hb : Reads d p [bitAt d p] := by
      refine ⟨h,fun j hj => ?_⟩
      obtain rfl : j = 0 := by simp at hj; omega
      rfl
    exact .inl ⟨_,hb,read_bit hb⟩
  right
  unfold Room at *
  have hp := val64 (n := p) (by omega)
  have hx : (⟨(u64 p).bv.ushiftRight (3#u32).val⟩ : Std.U64).val = p / 8 := by
    change ((u64 p).bv >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,UScalar.bv_toNat,hp]
  simp only [codec.BitReader.bits,codec.BitReader.read,reader,bind_tc_ok,
    if_neg (show ¬ (1#u32 > 32#u32) by decide),codec.BitReader.read_loop]
  rw [loop.eq_1]
  simp only [codec.BitReader.read_loop.body.eq_def d (u64 p) 1#u32 0#u32,
    if_pos (show 1#u32 > 0#u32 by decide),show (1#u32 - 1#u32) = ok 0#u32 from rfl,
    bind_tc_ok, u64_shr_ok _ 3#u32 (by decide),lift,slice_len_ok,codec.BitReader.fail]
  split_ifs with h1 h2 h3 <;> try exact ⟨_,_,_,rfl,rfl⟩
  rw [bne_iff_ne,not_not] at h2
  have hc := congrArg UScalar.val h2
  rw [UScalar.cast_val_eq,hx] at hc
  change _ % 2^64 = _ at hc
  apply False.elim
  apply h3
  apply UScalar.eq_of_val_eq
  change (u64 p).val = 18446744073709551615
  change ¬ (Slice.len d).val ≤ _ at h1
  rw [Slice.len_val] at h1
  omega

private abbrev Stack := Slice Std.U32
variable {len : Nat} {τ : Fin len → Ty} {tys : Slice types.TyEntry} {tmrs : Slice Digest}
  {r : codec.BitReader} {w : codec.BitWriter} {s s' : Stack} {out d b : Bytes}
  {xs : List Bool} {ts : List Ty} {p q : Nat} {state state' : codec.BitHash}

/-- Lower frames are untouched by pushes. The saved index also bounds
the number of further pushes by topological descent. -/
private inductive Pending (τ : Fin len → Ty) (s : Stack) : Nat → List Ty → Prop where
  | nil : Pending τ s 0 []
  | push {k ts} (i : Fin len) : i.val + k < 2^32 →
      s.val[k]? = some (u32 i.val) → Pending τ s k ts → Pending τ s (k+1) (τ i :: ts)

private theorem Pending.set {k : Nat} (h : Pending τ s k ts) (i : Std.Usize) (v : Std.U32)
    (hi : k ≤ i.val) : Pending τ (s.set i v) k ts := by
  induction h with
  | nil => exact .nil
  | push j hj he _ ih =>
    exact .push j hj (by rw [Slice.set_val_eq,List.getElem?_set_ne (by omega),he]) (ih (by omega))

private def ResultOf (d : Bytes) (p : Nat) (b : Bytes) (q : Nat) (xs : List Bool)
    (ts : List Ty) (r : codec.BitReader) (w : codec.BitWriter) (out : Bytes) (h : codec.BitHash) :=
  ∃ us vs, Values ts us vs ∧ Reads d p us ∧ Writes b q vs out ∧
    r = reader (p+us.length) ∧ w = writer (q+vs.length) ∧ Buffered (xs ++ us) h

private theorem ResultOf.map {ts' : List Ty}
    (h : ResultOf d p b q xs ts r w out state)
    (f : ∀ {us vs}, Values ts us vs → Values ts' us vs) :
    ResultOf d p b q xs ts' r w out state := by
  obtain ⟨us,vs,ha,hb⟩ := h
  exact ⟨us,vs,f ha,hb⟩

private def skipCount (A B : Ty) (bit : Bool) :=
  max A.bitSize B.bitSize - (if bit then B else A).bitSize

private theorem ResultOf.sum {A B : Ty} {bit : Bool} {b' : Bytes}
    (hr : Reads d p [bit])
    (hw : Writes b q (bit :: List.replicate (skipCount A B bit) false) b')
    (h : ResultOf d (p+1) b' (q+1+skipCount A B bit) (xs ++ [bit])
      ((if bit then B else A)::ts) r w out state) :
    ResultOf d p b q xs (.sum A B::ts) r w out state := by
  obtain ⟨us,vs,ha,hb,hc,he,hf,hg⟩ := h
  have hl : q + (bit :: List.replicate (skipCount A B bit) false).length =
      q+1+skipCount A B bit := by simp; omega
  rw [← hl] at hc hf
  refine ⟨_,_,ha.sum bit,hr.append hb,hw.append hc,?_,?_,?_⟩
  · rw [he,List.length_cons]; congr 1; omega
  · rw [hf,List.length_append,Nat.add_assoc]; rfl
  · rw [List.append_assoc] at hg; exact hg

private theorem get_entry {α : Type} (a : Slice α) (x : Std.U32) (hx : x.val < a.length) :
    ¬ UScalar.cast .Usize x ≥ Slice.len a ∧
      Slice.index_usize a (UScalar.cast .Usize x) = ok (a.val[x.val]'hx) := by
  refine ⟨?_,slice_index_eq a (U32.cast_Usize_val_eq x) hx⟩
  change ¬ (Slice.len a).val ≤ _
  rw [Slice.len_val,U32.cast_Usize_val_eq]; omega

private theorem pop {i : Fin len} {k : Nat} (hs : s.val[k]? = some (u32 i.val))
    (hk : k+1 < 2^32) :
    core.num.U32.wrapping_sub (u32 (k+1)) 1#u32 = ok (u32 k) ∧
    ¬ UScalar.cast .Usize (u32 k) ≥ Slice.len s ∧
    Slice.index_usize s (UScalar.cast .Usize (u32 k)) = ok (u32 i.val) := by
  have hl : k < s.length := List.getElem?_eq_some_iff.mp hs |>.choose
  have hx := val32 (n := k) (by omega)
  obtain ⟨h1,h2⟩ := get_entry s (u32 k) (by rwa [hx])
  rw [List.getElem?_eq_getElem hl,Option.some.injEq] at hs
  exact ⟨by rw [sub32 (by rw [val32 hk]; exact Nat.le_add_left _ _),val32 hk]; rfl,
    h1,by simpa only [hx,hs] using h2⟩

private theorem skip_sum (a b width : Std.U32) (A B : Ty) (bit : Bool)
    (ha : a.val = A.bitSize) (hb : b.val = B.bitSize)
    (hw : width.val = (Ty.sum A B).bitSize) :
    ∃ m, (if a > b then ok a else ok b) = ok m ∧
      core.num.U32.wrapping_sub width 1#u32 = ok m ∧
      core.num.U32.wrapping_sub m (if bit then b else a) = ok (u32 (skipCount A B bit)) := by
  let m := if a > b then a else b
  have hm : m.val = max A.bitSize B.bitSize := by
    unfold m; split
    · rename_i he; change a.val > b.val at he; omega
    · rename_i he; change ¬ a.val > b.val at he; omega
  rw [Ty.bitSize] at hw
  refine ⟨m,by unfold m; split <;> rfl,?_,?_⟩
  · rw [sub32 (by change 1 ≤ width.val; omega)]
    exact congrArg ok (eq32 (x := m) (by change m.val = width.val-1; omega)).symm
  · cases bit <;> simp only [Bool.false_eq_true,↓reduceIte,skipCount] <;>
      rw [sub32 (by omega),hm] <;> simp only [ha,hb]

private theorem Values.empty_right {A B ts us vs} (hw : Ty.bitSize B = 0)
    (h : Values (A::ts) us vs) : Values (.prod A B::ts) us vs := by
  cases h with
  | cons a ha => exact Values.pair (.cons a (.empty hw ha))

private theorem dec64 {x y : Std.U64} (h : y.val ≤ x.val) :
    ∃ z, (x - y) = ok z ∧ z.val = x.val - y.val :=
  WP.spec_imp_exists (by step as ⟨z,hz⟩; exact hz)

private theorem traversal (hwf : WfTyArena tys tmrs len τ)
    (steps : Std.U64) (cur : Std.U32) {k : Nat}
    (hc : cur.val < len) (hk : cur.val + k < 2^32) (hp : Pending τ s k ts)
    (hr : Room d p 0) (hb : Buffered xs state)
    (hw : Room b q ((τ ⟨cur.val,hc⟩).bitSize + size ts))
    (hl : xs.length + ((τ ⟨cur.val,hc⟩).bitSize + size ts) < 2^32)
    (run : codec.hash_compact_value_and_materialize_loop0 (reader p) d tys s (writer q) b
      state cur (u32 k) steps = ok (r,s',w,out,state',true)) :
    ResultOf d p b q xs (τ ⟨cur.val,hc⟩ :: ts) r w out state' := by
  induction steps using WellFounded.induction (measure (fun x : Std.U64 => x.val)).wf
      generalizing cur k s ts p q b xs state with
  | h steps ih =>
    have hcur := lt_of_lt_of_le hc hwf.len_le_tys
    obtain ⟨hn,hget⟩ := get_entry tys cur hcur
    let t := tys.val[cur.val]'hcur
    change _ = ok t at hget
    have ht : t.bit_width.val = (τ ⟨cur.val,hc⟩).bitSize := (hwf.entry_wf ⟨cur.val,hc⟩).1
    rw [codec.hash_compact_value_and_materialize_loop0,loop.eq_1] at run
    by_cases hf : steps > 0#u64
    · obtain ⟨next,he,hnext⟩ : ∃ z, (steps - 1#u64) = ok z ∧ z.val = steps.val-1 :=
        dec64 (x := steps) (y := 1#u64) hf
      have hlt : next.val < steps.val := by change steps.val > 0 at hf; omega
      have ih := @ih next hlt
      simp only [codec.hash_compact_value_and_materialize_loop0.body.eq_def d tys
        (reader p) s (writer q) b state cur (u32 k) steps,hf,↓reduceIte,he,bind_tc_ok,lift,
        slice_len_ok,hn,hget] at run
      by_cases hz : t.bit_width = 0#u32
      · have hzero : (τ ⟨cur.val,hc⟩).bitSize = 0 := ht.symm.trans (congrArg UScalar.val hz)
        rw [hzero,Nat.zero_add] at hw hl
        have htp : t.tag ≠ types.TY_UNIT → t.tag = types.TY_PROD := by
          intro hne
          rcases (hwf.entry_wf ⟨cur.val,hc⟩).2.2.2 with ⟨h,_⟩ | ⟨_,_,_,h⟩ | ⟨_,_,h,_⟩
          · exact absurd h hne
          · rw [h,Ty.bitSize] at hzero; omega
          · exact h
        simp only [hz,↓reduceIte] at run
        cases hp with
        | nil =>
          have hr' : r = reader p ∧ w = writer q ∧ out = b ∧ state' = state := by
            by_cases h : t.tag = types.TY_UNIT
            · simp only [h,bne_self_eq_false,Bool.false_eq_true,show u32 0 = 0#u32 from rfl,
                ↓reduceIte,ok.injEq,Prod.mk.injEq] at run
              exact ⟨run.1.symm,run.2.2.1.symm,run.2.2.2.1.symm,run.2.2.2.2.1.symm⟩
            · simp only [htp h,bne_self_eq_false,Bool.false_eq_true,show u32 0 = 0#u32 from rfl,
                ↓reduceIte,ok.injEq,Prod.mk.injEq,ite_self] at run
              exact ⟨run.1.symm,run.2.2.1.symm,run.2.2.2.1.symm,run.2.2.2.2.1.symm⟩
          obtain ⟨rfl,rfl,rfl,rfl⟩ := hr'
          exact ⟨[],[],.empty hzero .nil,⟨hr,by intro j hj; cases hj⟩,Writes.nil hw,
            rfl,rfl,by rw [List.append_nil]; exact hb⟩
        | @push k ts i hi hidx hs =>
          obtain ⟨hsub,hle,hpop⟩ := pop hidx (by omega)
          have hk' : u32 (k+1) ≠ 0#u32 := ne_of_gt (positive32 (by omega))
          have hi' : (u32 i.val).val = i.val := val32 (by omega)
          have hrec := ih (s := s) (k := k) (p := p) (b := b) (q := q) (u32 i.val)
            (by rw [hi']; exact i.isLt) (by rw [hi']; exact hi) hs hr hb
          simp only [hi',Fin.eta] at hrec
          apply ResultOf.map (f := fun h => Values.empty hzero h)
          apply hrec hw hl
          by_cases h : t.tag = types.TY_UNIT
          · simp only [h,bne_self_eq_false,Bool.false_eq_true,hk',↓reduceIte,hsub,hpop,hle,bind_tc_ok] at run
            exact run
          · simp only [htp h,bne_iff_ne,Ne.symm ty_unit_ne_prod,ne_eq,not_true_eq_false,
              hk',↓reduceIte,hsub,hpop,hle,bind_tc_ok] at run
            exact run
      · obtain ⟨hleft,hright,shape⟩ : ∃ (hl : t.left.val < cur.val) (hr : t.right.val < cur.val),
            let A := τ ⟨t.left.val,by omega⟩
            let B := τ ⟨t.right.val,by omega⟩
            (t.tag = types.TY_SUM ∧ τ ⟨cur.val,hc⟩ = .sum A B) ∨
            (t.tag = types.TY_PROD ∧ τ ⟨cur.val,hc⟩ = .prod A B) := by
          rcases (hwf.entry_wf ⟨cur.val,hc⟩).2.2.2 with ⟨_,h⟩ | ⟨a,b,h⟩ | ⟨a,b,h⟩
          · rw [h,Ty.bitSize] at ht; exact (hz (UScalar.eq_of_val_eq ht)).elim
          · exact ⟨a,b,.inl h⟩
          · exact ⟨a,b,.inr h⟩
        have hL := hleft.trans hc
        have hR := hright.trans hc
        let i : Fin len := ⟨_,hL⟩
        let j : Fin len := ⟨_,hR⟩
        let a := tys.val[t.left.val]'(hL.trans_le hwf.len_le_tys)
        let c := tys.val[t.right.val]'(hR.trans_le hwf.len_le_tys)
        obtain ⟨hnL,hgetL⟩ := get_entry tys t.left (hL.trans_le hwf.len_le_tys)
        obtain ⟨hnR,hgetR⟩ := get_entry tys t.right (hR.trans_le hwf.len_le_tys)
        change _ = ok a at hgetL
        change _ = ok c at hgetR
        have ha : a.bit_width.val = (τ i).bitSize := (hwf.entry_wf i).1
        have hc' : c.bit_width.val = (τ j).bitSize := (hwf.entry_wf j).1
        simp only [hz,↓reduceIte,show ¬ t.left ≥ cur from Nat.not_le_of_lt hleft,
          show ¬ t.right ≥ cur from Nat.not_le_of_lt hright,hnL,hnR,hgetL,hgetR,bind_tc_ok] at run
        unfold i at ha
        unfold j at hc'
        rcases shape with ⟨tag,shape⟩ | ⟨tag,shape⟩ <;> rw [shape] at ht hw hl ⊢
        · rcases next_bit hr with ⟨bit,hbit,hread⟩ | ⟨x,rr,err,hread,herr⟩
          · obtain ⟨m,hm,hm',hskip⟩ := skip_sum _ _ _ (τ i) (τ j) bit ha hc' ht
            let child := if bit then t.right else t.left
            have hchild : child.val < cur.val := by unfold child; split <;> assumption
            have hty : τ ⟨child.val,hchild.trans hc⟩ = (if bit then τ j else τ i) := by
              cases bit <;> rfl
            let n := skipCount (τ i) (τ j) bit
            have hsize : 1+n+(if bit then τ j else τ i).bitSize = t.bit_width.val := by
              rw [ht,Ty.bitSize]
              unfold n skipCount i j
              split <;> omega
            rw [← ht] at hl hw
            unfold Room at hw
            obtain ⟨h',hpush,hbuf⟩ := hb.push bit (by omega)
            obtain ⟨buf,hput,hwrite⟩ := emit_bit bit b q (by
              change Room b q 1; unfold Room; constructor <;> omega)
            obtain ⟨buf',hpad,hw'⟩ := pad n (by omega) buf (q+1) (by
              rw [List.length_replicate]; unfold Room; rw [hwrite.len]; constructor <;> omega)
            dsimp only at hput hpad
            rw [List.length_replicate] at hpad
            have hsel : (if u32 bit.toNat = 0#u32 then ok t.left else ok t.right) = ok child := by
              cases bit <;> rfl
            have hx : (if u32 bit.toNat = 0#u32 then ok a.bit_width else ok c.bit_width) =
                ok (if bit then c.bit_width else a.bit_width) := by cases bit <;> rfl
            unfold n at hpad
            simp only [tag,ty_sum_ne_prod,↓reduceIte,hm,hm',bind_tc_ok,bne_self_eq_false,
              Bool.false_eq_true,hread,Std.uncurry,show (reader (p+1)).error = .None from rfl,
              hpush,hput,List.length_singleton,hsel,hx,hskip,hpad] at run
            have hr' : Room d (p+1) 0 := hbit.room
            have hrec := ih child (hchild.trans hc) (by omega) hp hr' hbuf
              (q := q+1+n) (b := buf')
            rw [hty] at hrec
            apply ResultOf.sum hbit (hwrite.append hw')
            exact hrec (by unfold Room; rw [hw'.len,hwrite.len]; constructor <;> omega)
              (by rw [List.length_append,List.length_singleton]; omega) run
          · obtain ⟨m,hm,hm',_⟩ := skip_sum _ _ _ (τ i) (τ j) false ha hc' ht
            simp only [tag,ty_sum_ne_prod,↓reduceIte,hm,hm',bind_tc_ok,bne_self_eq_false,
              Bool.false_eq_true,hread,Std.uncurry,herr] at run
            cases run
        · rw [Ty.bitSize] at ht hw hl
          have hle : ¬ a.bit_width > t.bit_width := by
            change ¬ a.bit_width.val > t.bit_width.val; omega
          have hsub : core.num.U32.wrapping_sub t.bit_width a.bit_width = ok c.bit_width := by
            rw [sub32 (le_of_not_gt hle)]
            exact congrArg ok (eq32 (x := c.bit_width) (by omega)).symm
          simp only [tag,hle,hsub,bind_tc_ok,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at run
          unfold Room at hw
          by_cases hza : a.bit_width = 0#u32
          · have h0 : (τ i).bitSize = 0 := ha.symm.trans (congrArg UScalar.val hza)
            simp only [hza,↓reduceIte] at run
            exact ResultOf.map (ih t.right hR (by omega) hp hr hb
              (by unfold Room; constructor <;> omega) (by omega) run) (fun h => .pair (.empty h0 h))
          simp only [hza,↓reduceIte,bne_iff_ne] at run
          by_cases hzc : c.bit_width = 0#u32
          · have h0 : (τ j).bitSize = 0 := hc'.symm.trans (congrArg UScalar.val hzc)
            rw [if_neg (not_not.mpr hzc)] at run
            exact ResultOf.map (ih t.left hL (by omega) hp hr hb
              (by unfold Room; constructor <;> omega) (by omega) run) (Values.empty_right h0)
          rw [if_pos hzc] at run
          let idx := UScalar.cast .Usize (u32 k)
          have hv : idx.val = k := (U32.cast_Usize_val_eq _).trans (val32 (by omega))
          by_cases hfull : UScalar.cast .Usize (u32 k) ≥ Slice.len s
          · simp only [hfull,↓reduceIte,codec.BitReader.fail,reader,bind_tc_ok] at run
            cases run
          have hidx : idx.val < s.length := by
            change ¬ (Slice.len s).val ≤ idx.val at hfull
            rw [Slice.len_val] at hfull; omega
          have hadd : core.num.U32.wrapping_add (u32 k) 1#u32 = ok (u32 (k+1)) := by
            rw [u32_wrap_add]; congr 2; exact (BitVec.ofNat_add k 1).symm
          simp only [hfull,↓reduceIte,slice_update_ok s (UScalar.cast .Usize (u32 k)) t.right hidx,hadd,bind_tc_ok] at run
          have hp' : Pending τ (s.set idx t.right) (k+1) (τ j :: ts) :=
            .push j (by dsimp [j]; omega) (by
              have hs : idx.val < s.val.length := hidx
              rw [Slice.set_val_eq,hv,List.getElem?_set_self (by omega)]
              exact congrArg some (eq32 rfl))
              (hp.set idx t.right hv.ge)
          exact ResultOf.map (ih t.left hL (by omega) hp' hr hb
            (by rw [size_cons]; unfold j; unfold Room; constructor <;> omega)
            (by rw [size_cons]; unfold j; omega) run) Values.pair
    · simp only [codec.hash_compact_value_and_materialize_loop0.body.eq_def d tys
        (reader p) s (writer q) b state cur (u32 k) steps,hf,↓reduceIte] at run
      cases run

/-- A successful pass consumes exactly one compact value. The hash and
the padded cells belong to that same value, and other bits are preserved. -/
theorem hash_compact_value_and_materialize_refines {ty : Std.U32} {digest : Digest}
    (hwf : WfTyArena tys tmrs len τ) (ht : ty.val < len)
    (hr : Room d p 0) (hq : q < 2^32)
    (run : codec.hash_compact_value_and_materialize (reader p) d tys ty s (writer q) b =
      ok (.Ok digest,r,s',w,out)) :
    ∃ v : (τ ⟨ty.val,ht⟩).Sem,
      Reads d p (compactEncode v) ∧ r = reader (p + (compactEncode v).length) ∧
      Writes b q (padded v) out ∧ CellsMatch out q (encode v) ∧
      w = writer (q + (τ ⟨ty.val,ht⟩).bitSize) ∧ q + (τ ⟨ty.val,ht⟩).bitSize < 2^32 ∧
      toBytesList digest = (Simplicity.Merkle.valueHash v).toBytes := by
  obtain ⟨hn,hget⟩ := get_entry tys ty (ht.trans_le hwf.len_le_tys)
  let e := tys.val[ty.val]'(ht.trans_le hwf.len_le_tys)
  change _ = ok e at hget
  have he : e.bit_width.val = (τ ⟨ty.val,ht⟩).bitSize := (hwf.entry_wf ⟨ty.val,ht⟩).1
  let z : Std.U64 := ⟨(u64 q).bv + (UScalar.cast .U64 e.bit_width).bv⟩
  have hz : z.val = q + (τ ⟨ty.val,ht⟩).bitSize := by
    have hl := e.bit_width.hBounds
    change e.bit_width.val < 2^32 at hl
    change ((u64 q).bv + (UScalar.cast .U64 e.bit_width).bv).toNat = _
    rw [BitVec.toNat_add,UScalar.bv_toNat,UScalar.bv_toNat,U32.cast_U64_val_eq,
      val64 (by omega),Nat.mod_eq_of_lt (by omega),he]
  have hsum : core.num.U64.wrapping_add (writer q).pos (UScalar.cast .U64 e.bit_width) = ok z :=
    u64_wrap_add _ _
  simp only [codec.hash_compact_value_and_materialize,lift,slice_len_ok,hn,hget,
    hsum,bind_tc_ok,↓reduceIte] at run
  split at run
  · cases run
  rename_i hmax
  split at run
  · cases run
  split at run
  · cases run
  rename_i hend
  rw [gt_iff_lt,UScalar.lt_equiv,U32.cast_U64_val_eq,u32_max_val,hz] at hend
  have hbound : q + (τ ⟨ty.val,ht⟩).bitSize < 2^32 := by omega
  obtain ⟨fit,hfit,_⟩ := WP.spec_imp_exists (fits_total (Slice.len b) z)
  simp only [hfit,bind_tc_ok] at run
  cases fit
  · cases run
  have hroom := fits_iff.mp hfit
  rw [hz,Slice.len_val] at hroom
  have hw : Room b q ((τ ⟨ty.val,ht⟩).bitSize + size []) := by
    change Room b q ((τ ⟨ty.val,ht⟩).bitSize + 0)
    unfold Room; constructor <;> omega
  rw [gt_iff_lt,UScalar.lt_equiv,show codec.MAX_WITNESS_CELLS.val = 5242880 by unfold codec.MAX_WITNESS_CELLS; decide] at hmax
  have hlen : (τ ⟨ty.val,ht⟩).bitSize < 5242881 := by omega
  simp only [↓reduceIte,u64_wrap_add,u64_wrap_mul,bind_tc_ok] at run
  generalize hloop : codec.hash_compact_value_and_materialize_loop0 _ _ _ _ _ _ _ _ _ _ = res at run
  cases res with
  | div | fail => cases run
  | ok res =>
    obtain ⟨r1,s1,w1,b1,h1,done1⟩ := res
    simp only [bind_tc_ok,Std.uncurry] at run
    split at run
    · split at run
      · cases run
      split at run
      · rename_i hd
        subst done1
        split at run
        · cases run
        have ht' : ty.val + 0 < 2^32 := ty.hBounds
        obtain ⟨us,vs,ha,hread,hwrite,hr',hw',hbuf⟩ := traversal hwf _ ty ht ht'
          Pending.nil hr buffered_empty hw (by
            change 0 + ((τ ⟨ty.val,ht⟩).bitSize + 0) < 2^32; omega) hloop
        cases ha with
        | cons v tail =>
          cases tail
          simp only [List.append_nil,List.nil_append,padded_length] at hread hwrite hr' hw' hbuf
          obtain ⟨a,hf,hash⟩ := hbuf.finish (by have := compactEncode_length v; omega)
          simp only [hf,bind_tc_ok,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
          obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := run
          exact ⟨v,hread,hr',hwrite,padded_match hwrite.reads,hw',hbound,hash⟩
      · cases run
    · cases run

end SimplicityCore.Verification.Codec
