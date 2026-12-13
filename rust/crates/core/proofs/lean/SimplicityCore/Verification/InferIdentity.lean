import SimplicityCore.Verification.BitMachine
import SimplicityCore.Verification.CodecDecode
import SimplicityCore.Verification.Infer

/-! A nonempty program that crosses every interface, starting at byte 0x20. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Jets SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Types SimplicityCore.Verification.Node SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.BitMachine (PayloadsWf)
open Simplicity (Ty Term CoreJet)
open Simplicity.BitMachine (encode)
open simplicity_core
open SimplicityCore.Verification.Infer SimplicityCore.Verification.Analysis SimplicityCore.Verification.BitMachine

namespace SimplicityCore.Verification.Infer.Identity

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-! ### Program fixture and bit-stream helpers -/

def one {α : Type} (a : α) : Slice α := ⟨[a], usize_small_le_max (n := 1) (by decide)⟩
def empty {α : Type} : Slice α := ⟨[], Nat.zero_le _⟩
def program : Bytes := one 32#u8
def iden : codec.WireNode := ⟨8#u32, 0#u32, 0#u32⟩
def scratch := one 0#u32

private theorem here {α : Type} (a : α) (i : Std.Usize) (h : i.val = 0) : Slice.index_usize (one a) i = ok a :=
  slice_index_eq (one a) h Nat.zero_lt_one

private theorem update {α : Type} (a b : α) (i : Std.Usize) (h : i.val = 0) : Slice.update (one a) i b = ok (one b) := by
  rw [slice_update_ok (one a) i b (h ▸ Nat.zero_lt_one)]
  exact congrArg ok (Subtype.ext (by
    rw [Slice.set_val_eq, h]
    rfl))

private theorem at_zero {α : Type} (a : α) : ¬ UScalar.cast .Usize 0#u32 ≥ Slice.len (one a) := by
  rw [ge_iff_le, UScalar.le_equiv, U32.cast_Usize_val_eq, Slice.len_val]
  exact Nat.not_le_of_lt Nat.zero_lt_one

private theorem fits_false {n : Std.Usize} {p : Std.U64} (h : 8*n.val < p.val) : codec.fits n p = ok false := by
  obtain ⟨v, hv, _⟩ := WP.spec_imp_exists (fits_total n p)
  cases v with
  | false => exact hv
  | true => exact (Nat.not_le_of_lt h (fits_iff.mp hv)).elim

private theorem close (d : Bytes) (p k : Nat) (hp : p ≤ 6) (hk : k ≤ 2) (hd : p+k = 8*d.length)
    (h : Reads d p (Simplicity.Codec.field 0 k)) :
    codec.BitReader.close (reader p) d = ok (.Ok ()) := by
  have hr := read_field (by omega) (Nat.pow_pos (by decide)) h
  have hf := fits_ok (n := Slice.len d) (p := u64 p) (by
    rw [Slice.len_val, val64 (by omega)]
    omega)
  have hx := fits_false (n := Slice.len d) (p := u64 (p+8)) (by
    rw [Slice.len_val, val64 (by omega)]
    omega)
  have hle : u64 p ≤ u64 (2^64-9) := by
    rw [UScalar.le_equiv, val64 (by omega), val64 (by omega)]
    omega
  have hadd : core.num.U64.wrapping_add (u64 p) 8#u64 = ok (u64 (p+8)) := by
    rw [u64_wrap_add]
    congr 2
    exact (BitVec.ofNat_add p 8).symm
  have hpad : (⟨(0#u32).bv - (UScalar.cast .U32 (u64 p)).bv⟩ : Std.U32) &&& 7#u32 = u32 k := by
    rcases (show p = 0 ∧ k = 0 ∨ p = 6 ∧ k = 2 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

  unfold reader at hr ⊢
  simp only [codec.BitReader.close, slice_len_ok, bind_tc_ok, hf, show (core.num.U64.MAX - 8#u64) = ok (u64 (2^64-9)) from rfl,
    hle, hadd, hx, Bool.false_eq_true, ↓reduceIte, lift, u32_wrap_sub, hpad, hr, Std.uncurry, show u32 0 = 0#u32 from rfl]

private theorem read_pair {offset value : Nat} (room : Room program offset 2)
    (first : bitAt program offset = value.testBit 1)
    (second : bitAt program (offset + 1) = value.testBit 0) :
    Reads program offset (Simplicity.Codec.field value 2) := by
  refine ⟨room, fun j hj => ?_⟩
  change j < 2 at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact first
  · exact second

private theorem source_id : infer.src 0#u32 = ok 141#u32 := by
  unfold infer.src infer.PREDEFINED
  rfl

private theorem target_id : infer.tgt 0#u32 = ok 142#u32 := by
  rw [infer.tgt, source_id]
  rfl

private theorem one_within_limit : ¬ (1#u32 > codec.DAG_LEN_MAX) := by
  unfold codec.DAG_LEN_MAX
  decide

private theorem iden_live : iden.tag ≠ codec.HIDDEN := by
  unfold iden codec.HIDDEN
  decide

/-! ### Wire decoding witness -/

private theorem iden_tag : codec.read_tag (reader 1) program = ok (8#u32, reader 6) := by
  have ha : codec.BitReader.bits (reader 1) program 2#u32 = ok (1#u32, reader 3) :=
    bits_field (n := 2) (v := 1) (by decide) (by decide) (read_pair (by constructor <;> decide) rfl rfl)
  have hb : codec.BitReader.bits (reader 3) program 2#u32 = ok (0#u32, reader 5) :=
    bits_field (n := 2) (v := 0) (by decide) (by decide) (read_pair (by constructor <;> decide) rfl rfl)
  have hc : codec.BitReader.bits (reader 5) program 1#u32 = ok (0#u32, reader 6) :=
    bits_field (n := 1) (v := 0) (by decide) (by decide)
      ⟨by constructor <;> decide, fun j hj => by
        obtain rfl := Nat.lt_one_iff.mp hj
        rfl⟩

  simp only [codec.read_tag, ha, bind_tc_ok, Std.uncurry, global_simps, show (1#u32 <<< 3#u32) = ok 8#u32 from rfl,
    if_pos (show 8#u32 < 16#u32 by decide), hb, show (0#u32 <<< 1#u32) = ok 0#u32 from rfl,
    lift, show 8#u32 ||| 0#u32 = 8#u32 from rfl, if_pos (show 8#u32 < 12#u32 by decide), hc]

private theorem cast_zero : (UScalar.cast .Usize 0#u32).val = 0 := U32.cast_Usize_val_eq _
private theorem one_ok {α : Type} (a : α) : ¬ UScalar.cast .Usize 1#u32 > Slice.len (one a) := by
  rw [gt_iff_lt, UScalar.lt_equiv, U32.cast_Usize_val_eq, Slice.len_val]
  exact Nat.lt_irrefl 1

private theorem one_nonempty {α : Type} (a : α) : core.slice.Slice.is_empty (one a) = ok false := by
  simp only [core.slice.Slice.is_empty, slice_len_ok, bind_tc_ok]
  rw [decide_eq_false (fun he => Nat.one_ne_zero (by
    have hv := congrArg UScalar.val he
    rwa [Slice.len_val] at hv))]

private theorem canon : codec.canonical (one iden) 1#u32 scratch = ok (.Ok (), scratch) := by
  have hl : codec.canonical_loop (one iden) 1#u32 scratch 1#u32 0#u32 3#u32 = ok (.Ok (), scratch) := by
    rw [codec.canonical_loop, loop.eq_1]
    simp only [codec.canonical_loop.body.eq_def _ _ (one 0#u32) 1#u32 0#u32 3#u32, if_pos (show 3#u32 > 0#u32 by decide),
      show (3#u32 - 1#u32) = ok 2#u32 from rfl, show core.num.U32.wrapping_sub 1#u32 1#u32 = ok 0#u32 from rfl,
      bind_tc_ok, lift, slice_len_ok, scratch, at_zero, ↓reduceIte, here _ _ cast_zero, show (0#u32 >>> 2#u32) = ok 0#u32 from rfl,
      global_simps, iden]
    rfl

  simp only [codec.canonical,
      if_neg (show (1#u32) ≠ 0#u32 by decide), if_neg one_within_limit,
    lift, slice_len_ok, bind_tc_ok, scratch, one_ok, one_nonempty, Bool.false_eq_true, ↓reduceIte,
    show core.num.U32.wrapping_sub 1#u32 1#u32 = ok 0#u32 from rfl, at_zero, here _ _ cast_zero,
    iden_live, show (0#u32 <<< 2#u32) = ok 0#u32 from rfl,
    update _ _ _ (show (0#usize).val = 0 from rfl), show core.num.U32.wrapping_mul 1#u32 3#u32 = ok 3#u32 from rfl]
  exact hl

private theorem iden_record :
    codec.decode_record (reader 1) program .Expression (.Core false) 0#u32 empty 0#u32 = ok (.Ok iden, reader 6, empty, 0#u32) := by
  rw [codec.decode_record.eq_def, iden_tag]
  rfl

private theorem edges : codec.check_edges (one iden) 0#u32 iden = ok (.Ok ()) := by
  unfold codec.check_edges codec.IDEN iden
  rfl

private theorem decode :
    codec.decode_wire_dag program .Expression false (one iden) empty scratch = ok (.Ok (1#u32, 0#u32), one iden, empty, scratch) := by
  have hcount : codec.decode_natural (reader 0) program = ok (.Ok 1#u32, reader 1) :=
    decode_natural_refines (v := 1) (by decide) (by decide) ⟨by constructor <;> decide, fun j hj => by
        obtain rfl := Nat.lt_one_iff.mp hj
        rfl⟩

  have hread : codec.decode_profile_loop program .Expression (.Core false) (one iden) empty (reader 1) 1#u32 1#u32 0#u32 =
      ok (one iden, empty, reader 6, 0#u32) := by
    rw [codec.decode_profile_loop, loop.eq_1]
    simp only [codec.decode_profile_loop.body.eq_def _ _ _ _ (one iden) _ _ 1#u32 _, if_pos (show 1#u32 > 0#u32 by decide),
      show (1#u32 - 1#u32) = ok 0#u32 from rfl, show core.num.U32.wrapping_sub 1#u32 1#u32 = ok 0#u32 from rfl,
      bind_tc_ok, lift, slice_len_ok, at_zero, ↓reduceIte, iden_record, edges, Std.uncurry, update _ _ _ cast_zero]
    rw [loop.eq_1]
    rfl

  have hclose := close program 6 2 (by decide) (by decide) rfl
    (read_pair (by constructor <;> decide) rfl rfl)

  simp only [codec.decode_wire_dag, codec.decode_profile, show codec.BitReader.new 0#u64 = ok (reader 0) from rfl,
    hcount, Std.uncurry, bind_tc_ok, if_neg (show (1#u32) ≠ 0#u32 by decide),
    if_neg one_within_limit,
    show core.num.U32.wrapping_mul 1#u32 2#u32 = ok 2#u32 from rfl,
    reserve_ok (d := program) (p := 1) (w := 2#u32) (by constructor <;> decide),
    lift, slice_len_ok, one_ok, show ¬ UScalar.cast .Usize 1#u32 > Slice.len scratch from one_ok _,
    ↓reduceIte, hread, show (reader 6).error = .None from rfl, canon, hclose]

/-! ### Type inference witness -/

private abbrev Vars := Slice infer.Var
private def setVar (v : Vars) (i : Std.U32) (x : infer.Var) := v.set (UScalar.cast .Usize i) x
@[simp] private theorem setVar_length (v i x) : (setVar v i x).length = v.length := Slice.set_length ..

private theorem set_ok {v : Vars} {i : Std.U32} (x : infer.Var) (h : i.val < v.length) : infer.set v i x = ok (setVar v i x) := by
  have hl : UScalar.cast .Usize i < Slice.len v := by rwa [UScalar.lt_equiv, U32.cast_Usize_val_eq, Slice.len_val]
  simp only [infer.set, lift, slice_len_ok, bind_tc_ok, hl, ↓reduceIte]
  exact slice_update_ok _ _ _ (by rwa [U32.cast_Usize_val_eq])

private theorem get_ok {v : Vars} {i : Std.U32} (h : i.val < v.length) : infer.get v i = ok (v.val[i.val]'h) := by
  have hl : UScalar.cast .Usize i < Slice.len v := by rwa [UScalar.lt_equiv, U32.cast_Usize_val_eq, Slice.len_val]
  simp only [infer.get, lift, slice_len_ok, bind_tc_ok, hl, ↓reduceIte, slice_index_eq _ (U32.cast_Usize_val_eq i) h]

private theorem get_set {v : Vars} {i : Std.U32} (x : infer.Var) (h : i.val < v.length) : infer.get (setVar v i x) i = ok x := by
  rw [get_ok ((setVar_length ..).symm ▸ h)]
  simp [setVar, Slice.set_val_eq]

private theorem get_other {v : Vars} {i j : Std.U32} {x : infer.Var} (y : infer.Var) (hi : i.val < v.length) (hne : j.val ≠ i.val)
    (h : infer.get v i = ok x) :
    infer.get (setVar v j y) i = ok x := by
  rw [get_ok hi] at h
  rw [get_ok ((setVar_length ..).symm ▸ hi)]
  simpa only [setVar, Slice.set_val_eq, U32.cast_Usize_val_eq, List.getElem_set_ne hne] using h

private theorem slot_lt {v : Vars} {i : Std.U32} (hv : v.length = 147) (hi : i.val < 147 := by decide) :
    i.val < v.length := hv.symm ▸ hi

private def freeVar : infer.Var := ⟨141#u32, 0#u32, infer.FREE, 0#u32, 0#u32, infer.WHITE⟩
private def aliasVar : infer.Var := { infer.EMPTY_VAR with parent := 141#u32 }

private theorem find_self {v : Vars} {x : infer.Var} (h : infer.get v 141#u32 = ok x) (hx : x.parent = 141#u32) (k : Nat)
    (hk : k+1 < 2^32) :
    infer.find_loop v 141#u32 (u32 (k+1)) = ok (141#u32, v) := by
  rw [infer.find_loop, loop.eq_1]
  simp only [infer.find_loop.body.eq_def v 141#u32 (u32 (k+1)), positive32 hk, ↓reduceIte, dec32 hk, bind_tc_ok, h, hx]

private theorem constrain {v : Vars} (hv : v.length = 147) :
    ∃ v', infer.constrain (.Core false) v scratch (one iden) 0#u32 iden = ok (.Ok (), v', scratch) ∧
      v'.length = 147 ∧ infer.get v' 141#u32 = ok freeVar ∧ infer.get v' 142#u32 = ok aliasVar := by
  let v1 := setVar v 141#u32 freeVar
  have hi := slot_lt (i := 141#u32) hv
  have hv1 : v1.length = 147 := by simp [v1, hv]
  have hj := slot_lt (i := 142#u32) hv1
  have hg := get_set freeVar hi
  have hf : infer.find v1 141#u32 = ok (141#u32, v1) := find_self hg rfl 31 (by decide)

  refine ⟨setVar v1 142#u32 aliasVar, ?_,
    by simp [hv1], get_other aliasVar (slot_lt hv1) (by decide) hg, get_set _ hj⟩

  simp only [infer.constrain, iden, source_id, target_id, bind_tc_ok, u32_wrap_add,
    show infer.init v 141#u32 infer.FREE 0#u32 0#u32 = ok v1 from set_ok _ hi,
    show infer.alias v1 142#u32 141#u32 = ok (setVar v1 142#u32 aliasVar) by
      rw [infer.alias, hf, bind_tc_ok]
      exact set_ok aliasVar hj]
  rfl

variable {ys : Slice types.TyEntry} {ms : Slice Digest} {len : Std.Usize} {root : Std.U32}
private def frozen : infer.Var := { freeVar with mark := 0#u32 }

private theorem freeze_one {v v1 v2 : Vars} {start old : Std.U32} {orig : infer.Var}
    (hfind : infer.find v start = ok (141#u32, v1)) (hlen : v1.length = 147) (hlen' : v2.length = 147)
    (hvisit : infer.visit v1 ys ms len empty root 141#u32 = ok (.Ok infer.WHITE, v2, ys, ms, len, empty, root))
    (hget : infer.get v2 141#u32 = ok frozen) (horig : infer.get v2 start = ok orig) (hst : start.val < 147) :
    infer.freeze v (one old) ys ms len empty root start =
      ok (.Ok (), setVar v2 start {orig with mark := 0#u32}, one 141#u32, ys, ms, len, empty, root) := by
  have hcast : UScalar.cast .U32 (Slice.len v1) = 147#u32 :=
    UScalar.eq_of_val_eq (by
      rw [UScalar.cast_val_eq, Slice.len_val, hlen]
      rfl)

  simp only [infer.freeze, one_nonempty, Bool.false_eq_true, ↓reduceIte, hfind, Std.uncurry,
    update _ _ _ (show (0#usize).val = 0 from rfl),
    bind_tc_ok, lift, slice_len_ok, hcast, show core.num.U32.wrapping_mul 147#u32 3#u32 = ok 441#u32 from rfl,
    show core.num.U32.wrapping_add 441#u32 1#u32 = ok 442#u32 from rfl]

  rw [infer.freeze_loop, loop.eq_1]
  simp only [infer.freeze_loop.body.eq_def _ _ _ _ _ _ _ _ 1#u32 442#u32, if_pos (show 442#u32 > 0#u32 by decide),
    show (442#u32 - 1#u32) = ok 441#u32 from rfl, show core.num.U32.wrapping_sub 1#u32 1#u32 = ok 0#u32 from rfl,
    bind_tc_ok, lift, slice_len_ok, at_zero, ↓reduceIte, here _ _ cast_zero, hvisit, Std.uncurry,
    bne_self_eq_false, Bool.false_eq_true, horig, hget, set_ok _ (by rwa [hlen'])]
  rfl

private theorem freeze_both {v : Vars} (hv : v.length = 147) (hf : infer.get v 141#u32 = ok freeVar)
    (ha : infer.get v 142#u32 = ok aliasVar) :
    ∃ v', infer.infer_types_for_loop1 v scratch empty ys ms len root 2#u32 2#u32 = ok (v', one 141#u32, empty, ys, ms, .Ok (), len) ∧
      infer.get v' 141#u32 = ok frozen ∧ (infer.get v' 142#u32 = ok {aliasVar with mark := 0#u32}) := by
  let v1 := setVar v 141#u32 frozen
  let v2 := setVar v1 142#u32 aliasVar
  have hi := slot_lt (i := 141#u32) hv
  have hv1 : v1.length = 147 := by simp [v1, hv]
  have hv2 : v2.length = 147 := by simp [v2, hv1]
  have hg : infer.GRAY = ok 4294967294#u32 := by
    unfold infer.GRAY
    rfl

  have visit1 : infer.visit v ys ms len empty root 141#u32 = ok (.Ok infer.WHITE, v1, ys, ms, len, empty, root) := by
    rw [infer.visit, hf, bind_tc_ok, hg, bind_tc_ok,
      if_neg (show ¬ freeVar.mark < 4294967294#u32 by
        unfold freeVar infer.WHITE
        decide),
      if_pos (show freeVar.kind = infer.FREE from rfl), set_ok _ hi, bind_tc_ok]
    rfl
  have g1 : infer.get v1 141#u32 = ok frozen := get_set frozen hi
  have f1 := freeze_one (old := 0#u32) (start := 141#u32) (find_self hf rfl 31 (by decide)) hv hv1 visit1 g1 g1 (by decide)
  have refreeze : setVar v1 141#u32 frozen = v1 := Subtype.ext (by simp [v1, setVar, Slice.set_val_eq])
  change infer.freeze v scratch ys ms len empty root 141#u32 =
    ok (.Ok (), setVar v1 141#u32 frozen, one 141#u32, ys, ms, len, empty, root) at f1
  rw [refreeze] at f1

  have ga : infer.get v1 142#u32 = ok aliasVar := get_other _ (slot_lt hv) (by decide) ha
  have set2 : infer.set v1 142#u32 aliasVar = ok v2 := set_ok _ (slot_lt hv1)
  have g2 := get_other aliasVar (j := 142#u32) (slot_lt hv1) (by decide) g1
  have ga2 : infer.get v2 142#u32 = ok aliasVar := get_set aliasVar (slot_lt hv1)

  have find2 : infer.find v1 142#u32 = ok (141#u32, v2) := by
    rw [infer.find, infer.find_loop, loop.eq_1]
    simp only [infer.find_loop.body.eq_def _ 142#u32 32#u32,
        if_pos (show 32#u32 > 0#u32 by decide), show (32#u32 - 1#u32) = ok 31#u32 from rfl,
      ga, bind_tc_ok, show aliasVar.parent = 141#u32 from rfl, if_neg (show (141#u32) ≠ 142#u32 by decide), g1,
      show {aliasVar with parent := frozen.parent} = aliasVar from rfl, set2]
    exact find_self g2 rfl 30 (by decide)
  have visit2 : infer.visit v2 ys ms len empty root 141#u32 = ok (.Ok infer.WHITE, v2, ys, ms, len, empty, root) := by
    rw [infer.visit, g2, bind_tc_ok, hg]
    rfl
  have f2 := freeze_one (old := 141#u32) find2 hv2 hv2 visit2 g2 ga2 (by decide)

  refine ⟨_, ?_, get_other _ (slot_lt hv2) (by decide) g2, get_set _ (slot_lt hv2)⟩
  rw [infer.infer_types_for_loop1, loop.eq_1]
  simp only [infer.infer_types_for_loop1.body.eq_def 2#u32 _ _ _ _ _ _ _ 2#u32, if_pos (show 2#u32 > 0#u32 by decide),
    show (2#u32 - 1#u32) = ok 1#u32 from rfl, show core.num.U32.wrapping_sub 2#u32 2#u32 = ok 0#u32 from rfl,
    show (0#u32 >>> 1#u32) = ok 0#u32 from rfl, source_id, bind_tc_ok, lift,
    show core.num.U32.wrapping_add 141#u32 (0#u32 &&& 1#u32) = ok 141#u32 from rfl, f1, Std.uncurry]

  rw [loop.eq_1]
  simp only [infer.infer_types_for_loop1.body.eq_def 2#u32 _ _ _ _ _ _ _ 1#u32, if_pos (show 1#u32 > 0#u32 by decide),
    show (1#u32 - 1#u32) = ok 0#u32 from rfl, show core.num.U32.wrapping_sub 2#u32 1#u32 = ok 1#u32 from rfl,
    show (1#u32 >>> 1#u32) = ok 0#u32 from rfl, source_id, bind_tc_ok, lift,
    show core.num.U32.wrapping_add 141#u32 (1#u32 &&& 1#u32) = ok 142#u32 from rfl, f2, Std.uncurry]
  rw [loop.eq_1]
  rfl

def vars : Vars := ⟨List.replicate 147 infer.EMPTY_VAR, by
  rw [List.length_replicate]
  exact usize_small_le_max (by decide)⟩
def tys := one (⟨0#u32, 0#u32, 0#u32, 0#u32⟩ : types.TyEntry)
def tmrs := one (default : Digest)
def nodes := one (⟨0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32⟩ : node.Node)
def roots := one (⟨default, default, default, default⟩ : node.NodeRoots)

private theorem solve :
    ∃ v ys ms len,
    infer.infer_types_for (.Core false) (one iden) 1#u32 vars scratch empty tys tmrs = ok (.Ok len, v, one 141#u32, empty, ys, ms) ∧
      len.val = 1 ∧ WfTyArena ys ms len.val (fun _ => .unit) ∧ infer.get v 141#u32 = ok frozen ∧
        infer.get v 142#u32 = ok {aliasVar with mark := 0#u32} := by
  obtain ⟨v, hseed, hv⟩ := WP.spec_imp_exists (seed_total vars)
  change v.length = 147 at hv
  obtain ⟨v1, hc, hv1, hf, ha⟩ := constrain hv
  have hloop : infer.infer_types_for_loop0 (.Core false) (one iden) 1#u32 v scratch 1#u32 = ok (v1, scratch, .Ok ()) := by
    rw [infer.infer_types_for_loop0, loop.eq_1]
    simp only [infer.infer_types_for_loop0.body.eq_def _ _ _ _ _ 1#u32, if_pos (show 1#u32 > 0#u32 by decide),
      show (1#u32 - 1#u32) = ok 0#u32 from rfl, show core.num.U32.wrapping_sub 1#u32 1#u32 = ok 0#u32 from rfl,
      bind_tc_ok, lift, slice_len_ok, at_zero, ↓reduceIte, here _ _ cast_zero, edges, hc, Std.uncurry]
    rw [loop.eq_1]
    rfl

  obtain ⟨res, ys, ms, len, he, _, _, h⟩ := ty_push_unit_refines tys tmrs 0#usize _ (WfTyArena.empty _ _)
  cases res with
  | Err _ => exact (h.2.1 ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_le _⟩).elim
  | Ok _ =>
    obtain ⟨hlen, _, _, _, _, _, hw⟩ := h
    have hw' : WfTyArena ys ms len.val (fun _ => .unit) := by simpa [extendDenote] using hw
    obtain ⟨root, hr, _⟩ := WP.spec_imp_exists LEAF_total
    obtain ⟨v2, hf2, hg1, hg2⟩ := freeze_both (ys := ys) (ms := ms) (len := len) (root := root) hv1 hf ha

    refine ⟨v2, ys, ms, len, ?_, hlen, hw', hg1, hg2⟩
    have hsrc : infer.src 1#u32 = ok 147#u32 := by
      unfold infer.src infer.PREDEFINED
      rfl
    have hle : ¬ UScalar.cast .Usize 147#u32 > Slice.len vars := by
      rw [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, U32.cast_Usize_val_eq]
      exact Nat.lt_irrefl 147

    simp only [infer.infer_types_for,
        if_neg (show (1#u32) ≠ 0#u32 by decide), if_neg one_within_limit,
      hsrc, lift, bind_tc_ok, slice_len_ok, hle, one_ok, ↓reduceIte, canon, Std.uncurry, hseed, hloop, he, hr,
      show core.num.U32.wrapping_mul 1#u32 2#u32 = ok 2#u32 from rfl, hf2]

/-! ### Arena assembly and execution witness -/

def run :=
  infer.decode_and_build_arena program empty .Expression false empty (one iden) empty vars scratch empty scratch
    tys tmrs nodes roots empty

private theorem build :
    ∃ sizes vs map ys ms ns rs, run = ok (.Ok sizes, one iden, empty, vs, one 141#u32, empty, map, ys, ms, ns, rs, empty) ∧
      sizes.types.val = 1 ∧ sizes.nodes.val = 1 ∧
      ∃ si ti, WfNodeArena CoreJet.jetRoot coreJetId ys ms sizes.types.val (fun _ => .unit)
          ns rs sizes.nodes.val si ti (fun _ => .iden) ∧
        PayloadsWf (fun _ => .unit) ns sizes.nodes.val si ti (fun _ => (.iden : Term CoreJet .unit .unit)) empty program := by
  obtain ⟨vs, ys, ms, len, hsolve, hlen, hw, hg, hg'⟩ := solve
  obtain ⟨res, ns, rs, u, hpush, h⟩ :=
    node_push_iden_refines len 0#usize (WfNodeArena.empty CoreJet.jetRoot coreJetId hw nodes roots) 0#u32

  cases res with
  | Err _ =>
    exact (h.1 ⟨Nat.zero_lt_one.trans_eq hlen.symm, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_le _⟩).elim

  | Ok idx =>
    obtain ⟨_, hu, si, ti, terms, _, ⟨h0, hnd⟩, _, _, _, _, hd, wf⟩ := h
    have hu' : u.val = 1 := hu
    obtain rfl : terms = fun _ => (.iden : Term CoreJet .unit .unit) := funext fun i => by
      rw [show i = ⟨(0#usize).val, hu'.symm ▸ Nat.zero_lt_one⟩ from Fin.ext (by
        change i.val = 0
        omega)]
      exact eq_of_heq hd
    let m := one idx

    refine ⟨⟨1#u32, len, u, 0#u32⟩, vs, m, ys, ms, ns, rs, ?_, hlen, hu', si, ti, wf, ?_⟩
    · have hlive : infer.live scratch 0#u32 = ok 0#u32 := by
        simp only [infer.live, lift, slice_len_ok, bind_tc_ok, scratch,
            if_pos (show UScalar.cast .Usize 0#u32 < Slice.len (one 0#u32) from lt_of_not_ge (at_zero _)), here _ _ cast_zero]
      have ha : infer.append iden 0#u32 0#u32 (one iden) empty empty scratch program empty (reader 0) (writer 0) empty
        (one 141#u32) ys ms len nodes roots 0#usize =
          ok (.Ok idx, reader 0, writer 0, empty, one 141#u32, ns, rs, u) := by
            simp only [infer.append, iden, hlive, bind_tc_ok, hpush, Std.uncurry]
            rfl

      have hloop : infer.assemble_loop1 (one iden) 1#u32 empty program empty empty vs
        (one 141#u32) scratch ys ms nodes roots empty len 0#usize (reader 0) (writer 0) 1#u32 =
          ok (one 141#u32, m, ns, rs, empty, u, reader 0, writer 0, .Ok ()) := by
        rw [infer.assemble_loop1, loop.eq_1]
        simp only [infer.assemble_loop1.body.eq_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1#u32, if_pos (show 1#u32 > 0#u32 by decide),
          show (1#u32 - 1#u32) = ok 0#u32 from rfl, show core.num.U32.wrapping_sub 1#u32 1#u32 = ok 0#u32 from rfl, bind_tc_ok, lift,
          slice_len_ok,
          at_zero, show ¬ UScalar.cast .Usize 0#u32 ≥ Slice.len scratch from at_zero _, ↓reduceIte, here _ _ cast_zero,
          iden_live,
          ite_self, source_id, target_id, hg, hg', show frozen.mark = 0#u32 from rfl,
          ha, Std.uncurry,
          show Slice.update scratch (UScalar.cast .Usize 0#u32) idx = ok m from update _ _ _ cast_zero]
        rw [loop.eq_1]
        rfl

      have hclose := close empty 0 0 (by decide) (by decide) rfl ⟨by constructor <;> decide, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
      have hcore : core.slice.Slice.is_empty (empty : Slice Digest) = ok true := by
        simp only [core.slice.Slice.is_empty, slice_len_ok, bind_tc_ok]
        rw [decide_eq_true (UScalar.eq_of_val_eq (by
          rw [Slice.len_val]
          rfl))]

      simp only [run, infer.decode_and_build_arena, infer.decode_for_assembly, Bool.false_eq_true, ↓reduceIte, hcore, bind_tc_ok,
        decode, Std.uncurry, infer.infer_and_build_arena, infer.assemble, infer.valid_catalog, slice_len_ok,
        show Slice.len (empty : Slice Digest) = 0#usize from UScalar.eq_of_val_eq (by
          rw [Slice.len_val]
          rfl),
        jets.elements.ELEMENTS_JET_COUNT, jets.bitcoin.BITCOIN_JET_COUNT, if_neg (show (0#usize) ≠ 471#usize by decide),
        if_neg (show (0#usize) ≠ 428#usize by decide), hsolve, show codec.BitReader.new 0#u64 = ok (reader 0) from rfl,
        show codec.BitWriter.new 0#u64 = ok (writer 0) from rfl, hloop, hclose, lift]
      rfl

    · have hop (i : Fin u.val) (hi : i.val < ns.length) : (ns.val[i.val]'hi).op = node.OP_IDEN := by
        simp only [show i.val = (0#usize).val by
          change i.val = 0
          omega, hnd]
      exact ⟨fun i hi _ hn => absurd (hop i hi ▸ hn) (by
        simp only [global_simps]
        decide),
             fun i hi _ _ _ _ hn => absurd (hop i hi ▸ hn) (by
        simp only [global_simps]
        decide)⟩

def bounds := one (⟨0#u32, 0#u32, 0#u32, 0#u32⟩ : analysis.NodeBounds)
def frames : Slice bit_machine.Frame := ⟨List.replicate 2 ⟨0#u32, 0#u32, 0#u32, 0#u32⟩,
  by
    rw [List.length_replicate]
    exact usize_small_le_max (by decide)⟩
def calls := one (⟨0#u32, 0#u32⟩ : bit_machine.CallStep)

theorem decode_infer_bounds_exec_nonvacuous :
    ∃ sizes vs map ys ms ns rs bs frame cells rf wf cs,
      run = ok (.Ok sizes, one iden, empty, vs, one 141#u32, empty, map, ys, ms, ns, rs, empty) ∧ sizes.nodes.val = 1 ∧
      WfTyArena ys ms sizes.types.val (fun _ => .unit) ∧ Function.Injective (fun _ : Fin sizes.types.val => Ty.unit) ∧
      analysis.compute_bounds_into ys sizes.types ns sizes.nodes (Array.to_slice jets.catalog.CORE_JET_COSTS) bounds =
        ok (.Ok (), bs) ∧
      bit_machine.exec_into ys sizes.types ns rs sizes.nodes 0#u32 empty program empty frames frames calls 6#u32 =
        ok (.Ok frame, cells, rf, wf, cs) ∧
      frame.start.val = 0 ∧ frame.cursor.val = 0 ∧ frame.«end».val = 0 := by
  obtain ⟨sizes, vs, map, ys, ms, ns, rs, hbuild, ht, hn, si, ti, hw, hp⟩ := build
  have hcap : sizes.nodes.val ≤ bounds.length := by
    rw [hn]
    exact le_rfl
  obtain ⟨bs, hcomp, hbs,
    href⟩ := compute_bounds_into_ok_of_fit hw coreJetCosts_wf bounds hcap (fun _ => ⟨by decide, by decide, by
      rw [u32_max_eq]
      decide⟩)

  have hroot : (0#u32).val < sizes.nodes.val := Nat.zero_lt_one.trans_eq hn.symm
  have hb : (0#u32).val < bs.length := hroot.trans_le (hcap.trans hbs.ge)
  have hbound : BoundsRefines CoreJet.jetCost (.iden : Term CoreJet .unit .unit) (bs.val[(0#u32).val]'hb) := href ⟨_, hroot⟩

  obtain ⟨res, htc, hc⟩ := total_cells_refines hw ⟨_, hroot⟩ hbound
  cases res with
  | Err _ => exact absurd hc.2 (by decide)
  | Ok tc =>
    obtain ⟨res, htf, hf⟩ := total_frames_refines hbound
    cases res with
    | Err _ =>
      apply absurd hf.2
      rw [u32_max_eq]
      decide
    | Ok tf =>
      have hcost : (bs.val[(0#u32).val]'hb).cost.val = 100 := hbound.cost.trans (by
        rw [u32_max_eq]
        decide)

      obtain ⟨res, cells, rf, wf, cs, hexec, heval⟩ :=
        exec_into_with_computed_bounds_of_cost CoreJetCompatible.coreJet hw hp 0#u32 hroot
          (Array.to_slice jets.catalog.CORE_JET_COSTS) coreJetCosts_wf
          bounds bs hcap hcomp _ (List.getElem?_eq_getElem hb) tc tf htc htf empty frames frames calls 6#u32 ()
          (fun _ h => (Nat.not_lt_zero _ h).elim)
          (by
            rw [hc.1]
            exact Nat.zero_le _)
          (by
            rw [hf.1]
            exact le_rfl)
          (by
            rw [hbound.max_stack]
            exact le_rfl)
          (by
            rw [hcost, u32_max_eq]
            decide)
          (by
            rw [hcost]
            decide)

      simp only [Simplicity.eval] at heval
      obtain ⟨frame, rfl, h1, h2, h3, _⟩ := heval
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hbuild, hn, hw.wf_ty, fun _ _ _ => Fin.ext (by omega), hcomp, hexec, h1, h2, h3⟩

end SimplicityCore.Verification.Infer.Identity
