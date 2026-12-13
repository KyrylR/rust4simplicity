import SimplicityCore.Verification.JetsCodec

/-! Refinement for snapshot-based windows, variable shifts and wide equality. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open Simplicity (CoreJet WindowJet ShiftJet WordWidth BitWidth Ty wordPair)
open Simplicity.BitMachine (encode encode_length Cell)

namespace SimplicityCore.Verification.Jets

open simplicity_core jets.catalog jets.window

variable {cells : Slice Std.U8} {r w : Std.U32}

/-! ### Snapshot and copy -/

private theorem copy_refines (src dst : Slice Std.U8) (r w n : Std.U32)
    (hr : r.val + n.val ≤ min (8 * src.length) U32.max)
    (hw : w.val + n.val ≤ min (8 * dst.length) U32.max) :
    ∃ buf, jets.window.copy src r dst w n = ok (core.result.Result.Ok (), buf) ∧
      buf.length = dst.length ∧
      (∀ k, k < n.val → bitAt buf (w.val + k) = bitAt src (r.val + k)) ∧
      ∀ q, (q < w.val ∨ w.val + n.val ≤ q) → bitAt buf q = bitAt dst q := by
  let copied (buf : Slice Std.U8) (i : Nat) := buf.length = dst.length ∧
    (∀ k, k < i → bitAt buf (w.val + k) = bitAt src (r.val + k)) ∧
    ∀ q, (q < w.val ∨ w.val + n.val ≤ q) → bitAt buf q = bitAt dst q

  have hs : copy_loop src r dst w n 0#u32 ⦃ fun (res, buf) => res = .Ok () ∧ copied buf n.val ⦄ := by
    unfold copy_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => n.val - i.val) (inv := fun (buf, i) => copied buf i.val)
    · rintro ⟨buf, i⟩ ⟨hl, hb, hf⟩
      simp only [copy_loop.body]
      split
      · rename_i hi
        obtain ⟨j, hj, hjv⟩ := u32_succ_of_lt hi
        change i.val < n.val at hi
        obtain ⟨p, hp, hpv⟩ := wrapping_add_no_wrap (x := r) (y := i) (by omega)
        obtain ⟨q, hq, hqv⟩ := wrapping_add_no_wrap (x := w) (y := i) (by omega)
        obtain ⟨out, he, hlen, hbit, hframe⟩ := write_bit_of_bool (cells := buf) (w := q) (bitAt src p.val) (by omega)
        rw [cellsMatch_bit_iff] at hbit
        have hval : bitAt out q.val = bitAt src p.val := by cases h : bitAt src p.val <;> rw [h] at hbit <;> exact hbit

        simp only [hp, read_bit_refines, if_pos (show p.val < 8 * src.length by omega), hq, he, hj, bind_tc_ok, uncurry, WP.spec_ok]
        refine ⟨⟨hlen.trans hl, fun k hk => ?_, fun t ht => by rw [hframe t (by omega), hf t ht]⟩, by omega⟩
        by_cases h : k = i.val
        · rwa [h, ← hpv, ← hqv]
        · rw [hframe _ (by omega)]
          exact hb k (by omega)

      · exact (WP.spec_ok _).mpr ⟨rfl, hl, fun k hk => hb k (by
          change ¬i.val < n.val at *
          omega), hf⟩

    · exact ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩

  obtain ⟨⟨_, buf⟩, he, rfl, h⟩ := WP.spec_imp_exists hs
  exact ⟨buf, he, h⟩

private def fillByte (b : Bool) := if b then 255#u8 else 0#u8

private theorem filled (b : Bool) (k : Nat) (hk : k < 96) :
    bitAt (Array.repeat 12#usize (fillByte b)).to_slice k = b := by
  rw [bitAt, dif_pos (by
    change k / 8 < 12
    omega)]
  simp only [Array.to_slice, Array.repeat, List.getElem_replicate]
  cases b
  · exact BitVec.getLsbD_zero
  · change (BitVec.allOnes 8).getLsbD _ = true
    rw [BitVec.getLsbD_allOnes, decide_eq_true (by omega)]

private theorem snapshot {op : WindowOp} {n m start skip : Std.U32} {b : Bool} {cs : List Cell}
    (hr : r.val + n.val ≤ min (8 * cells.length) U32.max)
    (hw : w.val + m.val ≤ min (8 * cells.length) U32.max)
    (hl : jets.window.layout op n m cells r = ok (core.result.Result.Ok (start, skip, fillByte b)))
    (hn : start.val + n.val ≤ 96) (hm : skip.val + m.val ≤ 96)
    (post : ∀ out, (∀ k, k < m.val → bitAt out (w.val + k) =
      if start.val ≤ skip.val + k ∧ skip.val + k < start.val + n.val then
        bitAt cells (r.val + (skip.val + k - start.val)) else b) → CellsMatch out w.val cs) :
    Writes cells w (exec_window op n m cells r w) m.val cs := by
  let a := Array.repeat 12#usize (fillByte b)
  obtain ⟨mid, he, hlen, hb, hf⟩ := copy_refines cells a.to_slice r start n hr
    (le_min hn (hn.trans (by
      rw [u32_max_eq]
      decide)))
  change mid.length = 12 at hlen
  have back : (a.from_slice mid).to_slice = mid := by
    rw [Array.from_slice, dif_pos (show mid.val.length = (12#usize).val from hlen)]
    rfl

  obtain ⟨out, he', hlen', hb', hf'⟩ := copy_refines mid cells skip w m (by
    rw [hlen, u32_max_eq]
    omega) hw

  refine ⟨out,
    by simp only [exec_window, hl, Array.to_slice_mut, lift, bind_tc_ok, uncurry, he, back, he', a],
    hlen', post out fun k hk => ?_, hf'⟩
  rw [hb' k hk]
  split
  · rw [← hb _ (by omega), show start.val + (skip.val + k - start.val) = skip.val + k by omega]
  · rw [hf _ (by omega)]
    exact filled b _ (by omega)

private theorem word_bits {m : Nat} {x : (Ty.word m).Sem} {p : Nat} (h : CellsMatch cells p (encode x)) :
    ∀ k, k < 2^m → bitAt cells (p + k) = ((Ty.wordEquiv m).toFun x).getLsbD (2^m - 1 - k) :=
  (cellsMatch_word_iff ..).mp (by rwa [(Ty.wordEquiv m).left_inv])

private theorem pair_bits {m n : Nat} (a : (wordPair m n).Sem) {p : Nat} :
    CellsMatch cells p (encode a) ↔
      ∀ k, k < 2^m + 2^n → bitAt cells (p + k) =
        ((Ty.wordEquiv m).toFun a.1 ++ (Ty.wordEquiv n).toFun a.2).getLsbD (2^m + 2^n - 1 - k) := by
  rcases a with ⟨x, y⟩
  change CellsMatch cells p (encode x ++ encode y) ↔ _
  have left (k : Nat) : 2^m + 2^n - 1 - k - 2^n = 2^m - 1 - k := by omega
  have right (k : Nat) (h : 2^m ≤ k) : 2^m + 2^n - 1 - k = 2^n - 1 - (k - 2^m) := by omega

  constructor
  · intro h k hk
    have hy := h.append_right
    rw [encode_length, Ty.word_bitSize] at hy
    rw [BitVec.getLsbD_append]
    split
    · rw [show p + k = p + 2^m + (k - 2^m) by omega, word_bits hy _ (by omega), right k (by omega)]
    · rw [word_bits h.append_left _ (by omega), left]

  · intro h
    refine CellsMatch.append ?_ ?_
    · rw [← (Ty.wordEquiv m).left_inv x]
      refine (cellsMatch_word_iff ..).mpr fun k hk => ?_
      rw [h k (Nat.lt_add_right _ hk), BitVec.getLsbD_append, if_neg (by omega), left]
    · rw [encode_length, Ty.word_bitSize, ← (Ty.wordEquiv n).left_inv y]
      refine (cellsMatch_word_iff ..).mpr fun k hk => ?_
      rw [Nat.add_assoc, h _ (by omega), BitVec.getLsbD_append, if_pos (by omega),
        right _ (Nat.le_add_right ..), Nat.add_sub_cancel_left]

private theorem regroup_refines (m n : Nat) (a : (wordPair m n).Sem) (i o : Std.U32)
    (hi : i.val = (wordPair m n).bitSize) (ho : o.val = (wordPair n m).bitSize) (bound : 2^m + 2^n ≤ 96)
    (hr : r.val + i.val ≤ min (8 * cells.length) U32.max) (hw : w.val + o.val ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode a)) :
    Writes cells w (exec_window .Prefix i o cells r w) o.val (encode (WindowJet.regroup m n a)) := by
  simp only [Ty.bitSize, Ty.word_bitSize] at hi ho
  refine snapshot (start := 0#u32) (skip := 0#u32) (b := false) hr hw rfl
    (show 0 + i.val ≤ 96 by omega) (show 0 + o.val ≤ 96 by omega) fun out hb => (pair_bits _).mpr fun k hk => ?_
  simp only [show (0#u32).val = 0 by rfl, zero_add, Nat.zero_le, true_and, Nat.sub_zero] at hb
  rw [hb k (by omega), if_pos (by omega), (pair_bits a).mp hin k (by omega)]
  conv_rhs =>
    simp only [WindowJet.regroup, (Ty.wordEquiv _).right_inv]
    rw [BitVec.getLsbD_append]
    simp only [BitVec.getLsbD_extractLsb']
  split <;> rw [decide_eq_true (by omega), Bool.true_and] <;> congr 1 <;> omega

private theorem sub_val {a b : Std.U32} (h : b.val ≤ a.val) : (⟨a.bv - b.bv⟩ : Std.U32).val = a.val - b.val := by
  have := congrArg UScalar.val (ok.inj (sub32 h))
  rwa [val32 (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.hBounds)] at this

private theorem cut_refines (m n : Nat) (left : Bool) (x : (Ty.word m).Sem) (i o : Std.U32)
    (hi : i.val = (Ty.word m).bitSize) (ho : o.val = (Ty.word n).bitSize) (bound : 2^n ≤ 2^m ∧ 2^m ≤ 96)
    (hr : r.val + i.val ≤ min (8 * cells.length) U32.max) (hw : w.val + o.val ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x)) :
    Writes cells w (exec_window (if left then .Prefix else .Suffix) i o cells r w) o.val (encode (WindowJet.cut m n left x)) := by
  rw [Ty.word_bitSize] at hi ho
  let skip : Std.U32 := if left then 0#u32 else ⟨i.bv - o.bv⟩
  have hs : skip.val = if left then 0 else i.val - o.val := by
    cases left
    · exact sub_val (by omega)
    · rfl

  refine snapshot (start := 0#u32) (skip := skip) (b := false) hr hw (by cases left <;> rfl)
    (show 0 + i.val ≤ 96 by omega) (by
      rw [hs]
      split <;> omega) fun out hb => (cellsMatch_word_iff ..).mpr fun k hk => ?_
  simp only [show (0#u32).val = 0 by rfl, zero_add, Nat.zero_le, true_and, Nat.sub_zero, hs] at hb
  rw [hb k (by omega), if_pos (by split <;> omega), word_bits hin _ (by split <;> omega),
      BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
  congr 1
  split <;> omega

private def padOp : Bool → Option Bool → WindowOp
  | true, some false => .LeftLow
  | true, some true => .LeftHigh
  | false, some false => .RightLow
  | false, some true => .RightHigh
  | true, none => .LeftExtend
  | false, none => .RightExtend

private theorem pad_refines (m n : Nat) (left : Bool) (fill : Option Bool) (x : (Ty.word m).Sem) (i o : Std.U32)
    (hi : i.val = (Ty.word m).bitSize) (ho : o.val = (Ty.word n).bitSize) (bound : 2^m ≤ 2^n ∧ 2^n ≤ 96)
    (hr : r.val + i.val ≤ min (8 * cells.length) U32.max) (hw : w.val + o.val ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x)) :
    Writes cells w (exec_window (padOp left fill) i o cells r w) o.val (encode (WindowJet.pad m n left fill x)) := by
  rw [Ty.word_bitSize] at hi ho
  have pos : 0 < 2^m := Nat.two_pow_pos _
  let start : Std.U32 := if left then ⟨o.bv - i.bv⟩ else 0#u32
  let edge := ((Ty.wordEquiv m).toFun x).getLsbD (if left then 2^m - 1 else 0)
  have hs : start.val = if left then 2^n - 2^m else 0 := by
    cases left
    · rfl
    · exact (sub_val (by omega)).trans (by simp [hi, ho])

  have hl : jets.window.layout (padOp left fill) i o cells r = ok (.Ok (start, 0#u32, fillByte (fill.getD edge))) := by
    cases fill with
    | some b => cases left <;> cases b <;> rfl
    | none =>
      let off : Std.U32 := if left then 0#u32 else ⟨i.bv - (1#u32).bv⟩
      have hoff : off.val = if left then 0 else 2^m - 1 := by
        cases left
        · exact (sub_val (a := i) (b := 1#u32) (show 1 ≤ i.val by omega)).trans (by simp [hi])
        · rfl
      have hlt : off.val < 2^m := by
        rw [hoff]
        split <;> omega

      obtain ⟨p, hp, hpv⟩ := wrapping_add_no_wrap (x := r) (y := off) (by omega)
      have he : bitAt cells p.val = edge := by
        rw [hpv, word_bits hin _ hlt, hoff]
        congr 1
        split <;> omega
      have hb := read_bit_refines cells p
      rw [if_pos (by omega), he] at hb

      cases left <;> cases h : edge <;> simp only [h, off, Bool.false_eq_true, ↓reduceIte] at hp hb ⊢ <;>
        simp only [jets.window.layout, padOp, u32_wrap_sub, hp, hb, bind_tc_ok] <;> rfl

  refine snapshot hr hw hl (by
    rw [hs]
    split <;> omega) (show 0 + o.val ≤ 96 by omega) fun out hb =>
    (cellsMatch_word_iff ..).mpr fun k hk => ?_
  rw [hb k (by omega), hs, show (0#u32).val = 0 by rfl, zero_add]
  cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_setWidth,
    decide_eq_true (show 2^n - 1 - k < 2^n by omega), Bool.true_and, BitVec.getLsbD_append] <;> split
  all_goals first
    | (rw [word_bits hin _ (by omega)]
       split <;> try omega
       congr 1
       omega)
    | (split <;> try omega
       rw [BitVec.getLsbD_fill, decide_eq_true (by omega), Bool.and_true]
       rfl)

def windowOp : {A B : Ty} → WindowJet A B → WindowOp
  | _, _, .fullLeftShift _ | _, _, .fullRightShift _ | _, _, .leftmost _ => .Prefix
  | _, _, .rightmost _ => .Suffix
  | _, _, .leftPadLow _ => .LeftLow
  | _, _, .leftPadHigh _ => .LeftHigh
  | _, _, .rightPadLow _ => .RightLow
  | _, _, .rightPadHigh _ => .RightHigh
  | _, _, .leftExtend _ => .LeftExtend
  | _, _, .rightExtend _ => .RightExtend

theorem exec_window_refines {A B : Ty} (op : WindowJet A B) (a : A.Sem) (i o : Std.U32)
    (hi : i.val = A.bitSize) (ho : o.val = B.bitSize)
    (hr : r.val + i.val ≤ min (8 * cells.length) U32.max) (hw : w.val + o.val ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode a)) :
    Writes cells w (exec_window (windowOp op) i o cells r w) o.val (encode (op.eval a)) := by
  cases op with
  | fullLeftShift s | fullRightShift s => exact regroup_refines _ _ a i o hi ho (by cases s <;> decide) hr hw hin
  | leftmost s => exact cut_refines _ _ true a i o hi ho (by cases s <;> decide) hr hw hin
  | rightmost s => exact cut_refines _ _ false a i o hi ho (by cases s <;> decide) hr hw hin
  | leftPadLow s => exact pad_refines _ _ true (some false) a i o hi ho (by cases s <;> decide) hr hw hin
  | leftPadHigh s => exact pad_refines _ _ true (some true) a i o hi ho (by cases s <;> decide) hr hw hin
  | rightPadLow s => exact pad_refines _ _ false (some false) a i o hi ho (by cases s <;> decide) hr hw hin
  | rightPadHigh s => exact pad_refines _ _ false (some true) a i o hi ho (by cases s <;> decide) hr hw hin
  | leftExtend s => exact pad_refines _ _ true none a i o hi ho (by cases s <;> decide) hr hw hin
  | rightExtend s => exact pad_refines _ _ false none a i o hi ho (by cases s <;> decide) hr hw hin

/-! ### Shifts and rotations -/

def shiftOp : ShiftJet → ShiftOp
  | .leftShift => .Left
  | .leftShiftWith => .LeftWith
  | .rightShift => .Right
  | .rightShiftWith => .RightWith
  | .leftRotate => .RotateLeft
  | .rightRotate => .RotateRight

private theorem narrow_left {v : BitWidth} (x : v.Vec) (k : Nat) : ((x.setWidth 64) <<< k).setWidth v.bits = x <<< k := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := bits_le v
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, decide_eq_true hi,
    decide_eq_true (show i < 64 by omega), decide_eq_true (show i - k < 64 by omega), Bool.true_and]

private theorem narrow_right {v : BitWidth} (x : v.Vec) (k : Nat) : ((x.setWidth 64) >>> k).setWidth v.bits = x >>> k := by
  rw [← BitVec.setWidth_ushiftRight (bits_le v), BitVec.setWidth_setWidth_of_le _ (bits_le v), BitVec.setWidth_eq]

theorem shift_refines (op : ShiftJet) (v : BitWidth) (count : Std.U32) (x : v.Vec) (b : Bool) :
    ∃ y, jets.window.shift (shiftOp op) (width v) count (widen x) b = ok y ∧
      y.bv.setWidth v.bits = op.apply b count.val x := by
  have hv := bits_le v
  have hp : 0 < (width v).val := by cases v <;> decide
  have hn : width v ≠ 0#u32 := fun h => (Nat.ne_of_gt hp) (congrArg UScalar.val h)
  have hw : ¬ width v > 64#u32 := Nat.not_lt_of_ge hv
  have hm : (if b then jets.word.width_mask (width v) else ok 0#u64) = ok (widen (v := v) (BitVec.fill v.bits b)) := by
    cases b <;> cases v <;> rfl
  obtain ⟨k, hk, hkv⟩ := u32_rem_ok count hp
  have hlt : k.val < v.bits := hkv.trans_lt (Nat.mod_lt _ hp)
  rw [width_val] at hkv

  cases op <;> simp only [shiftOp, jets.window.shift, if_neg hn, if_neg hw, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, hk, hm, lift,
      ShiftJet.apply]
  case leftRotate | rightRotate =>
    split
    · rename_i h
      have hz : count.val % v.bits = 0 := hkv.symm.trans (congrArg UScalar.val h)
      refine ⟨_, rfl, ?_⟩
      simp only [BitVec.rotateLeft_def, BitVec.rotateRight_def, hz, Nat.sub_zero, BitVec.shiftLeft_zero, BitVec.ushiftRight_zero,
        BitVec.shiftLeft_eq_zero (le_refl v.bits), BitVec.ushiftRight_eq_zero (le_refl v.bits),
        BitVec.or_zero, widen, BitVec.setWidth_setWidth_of_le _ hv, BitVec.setWidth_eq]

    · rename_i h
      have hk0 : k.val ≠ 0 := fun he => h (UScalar.eq_of_val_eq he)
      obtain ⟨d, hd, hdv⟩ := u32_sub_ok (x := width v) (y := k) hlt.le
      rw [width_val] at hdv
      obtain ⟨s, hs, hsv⟩ := u32_rem_ok d (y := 64#u32) (by decide)
      change s.val = d.val % 64 at hsv
      rw [Nat.mod_eq_of_lt (by omega), hdv] at hsv

      simp only [hd, hs, bind_tc_ok, u64_shl_ok _ k (by omega), u64_shr_ok _ k (by omega),
        u64_shl_ok _ s (by omega), u64_shr_ok _ s (by omega)]
      refine ⟨_, rfl, ?_⟩
      simp only [UScalar.bv_or, BitVec.setWidth_or, widen, BitVec.rotateLeft_def, BitVec.rotateRight_def, hsv,
          hkv, BitVec.shiftLeft_eq,
          BitVec.ushiftRight_eq]
      congr 1 <;> first | exact narrow_left x _ | exact narrow_right x _

  all_goals
    split
    · refine ⟨_, rfl, ?_⟩
      simp only [widen, BitVec.setWidth_setWidth_of_le _ hv, BitVec.setWidth_eq,
        BitVec.shiftLeft_eq_zero (show v.bits ≤ count.val from ‹_›), BitVec.ushiftRight_eq_zero (show v.bits ≤ count.val from ‹_›),
        BitVec.zero_xor]

    · have hlt' : count.val < 64 := Nat.lt_of_lt_of_le (Nat.lt_of_not_ge ‹_›) hv
      simp only [u64_shl_ok _ count hlt', u64_shr_ok _ count hlt', bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [UScalar.bv_xor, widen, ← BitVec.setWidth_xor (k := 64), BitVec.setWidth_xor (k := v.bits),
        BitVec.shiftLeft_eq, BitVec.ushiftRight_eq, BitVec.setWidth_setWidth_of_le _ hv, BitVec.setWidth_eq]
      congr 1
      first | exact narrow_left (v := v) _ _ | exact narrow_right (v := v) _ _

open Simplicity.ShiftJet (countExp args)

private theorem read_count {m : Nat} (a : (Ty.word m).Sem) (bits : Std.U32)
    (hbits : bits.val = 2^m) (hle : bits.val ≤ 32)
    (hr : r.val + bits.val ≤ min (8 * cells.length) U32.max) (hin : CellsMatch cells r.val (encode a)) :
    ∃ k, jets.read_be cells r bits = ok (core.result.Result.Ok k) ∧ k.val = ((Ty.wordEquiv m).toFun a).toNat := by
  obtain ⟨_, he, hs⟩ := read_be_refines cells r bits hle
  obtain ⟨k, rfl, hb⟩ := (if_pos hr).mp hs
  refine ⟨k, he, ?_⟩

  rw [← BitVec.toNat_setWidth_of_le (show 2^m ≤ 32 by omega)]
  refine congrArg BitVec.toNat (BitVec.eq_of_getLsbD_eq fun j hj => ?_)
  change j < 32 at hj
  change k.bv.getLsbD j = (((Ty.wordEquiv m).toFun a).setWidth 32).getLsbD j
  rw [hb j hj, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and, hbits]
  split
  · rw [show r.val + 2^m - 1 - j = r.val + (2^m - 1 - j) by omega, word_bits hin _ (by omega)]
    congr 1
    omega
  · exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

theorem exec_shift_refines (op : ShiftJet) (v : WordWidth) (a : (ShiftJet.input v op.withFill).Sem)
    (hr : r.val + (ShiftJet.input v op.withFill).bitSize ≤ min (8 * cells.length) U32.max)
    (hw : w.val + v.bit.word.bitSize ≤ min (8 * cells.length) U32.max) (hin : CellsMatch cells r.val (encode a)) :
    Writes cells w (exec_shift (shiftOp op) (width v.bit) cells r w) v.bit.word.bitSize (encode (op.eval v a)) := by
  rw [Ty.word_bitSize] at hw ⊢
  have run (pos : Std.U32) (b : Bool) (a : (args v).Sem)
      (hr : pos.val + (args v).bitSize ≤ min (8 * cells.length) U32.max) (hin : CellsMatch cells pos.val (encode a)) :
      Writes cells w (do
        let bits ← if width v.bit ≤ 16#u32 then ok 4#u32 else ok 8#u32
        let amt ← jets.read_be cells pos bits
        match amt with
        | core.result.Result.Ok k =>
          let start ← core.num.U32.wrapping_add pos bits
          let arg ← jets.word.read_uint cells start (width v.bit)
          match arg with
          | core.result.Result.Ok x =>
            let out ← jets.window.shift (shiftOp op) (width v.bit) k x b
            jets.word.write_uint cells w (width v.bit) out
          | core.result.Result.Err e => ok (core.result.Result.Err e, cells)
        | core.result.Result.Err e => ok (core.result.Result.Err e, cells)) v.bit.bits
        (encode (v.bit.write (op.apply b ((Ty.wordEquiv (countExp v)).toFun a.1).toNat (v.bit.read a.2)))) := by
    let bits := if width v.bit ≤ 16#u32 then 4#u32 else 8#u32
    have hb : (if width v.bit ≤ 16#u32 then ok 4#u32 else ok 8#u32) = ok bits := by
      unfold bits
      split <;> rfl
    have hbv : bits.val = 2^countExp v := by cases v <;> rfl
    simp only [Ty.bitSize, Ty.word_bitSize, ← hbv] at hr
    change pos.val + (bits.val + v.bit.bits) ≤ _ at hr

    obtain ⟨k, hk, hkv⟩ := read_count a.1 bits hbv (by
      unfold bits
      split <;> decide) (by omega) hin.append_left
    obtain ⟨p, hp, hpv⟩ := wrapping_add_no_wrap (x := pos) (y := bits) (by omega)
    have hx := hin.append_right
    rw [encode_length, Ty.word_bitSize, ← hbv, ← hpv] at hx
    obtain ⟨y, hy, hyv⟩ := shift_refines op v.bit k (v.bit.read a.2) b

    simp only [hb, hk, hp, read_uint_refines v.bit a.2 (by omega) hx, hy, bind_tc_ok]
    rw [← hkv, ← hyv]
    exact write_uint_refines v.bit y hw

  cases op <;> simp only [exec_shift, shiftOp, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] <;> try exact run r false a hr hin

  all_goals
    rcases a with ⟨c, args⟩
    change r.val + (1 + (ShiftJet.args v).bitSize) ≤ _ at hr
    obtain ⟨p, hp, hpv⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32) (show r.val + 1 ≤ U32.max by omega)
    change p.val = r.val + 1 at hpv
    have ha := hin.append_right
    rw [encode_length, show (Ty.word 0).bitSize = 1 from rfl, ← hpv] at ha
    have hc := (cellsMatch_bit_iff cells r.val c).mp hin.append_left
    have he : decide ((if CoreJet.toBit c then 1#u8 else 0#u8) = 1#u8) = CoreJet.toBit c := by cases c <;> rfl
    simp only [read_bit_refines, if_pos (show r.val < 8 * cells.length by omega), hc, hp, he, bind_tc_ok]
    exact run p (CoreJet.toBit c) args (by omega) ha

/-! ### Equality of two 256-bit words -/

private theorem eq_loop (x y : Array Std.U32 8#usize) :
    ∃ d, exec_eq_256_loop x y 0#u32 0#usize = ok d ∧ (d = 0#u32 ↔ toHash256 x = toHash256 y) := by
  let same (k : Nat) (h : k < 8) :=
    (x.val[k]'(Nat.lt_of_lt_of_eq h x.property.symm)).bv =
    (y.val[k]'(Nat.lt_of_lt_of_eq h y.property.symm)).bv

  have all : (∀ k (h : k < 8), same k h) ↔ toHash256 x = toHash256 y := by
    simp only [toHash256, Simplicity.Hash256.mk.injEq]
    exact ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
        h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩,
      fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ k hk => match k with
        | 0 => h0
        | 1 => h1
        | 2 => h2
        | 3 => h3
        | 4 => h4
        | 5 => h5
        | 6 => h6
        | 7 => h7⟩

  have hz (d : Std.U32) : d = 0#u32 ↔ d.bv = 0#32 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  have step (d a b : Std.U32) : (d ||| (a ^^^ b)).bv = 0#32 ↔ d.bv = 0#32 ∧ a.bv = b.bv := by
    change (d.bv ||| (a.bv ^^^ b.bv) : BitVec 32) = 0#32 ↔ _
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

  exact WP.spec_imp_exists <| by
    unfold exec_eq_256_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val)
      (inv := fun (d, i) => d.bv = 0#32 ↔ ∀ k (h : k < 8), k < i.val → same k h)
    · rintro ⟨d, i⟩ ih
      dsimp only [exec_eq_256_loop.body] at ih ⊢
      split
      · rename_i hi
        have hlt : i.val < 8 := hi
        obtain ⟨j, hj, hjv⟩ := usize_add_ok (x := i) (y := 1#usize) (usize_small_le_max (show i.val + 1 ≤ 4294967295 by omega))
        change j.val = i.val + 1 at hjv
        simp only [array_index_eq x i hi, array_index_eq y i hi, hj, lift, bind_tc_ok, WP.spec_ok, step, ih]
        refine ⟨⟨fun ⟨prev, cur⟩ k hk h => if hki : k = i.val then hki ▸ cur else prev k hk (by omega),
          fun h => ⟨fun k hk hki => h k hk (by omega), h i.val hlt (by omega)⟩⟩, by omega⟩

      · rename_i hi
        change ¬i.val < 8 at hi
        simp only [WP.spec_ok, hz, ih, ← all]
        exact ⟨fun h k hk => h k hk (by omega), fun h k hk _ => h k hk⟩

    · exact iff_of_true rfl fun _ _ h => (Nat.not_lt_zero _ h).elim

theorem exec_eq_256_refines (x y : (Ty.word 8).Sem)
    (hr : r.val + 512 ≤ min (8 * cells.length) U32.max) (hw : w.val + 1 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x ++ encode y)) :
    Writes cells w (exec_eq_256 cells r w) 1
      (encode (CoreJet.ofBit (decide (CoreJet.toHash256 x = CoreJet.toHash256 y)))) := by
  obtain ⟨p, hp, hpv⟩ := wrapping_add_no_wrap (x := r) (y := 256#u32) (show r.val + 256 ≤ U32.max by omega)
  change p.val = r.val + 256 at hpv
  have hy := hin.append_right
  rw [encode_length, Ty.word_bitSize, show 2^8 = 256 by rfl, ← hpv] at hy
  obtain ⟨u, hu, hux⟩ := read_u32s_8_of_match (by omega) hin.append_left
  obtain ⟨v, hv, hvy⟩ := read_u32s_8_of_match (by omega) hy

  obtain ⟨d, hd, he⟩ := eq_loop u v
  rw [hux, hvy] at he
  have h := write_bit_of_bool (decide (CoreJet.toHash256 x = CoreJet.toHash256 y)) hw
  simp only [exec_eq_256, hu, hp, hv, hd, bind_tc_ok, he]
  split <;> rename_i heq <;> simp only [heq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h

end SimplicityCore.Verification.Jets
