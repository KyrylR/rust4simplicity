/- From typed inputs to the scalar evaluator and back to encoded cells.
All reads precede all writes, so no disjointness hypothesis is needed. -/
import SimplicityCore.Verification.JetsCells
import SimplicityCore.Verification.JetsWord

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open Simplicity (BitWidth Inputs Operands WordJet CoreJet Ty)
open Simplicity.BitMachine (encode encode_length Cell)

namespace SimplicityCore.Verification.Jets

open simplicity_core jets.word jets.catalog

variable {cells : Slice Std.U8} {r w : Std.U32} {v : BitWidth}

private theorem valid (v : BitWidth) : valid_width (width v) = ok true := by cases v <;> rfl

theorem read_uint_refines (v : BitWidth) (x : v.word.Sem)
    (hr : r.val + v.bits ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode x)) :
    read_uint cells r (width v) = ok (core.result.Result.Ok (widen (v.read x))) := by
  have hbits : ∀ k, k < v.bits →
      bitAt cells (r.val + k) = (v.read x).getLsbD (v.bits - 1 - k) := by
    apply (cellsMatch_word_iff cells r.val v.exp (v.read x)).mp
    rwa [BitWidth.read, (Ty.wordEquiv _).left_inv]
  unfold read_uint
  rw [valid, bind_tc_ok, if_pos rfl]
  split
  · rename_i h64
    have hv : v.bits = 64 := congrArg UScalar.val h64
    obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := r) (y := 32#u32)
      (by change r.val + 32 ≤ U32.max; omega)
    change p.val = r.val + 32 at hp'
    obtain ⟨_, hh, hhi⟩ := read_u32_refines cells r
    obtain ⟨_, hl, hlo⟩ := read_u32_refines cells p
    rw [if_pos (by omega)] at hhi hlo
    obtain ⟨hi, rfl, hhi⟩ := hhi
    obtain ⟨lo, rfl, hlo⟩ := hlo
    simp only [hh, hp, hl, bind_tc_ok, lift, u64_shl_ok _ 32#u32 (by decide)]
    congr 2
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change j < 64 at hj
    change (((hi.bv.setWidth 64) <<< 32) ||| lo.bv.setWidth 64).getLsbD j =
      ((v.read x).setWidth 64).getLsbD j
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      decide_eq_true hj, Bool.true_and]
    by_cases hj' : j < 32
    · have h := hlo (31-j) (by omega)
      rw [show 31-(31-j) = j by omega, hp', show r.val + 32 + (31-j) = r.val + (63-j) by omega,
        hbits _ (by omega), show v.bits-1-(63-j) = j by omega] at h
      rw [h, decide_eq_true hj']; rfl
    · have h := hhi (63-j) (by omega)
      rw [show 31-(63-j) = j-32 by omega, hbits _ (by omega),
        show v.bits-1-(63-j) = j by omega] at h
      have hz : lo.bv.getLsbD j = false := BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hj')
      simp [hj', show j-32 < 64 by omega, h, hz]
  · rename_i h64
    have h32 : v.bits ≤ 32 := by
      cases v <;> first | decide | exact (h64 rfl).elim
    obtain ⟨_, he, hs⟩ := read_be_refines cells r (width v) h32
    rw [width_val, if_pos hr] at hs
    obtain ⟨y, rfl, hy⟩ := hs
    simp only [he, bind_tc_ok, lift]
    congr 2
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change j < 64 at hj
    change (y.bv.setWidth 64).getLsbD j = ((v.read x).setWidth 64).getLsbD j
    simp only [BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
    by_cases hj' : j < v.bits
    · rw [hy j (by omega), if_pos hj',
        show r.val + v.bits - 1 - j = r.val + (v.bits - 1 - j) by omega,
        hbits _ (by omega), show v.bits - 1 - (v.bits - 1 - j) = j by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hj')]
      by_cases hj32 : j < 32
      · rw [hy j hj32, if_neg hj']
      · exact BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hj32)

private theorem write_loop (n : Std.U32) (x : Std.U64)
    (hw : w.val + n.val ≤ min (8 * cells.length) U32.max) :
    ∃ buf, write_uint_loop cells w n x = ok (core.result.Result.Ok (), buf) ∧
      buf.length = cells.length ∧
      (∀ i, i < n.val → bitAt buf (w.val + i) = x.bv.getLsbD (n.val - 1 - i)) ∧
      ∀ q, (q < w.val ∨ w.val + n.val ≤ q) → bitAt buf q = bitAt cells q := by
  have hspec : write_uint_loop cells w n x ⦃ fun (res, buf) =>
      res = core.result.Result.Ok () ∧ buf.length = cells.length ∧
      (∀ i, i < n.val → bitAt buf (w.val + i) = x.bv.getLsbD (n.val - 1 - i)) ∧
      ∀ q, (q < w.val ∨ w.val + n.val ≤ q) → bitAt buf q = bitAt cells q ⦄ := by
    unfold write_uint_loop
    apply loop.spec_decr_nat (measure := fun (_, k, _) => k.val)
      (inv := fun (buf, k, y) => k.val ≤ n.val ∧ buf.length = cells.length ∧
        (∀ j, y.bv.getLsbD j = x.bv.getLsbD (n.val - k.val + j)) ∧
        (∀ i, k.val ≤ i → i < n.val → bitAt buf (w.val + i) = x.bv.getLsbD (n.val - 1 - i)) ∧
        ∀ q, (q < w.val ∨ w.val + n.val ≤ q) → bitAt buf q = bitAt cells q)
    · rintro ⟨buf, k, y⟩ ⟨hk, hlen, hy, hbits, hframe⟩
      unfold write_uint_loop.body
      dsimp only
      split
      · rename_i hpos
        obtain ⟨j, hj, hj'⟩ := u32_sub_ok (x := k) (y := 1#u32) hpos
        change 0 < k.val at hpos
        change j.val = k.val - 1 at hj'
        obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := w) (y := j) (by omega)
        obtain ⟨_, buf', he, hs⟩ := write_bit_refines buf p (UScalar.cast .U8 y)
        rw [if_pos (by omega)] at hs
        obtain ⟨rfl, hlen', hb, hf⟩ := hs
        simp only [hj, hp, he, bind_tc_ok, lift, uncurry, u64_shr_ok _ 1#u32 (by decide), WP.spec_ok]
        refine ⟨⟨by omega, hlen'.trans hlen, ?_, ?_, ?_⟩, by omega⟩
        · intro i
          change (y.bv >>> 1).getLsbD i = _
          rw [BitVec.getLsbD_ushiftRight, hy]; congr 1; omega
        · intro i hi hi'
          by_cases hij : i = j.val
          · rw [hij, ← hp', hb, ← u8_getLsbD_0_eq_mod]
            change (y.bv.setWidth 8).getLsbD 0 = _
            rw [BitVec.getLsbD_setWidth, decide_eq_true (by decide), Bool.true_and, hy]
            congr 1; omega
          · rw [hf _ (by omega), hbits i (by omega) hi']
        · intro q hq; rw [hf _ (by omega), hframe q hq]
      · rename_i h
        change ¬0 < k.val at h
        exact (WP.spec_ok _).mpr ⟨rfl, hlen, fun i hi => hbits i (by omega) hi, hframe⟩
    · exact ⟨le_rfl, rfl, by simp, fun i hi hi' => by omega, fun _ _ => rfl⟩
  obtain ⟨⟨_, buf⟩, he, rfl, hs⟩ := WP.spec_imp_exists hspec
  exact ⟨buf, he, hs⟩

abbrev Writer := Slice Std.U8 → Std.U32 →
  RustM (core.result.Result Unit jets.JetError × Slice Std.U8)

def Writes (cells : Slice Std.U8) (w : Std.U32)
    (act : RustM (core.result.Result Unit jets.JetError × Slice Std.U8))
    (n : Nat) (cs : List Cell) : Prop :=
  ∃ buf, act = ok (core.result.Result.Ok (), buf) ∧ buf.length = cells.length ∧
    CellsMatch buf w.val cs ∧
    ∀ q, (q < w.val ∨ w.val + n ≤ q) → bitAt buf q = bitAt cells q

/-- A failing jet returns its entire input buffer unchanged. -/
def JetResult {B : Ty} (cells : Slice Std.U8) (w : Std.U32)
    (act : RustM (core.result.Result Unit jets.JetError × Slice Std.U8)) : Option B.Sem → Prop
  | none => act = ok (core.result.Result.Err jets.JetError.Failed, cells)
  | some b => Writes cells w act B.bitSize (encode b)

theorem write_uint_refines (v : BitWidth) (x : Std.U64)
    (hw : w.val + v.bits ≤ min (8 * cells.length) U32.max) :
    Writes cells w (write_uint cells w (width v) x) v.bits (encode (v.write (x.bv.setWidth v.bits))) := by
  have run : ∃ buf, write_uint cells w (width v) x = ok (core.result.Result.Ok (), buf) ∧
      buf.length = cells.length ∧
      (∀ i, i < v.bits → bitAt buf (w.val + i) = x.bv.getLsbD (v.bits - 1 - i)) ∧
      ∀ q, (q < w.val ∨ w.val + v.bits ≤ q) → bitAt buf q = bitAt cells q := by
    unfold write_uint
    rw [valid, bind_tc_ok, if_pos rfl]
    split
    · rename_i h
      have hv : v.bits = 32 := congrArg UScalar.val h
      rw [hv] at hw ⊢
      obtain ⟨_, buf, he, hs⟩ := write_u32_refines cells w (UScalar.cast .U32 x)
      rw [if_pos hw] at hs
      obtain ⟨rfl, hl, hb, hf⟩ := hs
      refine ⟨buf, he, hl, fun i hi => ?_, hf⟩
      rw [hb i hi]
      change (x.bv.setWidth 32).getLsbD (31-i) = _
      rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and]
    · simp only [slice_len_ok, range_fits_refines, Slice.len_val, width_val, bind_tc_ok,
        decide_eq_true hw, ↓reduceIte]
      exact write_loop (width v) x hw
  obtain ⟨buf, he, hl, hb, hf⟩ := run
  refine ⟨buf, he, hl, (cellsMatch_word_iff _ _ _ _).mpr ?_, hf⟩
  intro i hi
  rw [hb i hi, BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and]

theorem write_two (f g : Writer) (k : Std.U32) {n : Nat} {a b : List Cell}
    (hw : w.val + (k.val + n) ≤ min (8 * cells.length) U32.max)
    (ha : a.length = k.val)
    (hf : Writes cells w (f cells w) k.val a)
    (hg : ∀ {buf : Slice Std.U8} {p : Std.U32}, p.val + n ≤ min (8 * buf.length) U32.max →
        Writes buf p (g buf p) n b) :
    Writes cells w (do
      let (res, buf) ← f cells w
      match res with
      | core.result.Result.Ok _ =>
        let p ← core.num.U32.wrapping_add w k
        g buf p
      | core.result.Result.Err _ => ok (res, buf)) (k.val + n) (a ++ b) := by
  obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := w) (y := k) (by omega)
  obtain ⟨mid, he, hl, hc, hframe⟩ := hf
  obtain ⟨out, he', hl', hc', hframe'⟩ :=
    hg (buf := mid) (p := p) (by rw [hl, hp']; omega)
  simp only [he, hp, bind_tc_ok, uncurry, he']
  refine ⟨out, rfl, hl'.trans hl, ?_, fun q hq => by rw [hframe' q (by omega), hframe q (by omega)]⟩
  have hcm : CellsMatch out w.val a :=
    hc.congr_range fun i hi => hframe' _ (by omega)
  exact hcm.append (by rwa [ha, ← hp'])

private theorem tagged (v : BitWidth) (b : Bool) (x : Std.U64)
    (hw : w.val + (1 + v.bits) ≤ min (8 * cells.length) U32.max) :
    Writes cells w (write_tagged cells w (width v) b x) (1 + v.bits)
      (encode (CoreJet.ofBit b) ++ encode (v.write (x.bv.setWidth v.bits))) := by
  simp only [write_tagged, show bit_of b = ok (if b then 1#u8 else 0#u8) by cases b <;> rfl, bind_tc_ok]
  exact write_two (fun buf p => jets.write_bit buf p (if b then 1#u8 else 0#u8))
    (fun buf p => write_uint buf p (width v) x) 1#u32 hw
    (by rw [encode_length]; rfl) (write_bit_of_bool b (by omega)) (write_uint_refines v x)

theorem write_output_refines {B : Ty} {out : Output} {b : B.Sem} (h : OutputMatches v out b)
    (hw : w.val + B.bitSize ≤ min (8 * cells.length) U32.max) :
    Writes cells w (write_output cells w (width v) out) B.bitSize (encode b) := by
  cases h with
  | bit b =>
    simp only [write_output, show bit_of b = ok (if b then 1#u8 else 0#u8) by cases b <;> rfl, bind_tc_ok]
    exact write_bit_of_bool b hw
  | word x =>
    simp only [Ty.word_bitSize] at hw ⊢
    exact write_uint_refines v x hw
  | tagged b x =>
    simp only [BitWidth.tagged, BitWidth.word, Ty.bitSize, Ty.word_bitSize] at hw ⊢
    exact tagged v b x hw
  | pair x y =>
    have hsz : v.pair.bitSize = v.bits + v.bits := by
      change (Ty.prod v.word v.word).bitSize = _
      rw [Ty.bitSize, BitWidth.word, Ty.word_bitSize]
    rw [hsz] at hw ⊢
    exact write_two (fun buf p => write_uint buf p (width v) x)
      (fun buf p => write_uint buf p (width v) y) (width v) hw
      (by simp only [encode_length, Ty.word_bitSize, width_val])
      (write_uint_refines v x (by omega)) (write_uint_refines v y)
  | lock b x hv =>
    subst v; cases b <;> exact tagged .w32 _ x hw
  | sequence b x =>
    have hs := write_two (cells := cells) (w := w)
      (fun buf p => jets.write_bit buf p 1#u8)
      (fun buf p => write_tagged buf p 16#u32 b x) 1#u32 (n := 1 + BitWidth.w16.bits) hw
      (a := encode (CoreJet.ofBit true)) rfl
      (write_bit_of_bool true (by change w.val + 18 ≤ _ at hw; omega)) (tagged .w16 b x)
    cases b <;> exact hs
  | disabled =>
    obtain ⟨buf, he, hl, hc, hf⟩ :=
      write_bit_of_bool (cells := cells) (w := w) false (by change w.val + 18 ≤ _ at hw; omega)
    exact ⟨buf, he, hl, hc.append (CellsMatch.replicate_none _ _ 17), fun q hq =>
      hf q (by change q < w.val ∨ w.val + 18 ≤ q at hq; omega)⟩

/- The Rust reader uses the bit count to select between zero and four
consecutive words. Flatten only the product spine, keeping each word typed. -/
private def fields (v : BitWidth) : (i : Inputs) → (i.ty v).Sem → List v.word.Sem
  | .nullary, _ => []
  | .unary, x | .carry1, (_, x) => [x]
  | .binary, (x, y) | .carry2, (_, x, y) => [x, y]
  | .ternary, (x, y, z) | .wide, ((x, y), z) => [x, y, z]
  | .quad, ((x, y), z, t) => [x, y, z, t]

private def leading : Inputs → Bool
  | .carry1 | .carry2 => true
  | _ => false

private def pack (v : BitWidth) : List v.word.Sem → Operands v
  | [] => (0, 0, 0, 0)
  | [x] => (v.read x, 0, 0, 0)
  | [x, y] => (v.read x, v.read y, 0, 0)
  | [x, y, z] => (v.read x, v.read y, v.read z, 0)
  | x :: y :: z :: t :: _ => (v.read x, v.read y, v.read z, v.read t)

private theorem layout (v : BitWidth) (i : Inputs) (a : (i.ty v).Sem) :
    let xs := fields v i a
    let (c, args) := i.unpack v a
    xs.length ≤ 4 ∧ args = pack v xs ∧
    (i.ty v).bitSize = (leading i).toNat + xs.length * v.bits ∧
    encode a = (if leading i then [some c] else []) ++ xs.flatMap encode ∧
    (leading i = false → c = false) := by
  have bit (b : (Ty.word 0).Sem) : encode b = [some (CoreJet.toBit b)] := by cases b <;> rfl
  have pair (x y : v.word.Sem) :
      encode (A := v.pair) (x, y) = encode x ++ encode y := rfl
  have len : v.pair.bitSize = v.bits + v.bits := by
    change (Ty.prod v.word v.word).bitSize = _
    rw [Ty.bitSize, BitWidth.word, Ty.word_bitSize]
  cases i
  case nullary => cases a; exact ⟨by simp [fields], rfl, by simp [Inputs.ty, fields, leading], rfl, by simp⟩
  case' quad => rcases a with ⟨⟨x,y⟩,z,t⟩
  case' wide => rcases a with ⟨⟨x,y⟩,z⟩
  case' binary | carry1 => rcases a with ⟨x,y⟩
  case' ternary | carry2 => rcases a with ⟨x,y,z⟩
  all_goals
    simp [Inputs.ty, fields, Inputs.unpack, pack, leading, BitWidth.tagged, Ty.bitSize, len,
      pair, bit, encode, Ty.word_bitSize, BitWidth.bits, BitWidth.word, BitWidth.pair]
    <;> omega

private theorem next_field {x : v.word.Sem} {xs : List v.word.Sem}
    (hr : r.val + (xs.length + 1)*v.bits ≤ min (8 * cells.length) U32.max)
    (h : CellsMatch cells r.val (encode x ++ xs.flatMap encode)) :
    read_uint cells r (width v) = ok (core.result.Result.Ok (widen (v.read x))) ∧
    ∃ p, core.num.U32.wrapping_add r (width v) = ok p ∧
      p.val + xs.length*v.bits ≤ min (8 * cells.length) U32.max ∧
      CellsMatch cells p.val (xs.flatMap encode) := by
  rw [Nat.add_mul, one_mul] at hr
  obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := r) (y := width v) (by rw [width_val]; omega)
  rw [width_val] at hp'
  refine ⟨read_uint_refines v x (by omega) h.append_left, p, hp, by omega, ?_⟩
  have hh := h.append_right
  rw [encode_length, Ty.word_bitSize] at hh
  rw [hp']; exact hh

private theorem read_words_refines (v : BitWidth) (xs : List v.word.Sem)
    (n : Std.U32) (hn : n.val = xs.length * v.bits) (hl : xs.length ≤ 4)
    (hr : r.val + n.val ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (xs.flatMap encode)) :
    read_words cells r (width v) n = ok (core.result.Result.Ok (widenArgs (pack v xs))) := by
  have hv : 0 < v.bits := by cases v <;> decide
  have hh := bits_le v
  rw [hn] at hr
  unfold read_words
  cases xs with
  | nil =>
    have h0 : n = 0#u32 := UScalar.eq_of_val_eq (by simpa using hn)
    simp only [if_pos h0, pack, widenArgs, widen_zero]
  | cons x xs =>
    obtain ⟨hx, p, hp, hp', hxs⟩ := next_field (v := v) (x := x) (xs := xs) hr hin
    rw [List.length_cons, Nat.succ_mul] at hn
    rw [if_neg (show n ≠ 0#u32 by rw [Ne, u32_eq_iff]; change ¬n.val = 0; omega), hx, bind_tc_ok]
    dsimp only
    cases xs with
    | nil =>
      have h1 : n = width v := UScalar.eq_of_val_eq (by simpa [width_val] using hn)
      simp only [if_pos h1, pack, widenArgs, widen_zero]
    | cons y ys =>
      obtain ⟨hy, q, hq, hq', hys⟩ := next_field (v := v) (x := y) (xs := ys) hp' hxs
      rw [List.length_cons, Nat.succ_mul] at hn
      obtain ⟨k, hk, hk'⟩ := wrapping_add_no_wrap (x := width v) (y := width v)
        (by rw [width_val, u32_max_eq]; omega)
      rw [width_val] at hk'
      rw [if_neg (show n ≠ width v by rw [Ne, u32_eq_iff, width_val]; omega), hp, bind_tc_ok,
        hy, bind_tc_ok]
      dsimp only
      rw [hk, bind_tc_ok]
      cases ys with
      | nil =>
        rw [List.length_nil, zero_mul] at hn
        have h2 : n = k := UScalar.eq_of_val_eq (by omega)
        simp only [if_pos h2, pack, widenArgs, widen_zero]
      | cons z zs =>
        obtain ⟨hz, u, hu, hu', hzs⟩ := next_field (v := v) (x := z) (xs := zs) hq' hys
        rw [List.length_cons, Nat.succ_mul] at hn
        obtain ⟨l, hl', hlv⟩ := wrapping_add_no_wrap (x := k) (y := width v)
          (by rw [width_val, u32_max_eq]; omega)
        rw [width_val] at hlv
        rw [if_neg (show n ≠ k by rw [Ne, u32_eq_iff]; omega), hq, bind_tc_ok, hz, bind_tc_ok]
        dsimp only
        rw [hl', bind_tc_ok]
        cases zs with
        | nil =>
          rw [List.length_nil, zero_mul] at hn
          have h3 : n = l := UScalar.eq_of_val_eq (by omega)
          simp only [if_pos h3, pack, widenArgs, widen_zero]
        | cons t ts =>
          simp only [List.length_cons] at hl
          have hts : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ts
          simp only [List.length_cons, List.length_nil, Nat.succ_mul, zero_mul] at hn hu'
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hzs
          rw [if_neg (show n ≠ l by rw [Ne, u32_eq_iff]; omega), hu, bind_tc_ok,
            read_uint_refines v t (by omega) hzs, bind_tc_ok]
          rfl

private theorem carry_eq {i B} (op : WordJet v i B) :
    has_carry (wordOp op) = ok (leading i) := by cases op <;> rfl

theorem exec_word_jet_refines {i B} (op : WordJet v i B) (a : (i.ty v).Sem)
    (n : Std.U32) (hn : n.val = (i.ty v).bitSize)
    (hr : r.val + n.val ≤ min (8 * cells.length) U32.max)
    (hw : w.val + B.bitSize ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (encode a)) :
    let (c, args) := i.unpack v a
    Writes cells w (exec_word_jet (wordOp op) (width v) n cells r w) B.bitSize
      (encode (op.eval c args)) := by
  have hl := layout v i a
  cases he : i.unpack v a with
  | mk c args =>
    rw [he] at hl
    obtain ⟨hlen, rfl, hsize, ha, hc⟩ := hl
    rw [ha] at hin
    rw [hsize] at hn
    obtain ⟨out, ho, hm⟩ := eval_refines op c (pack v (fields v i a))
    have finish := write_output_refines hm hw
    unfold exec_word_jet
    rw [carry_eq, bind_tc_ok]
    cases hb : leading i with
    | false =>
      obtain rfl := hc hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.nil_append, Bool.toNat_false, zero_add]
        at hin hn
      simp only [Bool.false_eq_true, ↓reduceIte,
        read_words_refines v _ n hn hlen hr hin, bind_tc_ok, ho]
      exact finish
    | true =>
      simp only [hb, ↓reduceIte, Bool.toNat_true] at hin hn
      have hbit : bitAt cells r.val = c := hin 0 (by simp) c rfl
      obtain ⟨p, hp, hp'⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32)
        (by change r.val + 1 ≤ U32.max; omega)
      change p.val = r.val + 1 at hp'
      have hrest : CellsMatch cells p.val ((fields v i a).flatMap encode) := by
        rw [hp']; exact hin.append_right
      let k : Std.U32 := ⟨n.bv - (1#u32).bv⟩
      have hk : k.val = (fields v i a).length * v.bits := by
        change (n.bv - (1#u32).bv).toNat = _
        rw [BitVec.toNat_sub]
        have hle := u32_val_le_max n
        rw [u32_max_eq] at hle
        change (2^32 - 1 + n.val) % 2^32 = _
        omega
      have hread := read_words_refines v _ k hk hlen (by omega) hrest
      have hsub : core.num.U32.wrapping_sub n 1#u32 = ok k := rfl
      have hcarry : decide ((if c then 1#u8 else 0#u8) = 1#u8) = c := by cases c <;> decide
      simp only [↓reduceIte, read_bit_refines, if_pos (show r.val < 8 * cells.length by omega),
        hbit, hp, hsub, hread, hcarry, ho, bind_tc_ok]
      exact finish

end SimplicityCore.Verification.Jets
