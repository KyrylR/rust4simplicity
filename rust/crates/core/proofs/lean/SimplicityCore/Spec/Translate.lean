import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.BitMachine

namespace Simplicity

namespace BitMachine

/-! ### Value encoding and decoding on Bit Machine cells -/

/-- Bit Machine cell encoding of a Simplicity semantic value (matching Coq
`Translate.encode` and `rust-simplicity` `Value::iter_padded`):
- `unit` encodes as `[]`;
- `sum A B` emits tag `some false` / `some true`, `padL`/`padR` undefined cells
  (`none`), and the encoded payload;
- `prod A B` concatenates the encodings of its components. -/
def encode : {A : Ty} → A.Sem → List Cell
  | .unit, () => []
  | .sum A B, .inl a => some false :: List.replicate (Ty.padL A B) none ++ encode a
  | .sum A B, .inr b => some true :: List.replicate (Ty.padR A B) none ++ encode b
  | .prod _ _, (a, b) => encode a ++ encode b

theorem encode_length : ∀ {A : Ty} (a : A.Sem), (encode a).length = A.bitSize
  | .unit, () => rfl
  | .sum A B, .inl a => by
      simp only [encode, List.cons_append, List.length_cons, List.length_append,
        List.length_replicate, encode_length a]
      have h := Ty.padL_bitSize A B
      omega
  | .sum A B, .inr b => by
      simp only [encode, List.cons_append, List.length_cons, List.length_append,
        List.length_replicate, encode_length b]
      have h := Ty.padR_bitSize A B
      omega
  | .prod _ _, (a, b) => by
      simp only [encode, Ty.bitSize, List.length_append, encode_length a, encode_length b]

/-- Prefix parser decoding a Simplicity value of type `A` from the front of a
cell list, ignoring padding cells inside sum variants. -/
def decodePrefix : (A : Ty) → List Cell → Option (A.Sem × List Cell)
  | .unit, cs => some ((), cs)
  | .sum A B, some false :: rest =>
      if Ty.padL A B ≤ rest.length then
        (decodePrefix A (rest.drop (Ty.padL A B))).map fun (a, tail) => (.inl a, tail)
      else
        none
  | .sum A B, some true :: rest =>
      if Ty.padR A B ≤ rest.length then
        (decodePrefix B (rest.drop (Ty.padR A B))).map fun (b, tail) => (.inr b, tail)
      else
        none
  | .sum _ _, _ => none
  | .prod A B, cs =>
      (decodePrefix A cs).bind fun (a, rest) =>
      (decodePrefix B rest).map fun (b, tail) => ((a, b), tail)

/-- Decode a cell list of exact width `A.bitSize` into a value of `A.Sem`. -/
def decode (A : Ty) (cs : List Cell) : Option A.Sem :=
  match decodePrefix A cs with
  | some (a, []) => some a
  | _ => none

theorem decodePrefix_encode_append :
    ∀ {A : Ty} (a : A.Sem) (rest : List Cell),
      decodePrefix A (encode a ++ rest) = some (a, rest)
  | .unit, (), _ => rfl
  | .sum A B, .inl a, rest => by
      simp only [encode, List.cons_append, List.append_assoc, decodePrefix]
      split
      · have hdrop :
            (List.replicate (Ty.padL A B) none ++ (encode a ++ rest)).drop (Ty.padL A B) =
              encode a ++ rest := by
          simpa only [List.length_replicate] using
            List.drop_left (l₁ := List.replicate (Ty.padL A B) (none : Cell))
              (l₂ := encode a ++ rest)
        rw [hdrop, decodePrefix_encode_append a rest]
        rfl
      · simp only [List.length_append, List.length_replicate] at *
        omega
  | .sum A B, .inr b, rest => by
      simp only [encode, List.cons_append, List.append_assoc, decodePrefix]
      split
      · have hdrop :
            (List.replicate (Ty.padR A B) none ++ (encode b ++ rest)).drop (Ty.padR A B) =
              encode b ++ rest := by
          simpa only [List.length_replicate] using
            List.drop_left (l₁ := List.replicate (Ty.padR A B) (none : Cell))
              (l₂ := encode b ++ rest)
        rw [hdrop, decodePrefix_encode_append b rest]
        rfl
      · simp only [List.length_append, List.length_replicate] at *
        omega
  | .prod _ _, (a, b), rest => by
      simp only [encode, List.append_assoc, decodePrefix,
        decodePrefix_encode_append a (encode b ++ rest), Option.bind_some,
        decodePrefix_encode_append b rest, Option.map_some]

theorem decode_encode {A : Ty} (a : A.Sem) : decode A (encode a) = some a := by
  have h := decodePrefix_encode_append a []
  rw [List.append_nil] at h
  simp only [decode, h]

theorem decodePrefix_length :
    ∀ {A : Ty} {cs : List Cell} {a : A.Sem} {tail : List Cell},
      decodePrefix A cs = some (a, tail) → cs.length = A.bitSize + tail.length
  | .unit, _, (), _, h => by
      cases h
      simp only [Ty.bitSize, Nat.zero_add]
  | .sum A B, cs, _, _, h => by
      cases cs with
      | nil => simp only [decodePrefix, reduceCtorEq] at h
      | cons c rest =>
          cases c with
          | none => simp only [decodePrefix, reduceCtorEq] at h
          | some b =>
              cases b with
              | false =>
                  simp only [decodePrefix] at h
                  split at h
                  · cases hd : decodePrefix A (rest.drop (Ty.padL A B)) with
                    | none => simp only [hd, Option.map_none, reduceCtorEq] at h
                    | some p =>
                        rcases p with ⟨a, tail'⟩
                        simp only [hd, Option.map_some] at h
                        cases h
                        have hlen := decodePrefix_length hd
                        have hpad := Ty.padL_bitSize A B
                        simp only [List.length_drop] at hlen
                        simp only [List.length_cons]
                        omega
                  · cases h
              | true =>
                  simp only [decodePrefix] at h
                  split at h
                  · cases hd : decodePrefix B (rest.drop (Ty.padR A B)) with
                    | none => simp only [hd, Option.map_none, reduceCtorEq] at h
                    | some p =>
                        rcases p with ⟨b', tail'⟩
                        simp only [hd, Option.map_some] at h
                        cases h
                        have hlen := decodePrefix_length hd
                        have hpad := Ty.padR_bitSize A B
                        simp only [List.length_drop] at hlen
                        simp only [List.length_cons]
                        omega
                  · cases h
  | .prod A B, cs, _, _, h => by
      simp only [decodePrefix] at h
      cases ha : decodePrefix A cs with
      | none => simp only [ha, Option.bind_none, reduceCtorEq] at h
      | some p =>
          rcases p with ⟨a, rest⟩
          simp only [ha, Option.bind_some] at h
          cases hb : decodePrefix B rest with
          | none => simp only [hb, Option.map_none, reduceCtorEq] at h
          | some q =>
              rcases q with ⟨b, tail'⟩
              simp only [hb, Option.map_some] at h
              cases h
              have hla := decodePrefix_length ha
              have hlb := decodePrefix_length hb
              simp only [Ty.bitSize]
              omega

theorem decode_length {A : Ty} {cs : List Cell} {a : A.Sem} (h : decode A cs = some a) :
    cs.length = A.bitSize := by
  simp only [decode] at h
  cases hd : decodePrefix A cs with
  | none => simp only [hd, reduceCtorEq] at h
  | some p =>
      rcases p with ⟨_, tail⟩
      cases tail with
      | nil => simpa only [List.length_nil, Nat.add_zero] using decodePrefix_length hd
      | cons _ _ => simp only [hd, reduceCtorEq] at h

/-! ### MSB-first word encoding lemmas and kernel sanity checks -/

theorem encode_word_length (n : Nat) (w : BitVec (2 ^ n)) :
    (encode ((Ty.wordEquiv n).invFun w)).length = 2 ^ n := by
  rw [encode_length, Ty.word_bitSize]

/-- Word types contain no sum padding, so their Bit Machine cell encoding agrees
with `Merkle.compactBits` wrapped in `some`. -/
theorem encode_word_eq_compactBits :
    ∀ (n : Nat) (x : (Ty.word n).Sem), encode x = (Merkle.compactBits x).map some
  | 0, .inl () => rfl
  | 0, .inr () => rfl
  | n + 1, (hi, lo) => by
      simp only [Ty.word, encode, Merkle.compactBits, List.map_append,
        encode_word_eq_compactBits n hi, encode_word_eq_compactBits n lo]

/-- `encode ((Ty.wordEquiv n).invFun w)` emits the `2^n` bits of `w` in strictly
MSB-first order: cell index `i` holds `some (w.getLsbD (2 ^ n - 1 - i))`. -/
theorem encode_wordEquiv_bit :
    ∀ (n : Nat) (w : BitVec (2 ^ n)) (i : Nat) (hi : i < 2 ^ n),
      (encode ((Ty.wordEquiv n).invFun w))[i]'(by rwa [encode_word_length]) =
        some (w.getLsbD (2 ^ n - 1 - i))
  | 0, w, i, hi => by
      obtain rfl : i = 0 := by omega
      simp only [Ty.wordEquiv]
      rcases Bool.eq_false_or_eq_true (w.getLsbD 0) with hb | hb <;>
        simp only [Nat.pow_zero, Nat.sub_self, hb] <;> rfl
  | n + 1, w, i, hi => by
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
      simp only [Ty.word, Ty.wordEquiv, encode]
      rw [List.getElem_append]
      split
      · next hlt =>
          have hlt' : i < 2 ^ n := by rwa [encode_word_length] at hlt
          rw [encode_wordEquiv_bit n (w.extractLsb' (2 ^ n) (2 ^ n)) i hlt']
          simp only [BitVec.getLsbD_extractLsb']
          rw [decide_eq_true (by omega), Bool.true_and]
          congr 2
          omega
      · next hge =>
          have hge' : 2 ^ n ≤ i := by
            rw [encode_word_length] at hge
            omega
          have hidx : i - (encode ((Ty.wordEquiv n).invFun
              (w.extractLsb' (2 ^ n) (2 ^ n)))).length = i - 2 ^ n := by
            rw [encode_word_length]
          simp only [hidx]
          rw [encode_wordEquiv_bit n (w.extractLsb' 0 (2 ^ n)) (i - 2 ^ n) (by omega)]
          simp only [BitVec.getLsbD_extractLsb']
          rw [decide_eq_true (by omega), Bool.true_and]
          congr 2
          omega

theorem encode_word1_msb_first :
    encode ((Ty.wordEquiv 1).invFun 0b10#2) = [some true, some false] := rfl

theorem encode_word3_0xa5 :
    encode ((Ty.wordEquiv 3).invFun 0xa5#8) = (Merkle.byteToBits 0xa5#8).map some := by
  decide +kernel

theorem encode_word5_deadbeef :
    encode ((Ty.wordEquiv 5).invFun 0xdeadbeef#32) =
      ([0xde#8, 0xad#8, 0xbe#8, 0xef#8].flatMap Merkle.byteToBits).map some := by
  decide +kernel

/-! ### Full 16-combinator translation to the Bit Machine -/

/-- Translate any typed Simplicity `Term` (all 16 combinators) to a Bit Machine
`Program`, matching Coq `Translate.v` on Core combinators and
`rust-simplicity/src/bit_machine/mod.rs` on `assertl`, `assertr`, `fail`,
`witness`, `disconnect`, `word`, and `jet`. -/
def translate {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env) :
    {A B : Ty} → Term J A B → Program
  -- Core (9)
  | A, _, .iden => .copy A.bitSize
  | _, _, .comp (B := B) s t =>
      .newFrame B.bitSize
      ;;; translate js env s
      ;;; .moveFrame
      ;;; translate js env t
      ;;; .dropFrame
  | _, _, .unit => .nop
  | _, .sum B C, .injl t =>
      .write false ;;; .skip (Ty.padL B C) ;;; translate js env t
  | _, .sum B C, .injr t =>
      .write true ;;; .skip (Ty.padR B C) ;;; translate js env t
  | .prod (.sum A B) _, _, .case s t =>
      .branch (bump (1 + Ty.padL A B) (translate js env s))
              (bump (1 + Ty.padR A B) (translate js env t))
  | _, _, .pair s t =>
      translate js env s ;;; translate js env t
  | _, _, .take t =>
      translate js env t
  | .prod A _, _, .drop t =>
      bump A.bitSize (translate js env t)
  -- Assertion (3)
  | .prod (.sum A B) _, _, .assertl s _ =>
      .branch (bump (1 + Ty.padL A B) (translate js env s)) .abort
  | .prod (.sum A B) _, _, .assertr _ t =>
      .branch .abort (bump (1 + Ty.padR A B) (translate js env t))
  | _, _, .fail _ _ => .abort
  -- Witness (1), Delegation (1), Constant Word (1), Jet (1)
  | _, _, .witness b => .writeCells (encode b)
  | A, .prod B _, .disconnect (C := C) s t =>
      let cmrCells := encode ((Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec)
      .newFrame (256 + A.bitSize)
      ;;; .writeCells cmrCells
      ;;; .copy A.bitSize
      ;;; .moveFrame
      ;;; .newFrame (B.bitSize + C.bitSize)
      ;;; translate js env s
      ;;; .moveFrame
      ;;; .copy B.bitSize
      ;;; .fwd B.bitSize
      ;;; translate js env t
      ;;; .dropFrame
      ;;; .dropFrame
  | _, _, .word n w => .writeCells (encode ((Ty.wordEquiv n).invFun w))
  | A, B, .jet j =>
      .callJet A.bitSize B.bitSize fun cs =>
        match decode A cs with
        | none => .crash
        | some a =>
            match js.sem j env a with
            | none => .abort
            | some b => .ok (encode b)

/-- Focused initial local state for evaluating a term `A ⊢ B` on input `a`. -/
def localBegin {A : Ty} (B : Ty) (a : A.Sem) : LocalState :=
  ⟨encode a, newWriteFrame B.bitSize⟩

/-- Focused final local state after evaluating a term `A ⊢ B` on input `a` to
output `b`. -/
def localEnd {A B : Ty} (a : A.Sem) (b : B.Sem) : LocalState :=
  ⟨encode a, fullWriteFrame (encode b)⟩

/-! ### Local execution rules for the translation -/

section

variable {A B C D : Ty} {p q : Program} {a : A.Sem} {r : Option B.Sem}

/-- A computation preserves its input and the surrounding frames on success.
A missing result aborts in every context. -/
private def Computes (p : Program) (a : A.Sem) (r : Option B.Sem) : Prop :=
  ∀ ctx, exec p (fillContext ctx (localBegin B a)) =
    match r with
    | some b => .running (fillContext ctx (localEnd a b))
    | none => .aborted

private theorem computes_copy (a : A.Sem) : Computes (.copy A.bitSize) a (some a) := by
  intro ctx
  simpa only [localBegin, localEnd, encode_length] using copy_correct (encode a) ctx

private theorem computes_constant (a : A.Sem) (b : B.Sem) :
    Computes (.writeCells (encode b)) a (some b) := by
  intro ctx
  simpa only [localBegin, localEnd, context_action, appendLocalState, newWriteFrame,
    fullWriteFrame, encode_length, List.nil_append, List.append_nil, Nat.add_zero] using
    writeCells_correct (encode b) (fillContext ctx ⟨encode a, newWriteFrame 0⟩)

/-- Reserve the right output while writing the left, then keep the left as a prefix. -/
private theorem Computes.pair {s : Option C.Sem} (hp : Computes p a r) (hq : Computes q a s) :
    Computes (p ;;; q) a (B := .prod B C) (r.bind fun b => s.bind fun c => some (b, c)) := by
  intro ctx
  have left := hp (fillContext ctx ⟨[], newWriteFrame C.bitSize⟩)
  cases r with
  | none =>
      simpa only [localBegin, context_action, appendLocalState, newWriteFrame, Ty.bitSize,
        Option.bind_none, List.append_nil, List.nil_append] using seq_aborted (q := q) left
  | some b =>
      have right := hq (fillContext ctx ⟨[], fullWriteFrame (encode b)⟩)
      cases s <;>
        simp only [localBegin, localEnd, context_action, appendLocalState, Ty.bitSize, encode,
          newWriteFrame, fullWriteFrame, List.append_nil, List.nil_append, List.reverse_append,
          Nat.zero_add, Nat.add_zero, Option.bind_some, Option.bind_none] at left right ⊢
      all_goals exact seq_correct left right

private theorem Computes.take (hp : Computes p a r) (c : C.Sem) :
    Computes p (A := .prod A C) (a, c) r := by
  intro ctx
  have run := hp (fillReadFrame ctx ⟨[], encode c⟩)
  cases r <;>
    simpa only [localBegin, localEnd, encode, fillContext, fillReadFrame, List.nil_append,
      List.append_assoc] using run

/-- Reading past a prefix leaves it in place when the subprogram returns. -/
private theorem Computes.bump (hp : Computes p a r) (xs : List Cell) (ctx : Context) :
    exec (BitMachine.bump xs.length p)
        (fillContext ctx ⟨xs ++ encode a, newWriteFrame B.bitSize⟩) =
      match (generalizing := false) r with
      | some b => .running (fillContext ctx ⟨xs ++ encode a, fullWriteFrame (encode b)⟩)
      | none => .aborted := by
  have run := hp (fillReadFrame ctx ⟨xs.reverse, []⟩)
  cases r with
  | none =>
      simpa only [localBegin, localEnd, fillReadFrame, fillContext, List.nil_append, List.append_assoc] using
        bump_aborted (l := xs) (ctx₀ := fillContext ctx (localBegin B a)) run
  | some b =>
      simpa only [localBegin, localEnd, fillReadFrame, fillContext, List.nil_append, List.append_assoc] using
        bump_correct (l := xs) (ctx₀ := fillContext ctx (localBegin B a))
          (ctx₁ := fillContext ctx (localEnd a b)) run

/-- A case and its corresponding assertion execute the same live branch.
Neither rule needs a hypothesis about the other branch. -/
private theorem Computes.left {c : C.Sem} {result : Option D.Sem}
    (hp : Computes p (A := .prod A C) (a, c) (B := D) result)
    (B : Ty) (q : Program) :
    Computes (.branch (BitMachine.bump (1 + Ty.padL A B) p) q)
      (A := .prod (.sum A B) C) (.inl a, c) result := by
  intro ctx
  rw [branch_false_correct _ _ _ _ rfl]
  simpa only [localBegin, localEnd, encode, List.length_cons, List.length_replicate,
    Nat.add_comm, List.cons_append, List.append_assoc] using
    hp.bump (some false :: List.replicate (Ty.padL A B) none) ctx

private theorem Computes.right {b : B.Sem} {c : C.Sem} {result : Option D.Sem}
    (hq : Computes q (A := .prod B C) (b, c) (B := D) result)
    (A : Ty) (p : Program) :
    Computes (.branch p (BitMachine.bump (1 + Ty.padR A B) q))
      (A := .prod (.sum A B) C) (.inr b, c) result := by
  intro ctx
  rw [branch_true_correct _ _ _ _ rfl]
  simpa only [localBegin, localEnd, encode, List.length_cons, List.length_replicate,
    Nat.add_comm, List.cons_append, List.append_assoc] using
    hq.bump (some true :: List.replicate (Ty.padR A B) none) ctx

/-- Write the tag and leave the padding undefined before writing the payload. -/
private theorem Computes.inject (hp : Computes p a r) (tag : Bool) (pad : Nat)
    (inj : B.Sem → C.Sem) (width : C.bitSize = 1 + pad + B.bitSize)
    (layout : ∀ b, encode (A := C) (inj b) = some tag :: List.replicate pad none ++ encode b) :
    Computes (.write tag ;;; .skip pad ;;; p) a (B := C) (r.bind fun b => some (inj b)) := by
  intro ctx
  have write := write_correct tag (fillContext ctx ⟨encode a, newWriteFrame (pad + B.bitSize)⟩)
  have skip := skip_correct pad (fillContext ctx ⟨encode a, ⟨[some tag], B.bitSize⟩⟩)
  have body := hp (fillContext ctx ⟨[], fullWriteFrame (some tag :: List.replicate pad none)⟩)
  cases r <;>
    simp only [localBegin, localEnd, context_action, appendLocalState, width, layout, newWriteFrame,
      fullWriteFrame, List.nil_append, List.append_nil, List.cons_append, List.reverse_cons,
      List.reverse_nil, List.reverse_append, List.reverse_replicate, List.append_assoc,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc, Option.bind_some, Option.bind_none] at write skip body ⊢
  all_goals exact seq_correct (seq_correct write skip) body

/-! ### Temporary frames for composition and delegation -/

/-- Save the current input under a fresh read frame. -/
private def saveInput (ctx : Context) (a : A.Sem) : Context :=
  { ctx with
    inactiveReadFrames := (fillContext ctx ⟨encode a, newWriteFrame 0⟩).activeReadFrame ::
      ctx.inactiveReadFrames
    activeReadFrame := setFrame [] }

/-- Expose only sequencing, leaving each instruction opaque. In particular, an
abort skips the entire remaining instruction sequence. -/
private theorem exec_seq (p q : Program) (s : RunState) :
    exec (p ;;; q) s =
      match exec p s with
      | .running u => exec q u
      | .aborted => .aborted
      | .crashed => .crashed := rfl

/-- Run the first child in a temporary write frame. Moving the completed frame
makes its output the next input and restores the outer write frame. -/
private theorem Computes.frame (hp : Computes p a r) (C : Ty) (ctx : Context) :
    exec (.newFrame B.bitSize ;;; p ;;; .moveFrame) (fillContext ctx (localBegin C a)) =
      match (generalizing := false) r with
      | some b => .running (fillContext (saveInput ctx a) (localBegin C b))
      | none => .aborted := by
  let initial := fillContext ctx (localBegin C a)
  let tmp := { ctx with
    activeWriteFrame := newWriteFrame 0
    inactiveWriteFrames := initial.activeWriteFrame :: ctx.inactiveWriteFrames }
  have start : exec (.newFrame B.bitSize) initial = .running (fillContext tmp (localBegin B a)) := by
    simp only [exec, initial, tmp, fillContext, localBegin, newWriteFrame, List.nil_append, Nat.add_zero]
  have run := hp tmp
  cases r with
  | none => exact seq_aborted (seq_correct start run)
  | some b =>
      refine seq_correct (seq_correct start run) ?_
      simp only [exec, tmp, initial, saveInput, fillContext, localBegin, localEnd, setFrame,
        newWriteFrame, fullWriteFrame, List.append_nil, List.reverse_reverse, Nat.add_zero]

/-- A completed child no longer needs its input. Dropping the frame keeps its output. -/
private theorem restore_input (ctx : Context) (a : A.Sem) (b : B.Sem) (c : C.Sem) :
    exec .dropFrame (fillContext (saveInput ctx a) (localEnd b c)) =
      .running (fillContext ctx (localEnd a c)) := rfl

private theorem Computes.comp {f : B.Sem → Option C.Sem}
    (hp : Computes p a r) (hq : ∀ b, Computes q b (f b)) :
    Computes (.newFrame B.bitSize ;;; p ;;; .moveFrame ;;; q ;;; .dropFrame) a (r.bind f) := by
  intro ctx
  have first := hp.frame C ctx
  simp only [exec_seq] at first ⊢
  rw [first]
  cases r with
  | none => rfl
  | some b =>
      simp only [Option.bind_some, hq b (saveInput ctx a)]
      cases f b with
      | none => rfl
      | some c => exact restore_input ctx a b c

private def delegateCtx (ctx : Context) (b : B.Sem) : Context :=
  fillReadFrame (fillContext ctx ⟨[], fullWriteFrame (encode b)⟩) ⟨(encode b).reverse, []⟩

/-- The first child of `disconnect` returns a pair. Copy the first component
to the output and advance to the second. The read frame will be discarded,
so the cursor need not move back. -/
private theorem copy_fwd (b : B.Sem) (c : C.Sem) (D : Ty) (ctx : Context) :
    exec (.copy B.bitSize ;;; .fwd B.bitSize)
        (fillContext ctx (localBegin (A := .prod B C) (.prod B D) (b, c))) =
      .running (fillContext (delegateCtx ctx b) (localBegin D c)) := by
  have copy := copy_correct (encode b) (fillContext ctx (localBegin D c))
  have fwd := fwd_correct (encode b)
    (fillContext (fillContext ctx ⟨[], fullWriteFrame (encode b)⟩) (localBegin D c))
  simp only [delegateCtx, fillReadFrame, fillContext, localBegin, newWriteFrame,
    fullWriteFrame, encode_length, Ty.bitSize, encode, List.nil_append,
    List.append_assoc, Nat.zero_add, Nat.add_assoc] at copy fwd ⊢
  exact seq_correct copy fwd

/-- Discard the pair returned by the first child and join both outputs. -/
private theorem restore_pair (ctx : Context) (a : A.Sem) (b : B.Sem) (c : C.Sem) (d : D.Sem) :
    exec .dropFrame (fillContext (delegateCtx (saveInput ctx a) b) (localEnd c d)) =
      .running (fillContext ctx (localEnd (B := .prod B D) a (b, d))) := by
  simp only [exec, delegateCtx, saveInput, fillContext, fillReadFrame, localEnd,
    encode, fullWriteFrame, List.reverse_append, List.append_assoc, Nat.zero_add]

private theorem Computes.disconnect {out : Option (Ty.prod B C).Sem} {f : C.Sem → Option D.Sem}
    (root : (Ty.word 8).Sem) (hp : Computes p (A := .prod (.word 8) A) (root, a) out)
    (hq : ∀ c, Computes q c (f c)) :
    Computes
      (.newFrame (256 + A.bitSize) ;;; .writeCells (encode root) ;;; .copy A.bitSize ;;; .moveFrame
        ;;; .newFrame (B.bitSize + C.bitSize) ;;; p ;;; .moveFrame
        ;;; .copy B.bitSize ;;; .fwd B.bitSize ;;; q ;;; .dropFrame ;;; .dropFrame)
      a (B := .prod B D) (out.bind fun (b, c) => (f c).bind fun d => some (b, d)) := by
  intro ctx
  -- The two temporary frames hold (CMR, input) and then (output prefix, delegated input).
  have prepare := ((computes_constant a root).pair (computes_copy a)).frame (.prod B D) ctx
  have first := hp.frame (.prod B D) (saveInput ctx a)
  simp only [exec_seq, newFrame_correct, Option.bind_some, Ty.bitSize,
    Ty.word_bitSize, Nat.reducePow] at prepare first ⊢
  simp only [prepare, first]
  cases out with
  | none => rfl
  | some bc =>
      obtain ⟨b, c⟩ := bc
      let inputs := saveInput (saveInput ctx a) (A := .prod (.word 8) A) (root, a)
      have copied := copy_fwd b c D inputs
      have second := hq c (delegateCtx inputs b)
      simp only [exec_seq, inputs] at copied second
      simp only [Option.bind_some, copied, second]
      cases f c with
      | none => rfl
      | some d =>
          simp only [Option.bind_some, restore_pair, restore_input]

end

/-! ### Translation soundness theorems -/

/-- **Bit Machine Translation Soundness (all 16 combinators)**:
executing `translate js env t` from any framed initial state `fillContext ctx (localBegin B a)`
reaches `.running (fillContext ctx (localEnd a b))` when `eval js env t a = some b`,
and reaches `.aborted` when `eval js env t a = none`. -/
theorem translate_correct {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env) :
    {A B : Ty} → (t : Term J A B) → (a : A.Sem) → (ctx : Context) →
      exec (translate js env t) (fillContext ctx (localBegin B a)) =
        match eval js env t a with
        | some b => .running (fillContext ctx (localEnd a b))
        | none   => .aborted
  | _, _, .iden, a, ctx => computes_copy a ctx
  | _, _, .comp s t, a, ctx =>
      Computes.comp (translate_correct js env s a) (translate_correct js env t) ctx
  | _, _, .unit, _, _ => rfl
  | _, .sum B C, .injl t, a, ctx =>
      Computes.inject (C := .sum B C) (translate_correct js env t a) false (Ty.padL B C)
        (fun b => .inl b) (Ty.padL_bitSize B C).symm (fun _ => rfl) ctx
  | _, .sum B C, .injr t, a, ctx =>
      Computes.inject (C := .sum B C) (translate_correct js env t a) true (Ty.padR B C)
        (fun c => .inr c) (Ty.padR_bitSize B C).symm (fun _ => rfl) ctx
  | .prod (.sum _ B) _, _, .case s t, (.inl a, c), ctx =>
      Computes.left (translate_correct js env s (a, c)) B (bump _ (translate js env t)) ctx
  | .prod (.sum A _) _, _, .case s t, (.inr b, c), ctx =>
      Computes.right (translate_correct js env t (b, c)) A (bump _ (translate js env s)) ctx
  | _, _, .pair s t, a, ctx =>
      Computes.pair (translate_correct js env s a) (translate_correct js env t a) ctx
  | _, _, .take t, (a, b), ctx =>
      Computes.take (translate_correct js env t a) b ctx
  | _, _, .drop t, (a, b), ctx => by
      rw [translate, ← encode_length a]
      exact Computes.bump (translate_correct js env t b) (encode a) ctx
  | .prod (.sum _ B) _, _, .assertl s _, (.inl a, c), ctx =>
      Computes.left (translate_correct js env s (a, c)) B .abort ctx
  | _, _, .assertl _ _, (.inr _, _), _ => rfl
  | _, _, .assertr _ _, (.inl _, _), _ => rfl
  | .prod (.sum A _) _, _, .assertr _ t, (.inr b, c), ctx =>
      Computes.right (translate_correct js env t (b, c)) A .abort ctx
  | _, _, .fail _ _, _, _ => rfl
  | _, _, .witness b, a, ctx => computes_constant a b ctx
  | _, _, .disconnect s t, a, ctx => by
      let root := (Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec
      exact Computes.disconnect root (translate_correct js env s (root, a))
        (translate_correct js env t) ctx
  | _, _, .word n w, (), ctx => computes_constant (A := .unit) () ((Ty.wordEquiv n).invFun w) ctx
  | A, B, .jet j, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      rw [← encode_length a]
      cases hsem : js.sem j env a with
      | none =>
          apply callJet_aborted (encode a) B.bitSize
          simp only [decode_encode, hsem]
      | some b =>
          rw [← encode_length b]
          apply callJet_correct (encode a) (encode b)
          simp only [decode_encode, hsem]

/-- Corollary: well-typed translated Simplicity programs never crash the Bit Machine. -/
theorem translate_never_crashes {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B : Ty} (t : Term J A B) (a : A.Sem) (ctx : Context) :
    exec (translate js env t) (fillContext ctx (localBegin B a)) ≠ .crashed := by
  rw [translate_correct]
  cases eval js env t a <;> simp

/-- Corollary: on Core Simplicity terms, translated Bit Machine execution always
terminates in `.running` with `t.evalCore h a` written to the active write frame. -/
theorem translate_core_correct {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B : Ty} (t : Term J A B) (h : t.IsCore) (a : A.Sem) (ctx : Context) :
    exec (translate js env t) (fillContext ctx (localBegin B a)) =
      .running (fillContext ctx (localEnd a (t.evalCore h a))) := by
  rw [translate_correct, eval_core_eq js env t h a]

/-- Top-level Simplicity program (`1 ⊢ 1`) correctness starting from the minimal
empty Bit Machine state `emptyCtx`. -/
theorem translate_program_correct {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    (t : Term J .unit .unit) :
    exec (translate js env t) emptyCtx =
      match eval js env t () with
      | some () => .running emptyCtx
      | none    => .aborted := by
  have h := translate_correct js env t () emptyCtx
  have hbegin : fillContext emptyCtx (localBegin (A := .unit) .unit ()) = emptyCtx := rfl
  have hend : fillContext emptyCtx (localEnd (A := .unit) (B := .unit) () ()) = emptyCtx := rfl
  rw [hbegin] at h
  cases hev : eval js env t () with
  | none => simpa only [hev] using h
  | some u =>
      cases u
      simpa only [hev, hend] using h

end BitMachine

end Simplicity
