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
      (encode ((Ty.wordEquiv n).invFun w))[i]'(by rw [encode_word_length]; exact hi) =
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
          congr 2; omega
      · next hge =>
          have hge' : 2 ^ n ≤ i := by rw [encode_word_length] at hge; omega
          have hidx : i - (encode ((Ty.wordEquiv n).invFun
              (w.extractLsb' (2 ^ n) (2 ^ n)))).length = i - 2 ^ n := by
            rw [encode_word_length]
          simp only [hidx]
          rw [encode_wordEquiv_bit n (w.extractLsb' 0 (2 ^ n)) (i - 2 ^ n) (by omega)]
          simp only [BitVec.getLsbD_extractLsb']
          rw [decide_eq_true (by omega), Bool.true_and]
          congr 2; omega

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

/-! ### Reusable framing helpers -/

private theorem fillContext_prefix_eq_fillReadFrame {A : Ty} (ctx : Context) (pfx : List Cell)
    (a : A.Sem) (wf : WriteFrame) :
    fillContext ctx ⟨pfx ++ encode a, wf⟩ =
      fillReadFrame (fillContext ctx ⟨encode a, wf⟩) ⟨[], pfx⟩ := by
  simp only [fillContext, fillReadFrame, List.nil_append, List.append_assoc]

private theorem fillReadFrame_rev_comm {A : Ty} (ctx : Context) (pfx : List Cell)
    (a : A.Sem) (wf : WriteFrame) :
    fillReadFrame (fillContext ctx ⟨encode a, wf⟩) ⟨pfx.reverse, []⟩ =
      fillContext (fillReadFrame ctx ⟨pfx.reverse, []⟩) ⟨encode a, wf⟩ := by
  simp only [fillContext, fillReadFrame, List.nil_append]

private theorem bump_prefix_exec {A B : Ty} (p : Program) (pfx : List Cell)
    (a : A.Sem) (ctx : Context) (res : Option B.Sem) :
    exec p (fillContext (fillReadFrame ctx ⟨pfx.reverse, []⟩) (localBegin B a)) =
      (match res with
       | some b => .running (fillContext (fillReadFrame ctx ⟨pfx.reverse, []⟩) (localEnd a b))
       | none => .aborted) →
    exec (bump pfx.length p) (fillContext ctx ⟨pfx ++ encode a, newWriteFrame B.bitSize⟩) =
      (match res with
       | some b => .running (fillContext ctx ⟨pfx ++ encode a, fullWriteFrame (encode b)⟩)
       | none => .aborted) := by
  intro hp
  rw [fillContext_prefix_eq_fillReadFrame]
  cases res with
  | none =>
      simp only [localBegin] at hp
      rw [← fillReadFrame_rev_comm] at hp
      exact bump_aborted hp
  | some b =>
      dsimp only at hp ⊢
      simp only [localBegin, localEnd] at hp
      rw [← fillReadFrame_rev_comm, ← fillReadFrame_rev_comm] at hp
      rw [fillContext_prefix_eq_fillReadFrame]
      exact bump_correct hp

private theorem bump_sum_exec {A B : Ty} (p : Program) (tag : Bool) (pad : Nat)
    (a : A.Sem) (ctx : Context) (res : Option B.Sem) :
    exec p (fillContext
        (fillReadFrame ctx ⟨(some tag :: List.replicate pad none).reverse, []⟩)
        (localBegin B a)) =
      (match res with
       | some b => .running (fillContext
           (fillReadFrame ctx ⟨(some tag :: List.replicate pad none).reverse, []⟩)
           (localEnd a b))
       | none => .aborted) →
    exec (bump (1 + pad) p)
      (fillContext ctx
        ⟨some tag :: List.replicate pad none ++ encode a, newWriteFrame B.bitSize⟩) =
      (match res with
       | some b => .running (fillContext ctx
           ⟨some tag :: List.replicate pad none ++ encode a, fullWriteFrame (encode b)⟩)
       | none => .aborted) := by
  intro hp
  let pfx : List Cell := some tag :: List.replicate pad none
  have hlen : pfx.length = 1 + pad := by
    simp only [pfx, List.length_cons, List.length_replicate]; omega
  rw [← hlen]
  exact bump_prefix_exec p pfx a ctx res hp

private theorem write_tag_skip_exec {A B : Ty} (tag : Bool) (pad : Nat) (p : Program)
    (a : A.Sem) (ctx : Context) (res : Option B.Sem) :
    exec p (fillContext
        (fillContext ctx ⟨[], fullWriteFrame (some tag :: List.replicate pad none)⟩)
        (localBegin B a)) =
      (match res with
       | some b => .running (fillContext
           (fillContext ctx ⟨[], fullWriteFrame (some tag :: List.replicate pad none)⟩)
           (localEnd a b))
       | none => .aborted) →
    exec (.write tag ;;; .skip pad ;;; p)
      (fillContext ctx ⟨encode a, newWriteFrame (1 + (pad + B.bitSize))⟩) =
      (match res with
       | some b => .running (fillContext ctx
           ⟨encode a, fullWriteFrame (some tag :: List.replicate pad none ++ encode b)⟩)
       | none => .aborted) := by
  intro hp
  let ls1 : LocalState := ⟨encode a, newWriteFrame (pad + B.bitSize)⟩
  have h1 :
      exec (.write tag) (fillContext ctx ⟨encode a, newWriteFrame (1 + (pad + B.bitSize))⟩) =
        .running (fillContext (fillContext ctx ls1) ⟨[], fullWriteFrame [some tag]⟩) := by
    have hpre :
        fillContext ctx ⟨encode a, newWriteFrame (1 + (pad + B.bitSize))⟩ =
          fillContext (fillContext ctx ls1) ⟨[], newWriteFrame 1⟩ := by
      rw [context_action]
      simp only [appendLocalState, ls1, newWriteFrame, List.nil_append]
    rw [hpre]
    exact write_correct tag (fillContext ctx ls1)
  let ls2 : LocalState := ⟨encode a, ⟨[some tag], B.bitSize⟩⟩
  have h2 :
      exec (.skip pad) (fillContext (fillContext ctx ls1) ⟨[], fullWriteFrame [some tag]⟩) =
        .running (fillContext (fillContext ctx ls2)
          ⟨[], fullWriteFrame (List.replicate pad none)⟩) := by
    have hpre :
        fillContext (fillContext ctx ls1) ⟨[], fullWriteFrame [some tag]⟩ =
          fillContext (fillContext ctx ls2) ⟨[], newWriteFrame pad⟩ := by
      rw [context_action, context_action]
      simp only [appendLocalState, ls1, ls2, newWriteFrame, fullWriteFrame, List.nil_append,
        List.append_nil, List.reverse_cons, List.reverse_nil, Nat.zero_add]
    rw [hpre]
    exact skip_correct pad (fillContext ctx ls2)
  let lsPfx : LocalState := ⟨[], fullWriteFrame (some tag :: List.replicate pad none)⟩
  have hmid :
      fillContext (fillContext ctx ls2) ⟨[], fullWriteFrame (List.replicate pad none)⟩ =
        fillContext (fillContext ctx lsPfx) (localBegin B a) := by
    rw [context_action, context_action]
    simp only [appendLocalState, ls2, lsPfx, localBegin, newWriteFrame, fullWriteFrame,
      List.nil_append, List.append_nil, List.reverse_cons, List.reverse_replicate,
      Nat.zero_add, Nat.add_zero]
  cases res with
  | none =>
      rw [← hmid] at hp
      exact seq_correct (seq_correct h1 h2) hp
  | some b =>
      dsimp only at hp ⊢
      rw [← hmid] at hp
      have hpost :
          fillContext (fillContext ctx lsPfx) (localEnd a b) =
            fillContext ctx
              ⟨encode a, fullWriteFrame (some tag :: List.replicate pad none ++ encode b)⟩ := by
        rw [context_action]
        simp only [appendLocalState, lsPfx, localEnd, fullWriteFrame, List.append_nil,
          List.cons_append, List.reverse_append, List.reverse_cons, List.reverse_replicate,
          List.append_assoc, Nat.add_zero]
      rw [hpost] at hp
      exact seq_correct (seq_correct h1 h2) hp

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
  -- iden
  | A, _, .iden, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      rw [← encode_length a]
      exact copy_correct (encode a) ctx
  -- comp
  | _, _, .comp (B := B) (C := C) s t, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      let awf₀ : WriteFrame := ⟨ctx.activeWriteFrame.writeData,
        C.bitSize + ctx.activeWriteFrame.writeEmpty⟩
      let arf₀ : ReadFrame := ⟨ctx.activeReadFrame.prevData,
        encode a ++ ctx.activeReadFrame.nextData⟩
      let ctxS : Context := ⟨ctx.inactiveReadFrames, ctx.activeReadFrame,
        newWriteFrame 0, awf₀ :: ctx.inactiveWriteFrames⟩
      have h1 :
          exec (.newFrame B.bitSize) (fillContext ctx ⟨encode a, newWriteFrame C.bitSize⟩) =
            .running (fillContext ctxS (localBegin B a)) := by
        simp only [exec, fillContext, localBegin, newWriteFrame, ctxS, awf₀, List.nil_append,
          Nat.add_zero]
      have hs := translate_correct js env s a ctxS
      cases hevs : eval js env s a with
      | none =>
          simp only [hevs] at hs
          exact seq_aborted (seq_aborted (seq_aborted (seq_correct h1 hs)))
      | some b =>
          simp only [hevs] at hs
          simp only [Option.bind_some]
          let ctxT : Context := ⟨arf₀ :: ctx.inactiveReadFrames, setFrame [],
            ctx.activeWriteFrame, ctx.inactiveWriteFrames⟩
          have h2 :
              exec .moveFrame (fillContext ctxS (localEnd a b)) =
                .running (fillContext ctxT (localBegin C b)) := by
            have hpre : fillContext ctxS (localEnd a b) =
                ⟨ctx.inactiveReadFrames, arf₀, fullWriteFrame (encode b),
                 awf₀ :: ctx.inactiveWriteFrames⟩ := by
              simp only [fillContext, localEnd, ctxS, arf₀, awf₀, fullWriteFrame, newWriteFrame,
                List.append_nil, Nat.add_zero]
            have hpost : fillContext ctxT (localBegin C b) =
                ⟨arf₀ :: ctx.inactiveReadFrames, setFrame (encode b), awf₀,
                 ctx.inactiveWriteFrames⟩ := by
              simp only [fillContext, localBegin, ctxT, awf₀, setFrame, newWriteFrame,
                List.append_nil, List.nil_append]
            rw [hpre, hpost]
            exact moveFrame_correct (encode b) ctx.inactiveReadFrames arf₀ awf₀
              ctx.inactiveWriteFrames
          have ht := translate_correct js env t b ctxT
          cases hevt : eval js env t b with
          | none =>
              simp only [hevt] at ht
              exact seq_aborted (seq_correct (seq_correct (seq_correct h1 hs) h2) ht)
          | some c =>
              simp only [hevt] at ht
              have h3 :
                  exec .dropFrame (fillContext ctxT (localEnd b c)) =
                    .running (fillContext ctx ⟨encode a, fullWriteFrame (encode c)⟩) := by
                have hpre : fillContext ctxT (localEnd b c) =
                    ⟨(fillContext ctx ⟨encode a, fullWriteFrame (encode c)⟩).activeReadFrame ::
                     (fillContext ctx ⟨encode a, fullWriteFrame (encode c)⟩).inactiveReadFrames,
                     setFrame (encode b),
                     (fillContext ctx ⟨encode a, fullWriteFrame (encode c)⟩).activeWriteFrame,
                     (fillContext ctx ⟨encode a, fullWriteFrame (encode c)⟩).inactiveWriteFrames⟩ := by
                  simp only [fillContext, localEnd, ctxT, arf₀, setFrame, List.append_nil]
                rw [hpre]
                exact dropFrame_correct (setFrame (encode b)) _
              exact seq_correct (seq_correct (seq_correct (seq_correct h1 hs) h2) ht) h3
  -- unit
  | _, _, .unit, _, _ => rfl
  -- injl
  | _, .sum B C, .injl t, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      have hpad : (Ty.sum B C).bitSize = 1 + (Ty.padL B C + B.bitSize) := by
        have h := Ty.padL_bitSize B C; omega
      rw [hpad]
      have h := write_tag_skip_exec false (Ty.padL B C) (translate js env t) a ctx
        (eval js env t a) (translate_correct js env t a _)
      cases hev : eval js env t a with
      | none => simpa only [hev, Option.bind_none] using h
      | some b => simpa only [hev, Option.bind_some, encode] using h
  -- injr
  | _, .sum B C, .injr t, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      have hpad : (Ty.sum B C).bitSize = 1 + (Ty.padR B C + C.bitSize) := by
        have h := Ty.padR_bitSize B C; omega
      rw [hpad]
      have h := write_tag_skip_exec true (Ty.padR B C) (translate js env t) a ctx
        (eval js env t a) (translate_correct js env t a _)
      cases hev : eval js env t a with
      | none => simpa only [hev, Option.bind_none] using h
      | some c => simpa only [hev, Option.bind_some, encode] using h
  -- case (left)
  | .prod (.sum A B) C, _, .case s _, (.inl a, c), ctx => by
      simp only [translate, eval, localBegin, localEnd, encode, List.cons_append, List.append_assoc]
      rw [branch_false_correct _ _ _ _ rfl]
      have h := bump_sum_exec (A := .prod A C) (translate js env s) false (Ty.padL A B)
        (a, c) ctx (eval js env s (a, c)) (translate_correct js env s (a, c) _)
      simpa only [encode, List.cons_append, List.append_assoc] using h
  -- case (right)
  | .prod (.sum A B) C, _, .case _ t, (.inr b, c), ctx => by
      simp only [translate, eval, localBegin, localEnd, encode, List.cons_append, List.append_assoc]
      rw [branch_true_correct _ _ _ _ rfl]
      have h := bump_sum_exec (A := .prod B C) (translate js env t) true (Ty.padR A B)
        (b, c) ctx (eval js env t (b, c)) (translate_correct js env t (b, c) _)
      simpa only [encode, List.cons_append, List.append_assoc] using h
  -- pair
  | _, .prod B C, .pair s t, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      let ls1 : LocalState := ⟨[], newWriteFrame C.bitSize⟩
      have hpre :
          fillContext ctx ⟨encode a, newWriteFrame (Ty.prod B C).bitSize⟩ =
            fillContext (fillContext ctx ls1) (localBegin B a) := by
        rw [context_action]
        simp only [appendLocalState, ls1, localBegin, Ty.bitSize, newWriteFrame, List.append_nil]
      rw [hpre]
      have hs := translate_correct js env s a (fillContext ctx ls1)
      cases hevs : eval js env s a with
      | none =>
          simp only [hevs] at hs
          exact seq_aborted hs
      | some b =>
          simp only [hevs] at hs
          simp only [Option.bind_some]
          let ls2 : LocalState := ⟨[], fullWriteFrame (encode b)⟩
          have hmid :
              fillContext (fillContext ctx ls1) (localEnd a b) =
                fillContext (fillContext ctx ls2) (localBegin C a) := by
            rw [context_action, context_action]
            simp only [appendLocalState, ls1, ls2, localEnd, localBegin, newWriteFrame,
              fullWriteFrame, List.append_nil, List.nil_append, Nat.zero_add, Nat.add_zero]
          have ht := translate_correct js env t a (fillContext ctx ls2)
          cases hevt : eval js env t a with
          | none =>
              simp only [hevt] at ht
              rw [← hmid] at ht
              exact seq_correct hs ht
          | some c =>
              simp only [hevt] at ht
              simp only [Option.bind_some]
              rw [← hmid] at ht
              have hpost :
                  fillContext (fillContext ctx ls2) (localEnd a c) =
                    fillContext ctx ⟨encode a, fullWriteFrame (encode (A := .prod B C) (b, c))⟩ := by
                rw [context_action]
                simp only [appendLocalState, ls2, localEnd, encode, fullWriteFrame,
                  List.append_nil, List.reverse_append, Nat.add_zero]
              rw [hpost] at ht
              exact seq_correct hs ht
  -- take
  | .prod _ _, C, .take t, (a, b), ctx => by
      simp only [translate, eval, localBegin, localEnd, encode]
      let ls1 : LocalState := ⟨encode b, newWriteFrame 0⟩
      have hpre :
          fillContext ctx ⟨encode a ++ encode b, newWriteFrame C.bitSize⟩ =
            fillContext (fillContext ctx ls1) (localBegin C a) := by
        rw [context_action]
        simp only [appendLocalState, ls1, localBegin, newWriteFrame, List.nil_append, Nat.add_zero]
      rw [hpre]
      have ht := translate_correct js env t a (fillContext ctx ls1)
      cases hevt : eval js env t a with
      | none => simp only [hevt] at ht; exact ht
      | some c =>
          simp only [hevt] at ht
          have hpost :
              fillContext (fillContext ctx ls1) (localEnd a c) =
                fillContext ctx ⟨encode a ++ encode b, fullWriteFrame (encode c)⟩ := by
            rw [context_action]
            simp only [appendLocalState, ls1, localEnd, newWriteFrame, fullWriteFrame,
              List.append_nil, Nat.add_zero]
          rwa [hpost] at ht
  -- drop
  | .prod _ _, _, .drop t, (a, b), ctx => by
      simp only [translate, eval, localBegin, localEnd, encode]
      rw [← encode_length a]
      exact bump_prefix_exec (translate js env t) (encode a) b ctx (eval js env t b)
        (translate_correct js env t b _)
  -- assertl (left)
  | .prod (.sum A B) C, _, .assertl s _, (.inl a, c), ctx => by
      simp only [translate, eval, localBegin, localEnd, encode, List.cons_append, List.append_assoc]
      rw [branch_false_correct _ _ _ _ rfl]
      have h := bump_sum_exec (A := .prod A C) (translate js env s) false (Ty.padL A B)
        (a, c) ctx (eval js env s (a, c)) (translate_correct js env s (a, c) _)
      simpa only [encode, List.cons_append, List.append_assoc] using h
  -- assertl (right — pruned)
  | .prod (.sum _ _) _, _, .assertl _ _, (.inr _, _), _ => by
      simp only [translate, eval, localBegin, encode, List.cons_append, List.append_assoc]
      rw [branch_true_correct _ _ _ _ rfl]
      rfl
  -- assertr (left — pruned)
  | .prod (.sum _ _) _, _, .assertr _ _, (.inl _, _), _ => by
      simp only [translate, eval, localBegin, encode, List.cons_append, List.append_assoc]
      rw [branch_false_correct _ _ _ _ rfl]
      rfl
  -- assertr (right)
  | .prod (.sum A B) C, _, .assertr _ t, (.inr b, c), ctx => by
      simp only [translate, eval, localBegin, localEnd, encode, List.cons_append, List.append_assoc]
      rw [branch_true_correct _ _ _ _ rfl]
      have h := bump_sum_exec (A := .prod B C) (translate js env t) true (Ty.padR A B)
        (b, c) ctx (eval js env t (b, c)) (translate_correct js env t (b, c) _)
      simpa only [encode, List.cons_append, List.append_assoc] using h
  -- fail
  | _, _, .fail _ _, _, _ => rfl
  -- witness
  | _, B, .witness b, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      let ls1 : LocalState := ⟨encode a, newWriteFrame 0⟩
      have hpre :
          fillContext ctx ⟨encode a, newWriteFrame B.bitSize⟩ =
            fillContext (fillContext ctx ls1) ⟨[], newWriteFrame (encode b).length⟩ := by
        rw [context_action]
        simp only [appendLocalState, ls1, newWriteFrame, List.nil_append, Nat.add_zero,
          encode_length]
      have hpost :
          fillContext (fillContext ctx ls1) ⟨[], fullWriteFrame (encode b)⟩ =
            fillContext ctx ⟨encode a, fullWriteFrame (encode b)⟩ := by
        rw [context_action]
        simp only [appendLocalState, ls1, newWriteFrame, fullWriteFrame, List.nil_append,
          List.append_nil, Nat.add_zero]
      rw [hpre, ← hpost]
      exact writeCells_correct (encode b) (fillContext ctx ls1)
  -- disconnect
  | A, .prod B D, .disconnect (C := C) s t, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      let cmrVal : (Ty.word 8).Sem :=
        (Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec
      let cmrCells : List Cell := encode cmrVal
      let encInS : List Cell := encode (A := .prod (.word 8) A) (cmrVal, a)
      have hcmrLen : cmrCells.length = 256 := encode_word_length 8 _
      let s₀ : RunState := fillContext ctx ⟨encode a, newWriteFrame (Ty.prod B D).bitSize⟩
      let s₁ : RunState := ⟨s₀.inactiveReadFrames, s₀.activeReadFrame,
        newWriteFrame (256 + A.bitSize), s₀.activeWriteFrame :: s₀.inactiveWriteFrames⟩
      have step1 : exec (.newFrame (256 + A.bitSize)) s₀ = .running s₁ := rfl
      let ctxW : Context := ⟨s₀.inactiveReadFrames, s₀.activeReadFrame,
        newWriteFrame A.bitSize, s₀.activeWriteFrame :: s₀.inactiveWriteFrames⟩
      let s₂ : RunState := ⟨s₀.inactiveReadFrames, s₀.activeReadFrame,
        ⟨cmrCells.reverse, A.bitSize⟩, s₀.activeWriteFrame :: s₀.inactiveWriteFrames⟩
      have step2 : exec (.writeCells cmrCells) s₁ = .running s₂ := by
        have hpre : s₁ = fillContext ctxW ⟨[], newWriteFrame cmrCells.length⟩ := by
          simp only [s₁, fillContext, ctxW, newWriteFrame, List.nil_append, hcmrLen]
        have hpost : s₂ = fillContext ctxW ⟨[], fullWriteFrame cmrCells⟩ := by
          simp only [s₂, fillContext, ctxW, newWriteFrame, fullWriteFrame, List.nil_append,
            List.append_nil, Nat.zero_add]
        rw [hpre, hpost]
        exact writeCells_correct cmrCells ctxW
      let ctxC : Context := ⟨ctx.inactiveReadFrames, ctx.activeReadFrame,
        ⟨cmrCells.reverse, 0⟩, s₀.activeWriteFrame :: ctx.inactiveWriteFrames⟩
      let s₃ : RunState := ⟨ctx.inactiveReadFrames, s₀.activeReadFrame,
        fullWriteFrame encInS, s₀.activeWriteFrame :: ctx.inactiveWriteFrames⟩
      have step3 : exec (.copy A.bitSize) s₂ = .running s₃ := by
        have hpre : s₂ = fillContext ctxC ⟨encode a, newWriteFrame (encode a).length⟩ := by
          simp only [s₂, s₀, fillContext, ctxC, newWriteFrame, List.nil_append, Nat.add_zero,
            encode_length]
        have hpost : s₃ = fillContext ctxC ⟨encode a, fullWriteFrame (encode a)⟩ := by
          simp only [s₃, s₀, fillContext, ctxC, fullWriteFrame, encInS, encode, cmrCells,
            List.reverse_append, Nat.add_zero]
        rw [hpre, hpost, ← encode_length a]
        exact copy_correct (encode a) ctxC
      let s₄ : RunState := ⟨s₀.activeReadFrame :: ctx.inactiveReadFrames,
        setFrame encInS, s₀.activeWriteFrame, ctx.inactiveWriteFrames⟩
      have step4 : exec .moveFrame s₃ = .running s₄ :=
        moveFrame_correct encInS ctx.inactiveReadFrames s₀.activeReadFrame
          s₀.activeWriteFrame ctx.inactiveWriteFrames
      let ctxS : Context := ⟨s₀.activeReadFrame :: ctx.inactiveReadFrames,
        setFrame [], newWriteFrame 0, s₀.activeWriteFrame :: ctx.inactiveWriteFrames⟩
      have step5 :
          exec (.newFrame (B.bitSize + C.bitSize)) s₄ =
            .running (fillContext ctxS (localBegin (A := .prod (.word 8) A) (.prod B C) (cmrVal, a))) := by
        simp only [exec, s₄, fillContext, ctxS, localBegin, setFrame, newWriteFrame, Ty.bitSize,
          encInS, List.append_nil, Nat.add_zero]
      have h15 :
          exec (.newFrame (256 + A.bitSize) ;;; .writeCells cmrCells ;;; .copy A.bitSize ;;;
                .moveFrame ;;; .newFrame (B.bitSize + C.bitSize)) s₀ =
            .running (fillContext ctxS (localBegin (A := .prod (.word 8) A) (.prod B C) (cmrVal, a))) :=
        seq_correct (seq_correct (seq_correct (seq_correct step1 step2) step3) step4) step5
      have hs := translate_correct js env s (cmrVal, a) ctxS
      cases hevs : eval js env s (cmrVal, a) with
      | none =>
          simp only [hevs] at hs
          exact seq_aborted (seq_aborted (seq_aborted (seq_aborted (seq_aborted (seq_aborted
            (seq_correct h15 hs))))))
      | some bm =>
          simp only [hevs] at hs
          simp only [Option.bind_some]
          rcases bm with ⟨b, mid⟩
          dsimp only
          let irfT : List ReadFrame :=
            setFrame encInS :: s₀.activeReadFrame :: ctx.inactiveReadFrames
          let encOutS : List Cell := encode (A := .prod B C) (b, mid)
          let s₇ : RunState := ⟨irfT, setFrame encOutS, s₀.activeWriteFrame, ctx.inactiveWriteFrames⟩
          have step7 :
              exec .moveFrame
                (fillContext ctxS
                  (localEnd (A := .prod (.word 8) A) (B := .prod B C) (cmrVal, a) (b, mid))) =
                .running s₇ := by
            have hpre :
                fillContext ctxS
                    (localEnd (A := .prod (.word 8) A) (B := .prod B C) (cmrVal, a) (b, mid)) =
                  ⟨s₀.activeReadFrame :: ctx.inactiveReadFrames, setFrame encInS,
                   fullWriteFrame encOutS, s₀.activeWriteFrame :: ctx.inactiveWriteFrames⟩ := by
              simp only [fillContext, ctxS, localEnd, setFrame, newWriteFrame, fullWriteFrame,
                encInS, encOutS, List.append_nil, Nat.add_zero]
            rw [hpre]
            exact moveFrame_correct encOutS (s₀.activeReadFrame :: ctx.inactiveReadFrames)
              (setFrame encInS) s₀.activeWriteFrame ctx.inactiveWriteFrames
          let ctxCB : Context := ⟨irfT, setFrame (encode mid),
            ⟨ctx.activeWriteFrame.writeData, D.bitSize + ctx.activeWriteFrame.writeEmpty⟩,
            ctx.inactiveWriteFrames⟩
          let awf₈ : WriteFrame := ⟨(encode b).reverse ++ ctx.activeWriteFrame.writeData,
            D.bitSize + ctx.activeWriteFrame.writeEmpty⟩
          let s₈ : RunState := ⟨irfT, setFrame encOutS, awf₈, ctx.inactiveWriteFrames⟩
          have step8 : exec (.copy B.bitSize) s₇ = .running s₈ := by
            have hpre : s₇ = fillContext ctxCB ⟨encode b, newWriteFrame (encode b).length⟩ := by
              simp only [s₇, s₀, fillContext, ctxCB, setFrame, newWriteFrame, Ty.bitSize, encOutS,
                encode, List.nil_append, encode_length, Nat.add_assoc]
            have hpost : s₈ = fillContext ctxCB ⟨encode b, fullWriteFrame (encode b)⟩ := by
              simp only [s₈, awf₈, fillContext, ctxCB, setFrame, fullWriteFrame, encOutS, encode,
                Nat.zero_add]
            rw [hpre, hpost, ← encode_length b]
            exact copy_correct (encode b) ctxCB
          let ctxT : Context := ⟨irfT, ⟨(encode b).reverse, []⟩,
            ⟨(encode b).reverse ++ ctx.activeWriteFrame.writeData, ctx.activeWriteFrame.writeEmpty⟩,
            ctx.inactiveWriteFrames⟩
          let ctxF : Context := ⟨irfT, setFrame (encode mid), awf₈, ctx.inactiveWriteFrames⟩
          have step9 :
              exec (.fwd B.bitSize) s₈ = .running (fillContext ctxT (localBegin D mid)) := by
            have hpre : s₈ = fillReadFrame ctxF ⟨[], encode b⟩ := by
              simp only [s₈, fillReadFrame, ctxF, setFrame, encOutS, encode, List.nil_append]
            have hpost :
                fillContext ctxT (localBegin D mid) = fillReadFrame ctxF ⟨(encode b).reverse, []⟩ := by
              simp only [fillContext, ctxT, localBegin, fillReadFrame, ctxF, awf₈, setFrame,
                newWriteFrame, List.nil_append, List.append_nil]
            rw [hpre, hpost, ← encode_length b]
            exact fwd_correct (encode b) ctxF
          have h19 :
              exec (.newFrame (256 + A.bitSize) ;;; .writeCells cmrCells ;;; .copy A.bitSize ;;;
                    .moveFrame ;;; .newFrame (B.bitSize + C.bitSize) ;;; translate js env s ;;;
                    .moveFrame ;;; .copy B.bitSize ;;; .fwd B.bitSize) s₀ =
                .running (fillContext ctxT (localBegin D mid)) :=
            seq_correct (seq_correct (seq_correct (seq_correct h15 hs) step7) step8) step9
          have ht := translate_correct js env t mid ctxT
          cases hevt : eval js env t mid with
          | none =>
              simp only [hevt] at ht
              exact seq_aborted (seq_aborted (seq_correct h19 ht))
          | some d =>
              simp only [hevt] at ht
              simp only [Option.bind_some]
              let sFinal : RunState :=
                fillContext ctx ⟨encode a, fullWriteFrame (encode (A := .prod B D) (b, d))⟩
              let s₁₁ : RunState := ⟨s₀.activeReadFrame :: ctx.inactiveReadFrames,
                setFrame encInS, sFinal.activeWriteFrame, ctx.inactiveWriteFrames⟩
              have step11 :
                  exec .dropFrame (fillContext ctxT (localEnd mid d)) = .running s₁₁ := by
                have hpre :
                    fillContext ctxT (localEnd mid d) =
                      ⟨s₁₁.activeReadFrame :: s₁₁.inactiveReadFrames,
                       ⟨(encode b).reverse, encode mid⟩,
                       s₁₁.activeWriteFrame, s₁₁.inactiveWriteFrames⟩ := by
                  simp only [fillContext, ctxT, localEnd, s₁₁, sFinal, irfT, encode,
                    fullWriteFrame, List.append_nil, List.reverse_append, List.append_assoc,
                    Nat.zero_add]
                rw [hpre]
                exact dropFrame_correct _ s₁₁
              have step12 : exec .dropFrame s₁₁ = .running sFinal := by
                have hpre :
                    s₁₁ = ⟨sFinal.activeReadFrame :: sFinal.inactiveReadFrames,
                           setFrame encInS, sFinal.activeWriteFrame, sFinal.inactiveWriteFrames⟩ := by
                  simp only [s₁₁, s₀, sFinal, fillContext]
                rw [hpre]
                exact dropFrame_correct _ sFinal
              exact seq_correct (seq_correct (seq_correct h19 ht) step11) step12
  -- word
  | _, _, .word n w, (), ctx => by
      simp only [translate, eval, localBegin, localEnd, encode]
      have hlen : (encode ((Ty.wordEquiv n).invFun w)).length = (Ty.word n).bitSize :=
        encode_length _
      rw [← hlen]
      exact writeCells_correct (encode ((Ty.wordEquiv n).invFun w)) ctx
  -- jet
  | A, B, .jet j, a, ctx => by
      simp only [translate, eval, localBegin, localEnd]
      let fn : List Cell → JetResult :=
        fun cs =>
          match decode A cs with
          | none => .crash
          | some x =>
              match js.sem j env x with
              | none => .abort
              | some b => .ok (encode b)
      cases hsem : js.sem j env a with
      | none =>
          have hfn : fn (encode a) = .abort := by
            simp only [fn, decode_encode, hsem]
          rw [← encode_length a]
          exact callJet_aborted (encode a) B.bitSize fn ctx hfn
      | some b =>
          have hfn : fn (encode a) = .ok (encode b) := by
            simp only [fn, decode_encode, hsem]
          rw [← encode_length a, ← encode_length b]
          exact callJet_correct (encode a) (encode b) fn ctx hfn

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
