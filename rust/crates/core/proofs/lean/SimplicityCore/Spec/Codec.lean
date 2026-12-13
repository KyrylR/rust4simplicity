import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Spec.Translate

/-! Bitstream encoding for naturals, compact values, Core jet switch paths, and canonical wire DAGs. -/

namespace Simplicity.Codec

/-- Low-order field, most significant bit first. -/
def field (v : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => v.testBit k :: field v k

@[simp] theorem field_length (v k : Nat) : (field v k).length = k := by
  induction k <;> simp_all [field]

def readField : Nat → List Bool → Option (Nat × List Bool)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs => (readField k bs).map fun (v, rest) => (v + 2^k * b.toNat, rest)

theorem readField_field (v k : Nat) (tail : List Bool) :
    readField k (field v k ++ tail) = some (v % 2^k, tail) := by
  induction k with
  | zero => simp [field, readField, Nat.mod_one]
  | succ k ih =>
    have h : (v.testBit k).toNat = v / 2^k % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Bool.toNat]
      by_cases h : v / 2^k % 2 = 1 <;> simp [h] <;> omega
    have step : v % 2^(k+1) = v % 2^k + 2^k * (v / 2^k % 2) := by
      rw [Nat.pow_succ]
      apply Nat.add_right_cancel (m := 2^k * 2 * (v / (2^k * 2)))
      rw [Nat.mod_add_div, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add,
        ← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]

    simp only [field, List.cons_append, readField, ih, Option.map_some, step, h]

/-- Each suffix length is itself a positive natural.
The four levels bound the length before any suffix bits are read. -/
def encodeLevels : Nat → Nat → List Bool
  | 0, _ => [false]
  | k + 1, v =>
    if v < 2 then [false] else true :: (encodeLevels k v.log2 ++ field v v.log2)

def decodeLevels : List Nat → List Bool → Option (Nat × List Bool)
  | _, false :: bs => some (1, bs)
  | limit :: more, true :: bs => do
    let (k, rest) ← decodeLevels more bs
    if k > limit then none else
      let (v, tail) ← readField k rest
      some (2^k + v, tail)
  | _, _ => none

def encodeNatural := encodeLevels 4
def decodeNatural := decodeLevels [30, 15, 3, 1]

theorem highBit (v : Nat) (hv : v ≠ 0) : 2^v.log2 + v % 2^v.log2 = v := by
  have h := Nat.lt_log2_self (n := v)
  rw [Nat.pow_succ] at h
  rw [Nat.mod_eq_sub_mod (Nat.log2_self_le hv), Nat.mod_eq_of_lt (by omega)]
  exact Nat.add_sub_of_le (Nat.log2_self_le hv)

private theorem rung {limits : List Nat} {bound k : Nat}
    (ih : ∀ v, 1 ≤ v → v ≤ bound → ∀ tail,
      decodeLevels limits (encodeLevels k v ++ tail) = some (v, tail)) :
    ∀ v, 1 ≤ v → v ≤ 2^(bound + 1) - 1 → ∀ tail,
      decodeLevels (bound :: limits) (encodeLevels (k+1) v ++ tail) = some (v, tail) := by
  intro v hv hu tail
  rw [encodeLevels]

  split
  · obtain rfl : v = 1 := by omega
    rfl
  · have hl : 1 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    have hh : v.log2 ≤ bound := Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).2 (by omega))

    simp only [List.cons_append, List.append_assoc, decodeLevels, ih _ hl hh,
      Bind.bind, Option.bind, Nat.not_lt_of_le hh, ↓reduceIte, readField_field, highBit v (by omega)]

theorem decodeNatural_encodeNatural :
    ∀ v, 1 ≤ v → v ≤ 2^31 - 1 → ∀ tail,
      decodeNatural (encodeNatural v ++ tail) = some (v, tail) := by
  apply rung (bound := 30)
  intro v hv hu
  apply rung (bound := 15) _ v hv (by omega)
  apply rung (bound := 3)
  apply rung (bound := 1)

  intro n hn h tail
  obtain rfl : n = 1 := by omega
  rfl

/-- Compact values carry precisely the defined cells of the padded encoding. -/
abbrev compactEncode {A : Ty} (v : A.Sem) := Merkle.compactBits v

theorem compactEncode_eq : ∀ {A : Ty} (v : A.Sem),
    compactEncode v = (BitMachine.encode v).filterMap id
  | .unit, () => rfl
  | .sum _ _, .inl a | .sum _ _, .inr a => by
    simp [compactEncode, Merkle.compactBits, BitMachine.encode,
      show Merkle.compactBits a = _ from compactEncode_eq a]
  | .prod _ _, (a,b) => by
    simp only [compactEncode, Merkle.compactBits, BitMachine.encode, List.filterMap_append,
      show Merkle.compactBits a = _ from compactEncode_eq a,
      show Merkle.compactBits b = _ from compactEncode_eq b]

theorem compactEncode_length {A : Ty} (v : A.Sem) :
    (compactEncode v).length ≤ A.bitSize := by
  rw [compactEncode_eq, ← BitMachine.encode_length v]
  exact List.length_filterMap_le _ _

theorem valueHash_eq {A : Ty} (v : A.Sem) :
    Merkle.valueHash v = Merkle.hashBits (compactEncode v) := rfl

def decodeCompact : (A : Ty) → List Bool → Option (A.Sem × List Bool)
  | .unit, bs => some ((), bs)
  | .sum _ _, [] => none
  | .sum A _, false :: bs => (decodeCompact A bs).map fun (x, tail) => (.inl x, tail)
  | .sum _ B, true :: bs => (decodeCompact B bs).map fun (y, tail) => (.inr y, tail)
  | .prod A B, bs => do
    let (x, rest) ← decodeCompact A bs
    let (y, tail) ← decodeCompact B rest
    some ((x,y), tail)

theorem decodeCompact_encode : ∀ {A : Ty} (v : A.Sem) (tail : List Bool),
    decodeCompact A (compactEncode v ++ tail) = some (v, tail)
  | .unit, (), _ => rfl
  | .sum _ _, .inl a, tail | .sum _ _, .inr a, tail => by
    simp only [compactEncode, Merkle.compactBits, List.cons_append, decodeCompact]
    rw [decodeCompact_encode a tail]
    rfl
  | .prod _ _, (a,b), tail => by
    simp only [compactEncode, Merkle.compactBits, List.append_assoc, decodeCompact]
    rw [decodeCompact_encode a (compactEncode b ++ tail)]
    simp only [Bind.bind, Option.bind]
    rw [decodeCompact_encode b tail]

/-- Natural switch labels after the jet tag, in Core catalog ID order. -/
def paths : List (List Nat) := [
  [1,1], [2,3,5], [2,2,5], [1,13,5], [1,5,5], [1,6,5], [1,7,5], [1,10,5],
  [1,8,5], [3,1,2], [3,1,1], [2,3,3], [2,3,4], [2,3,6], [2,2,3], [2,2,4],
  [2,2,6], [2,8,3], [2,8,4], [2,8,5], [2,8,6], [2,7,3], [2,7,4], [2,7,5],
  [2,7,6], [2,13,3], [2,13,4], [2,13,5], [2,13,6], [2,12,3], [2,12,4], [2,12,5],
  [2,12,6], [2,22,3], [2,22,4], [2,22,5], [2,22,6], [2,23,3], [2,23,4], [2,23,5],
  [2,23,6], [2,24,3], [2,24,4], [2,24,5], [2,24,6], [2,25,3], [2,25,4], [2,25,5],
  [2,25,6], [2,9,3], [2,9,4], [2,9,5], [2,9,6], [2,5,3], [2,5,4], [2,5,5],
  [2,5,6], [2,4,3], [2,4,4], [2,4,5], [2,4,6], [2,11,3], [2,11,4], [2,11,5],
  [2,11,6], [2,10,3], [2,10,4], [2,10,5], [2,10,6], [2,1,3], [2,1,4], [2,1,5],
  [2,1,6], [2,14,3], [2,14,4], [2,14,5], [2,14,6], [2,15,3], [2,15,4], [2,15,5],
  [2,15,6], [2,16,3], [2,16,4], [2,16,5], [2,16,6], [2,17,3], [2,17,4], [2,17,5],
  [2,17,6], [2,18,3], [2,18,4], [2,18,5], [2,18,6], [2,19,3], [2,19,4], [2,19,5],
  [2,19,6], [2,20,3], [2,20,4], [2,20,5], [2,20,6], [2,21,6], [1,13,1], [1,13,3],
  [1,13,4], [1,13,6], [7,1], [7,2], [1,5,1], [1,5,3], [1,5,4], [1,5,6],
  [1,6,1], [1,6,3], [1,6,4], [1,6,6], [1,7,1], [1,7,3], [1,7,4], [1,7,6],
  [1,8,1], [1,8,3], [1,8,4], [1,8,6], [1,9,1], [1,9,3], [1,9,4], [1,9,5],
  [1,9,6], [1,10,1], [1,10,3], [1,10,4], [1,10,6], [1,4,1], [1,4,3], [1,4,4],
  [1,4,5], [1,4,6], [1,2,1], [1,2,3], [1,2,4], [1,2,5], [1,2,6], [1,3,1],
  [1,3,3], [1,3,4], [1,3,5], [1,3,6], [1,12,3], [1,12,4], [1,12,5], [1,12,6],
  [1,11,1], [1,11,3], [1,11,4], [1,11,5], [1,11,6], [1,14,1,3], [1,14,2,2], [1,14,3,1],
  [1,14,1,4], [1,14,2,3], [1,14,3,2], [1,14,4,1], [1,14,1,5], [1,14,2,4], [1,14,3,3], [1,14,4,2],
  [1,14,5,1], [1,14,1,6], [1,14,2,5], [1,14,3,4], [1,14,4,3], [1,14,5,2], [1,14,6,1], [1,15,1,3],
  [1,15,2,2], [1,15,3,1], [1,15,1,4], [1,15,2,3], [1,15,3,2], [1,15,4,1], [1,15,1,5], [1,15,2,4],
  [1,15,3,3], [1,15,4,2], [1,15,5,1], [1,15,1,6], [1,15,2,5], [1,15,3,4], [1,15,4,3], [1,15,5,2],
  [1,15,6,1], [1,16,1,3], [1,16,2,2], [1,16,3,1], [1,16,1,4], [1,16,2,3], [1,16,3,2], [1,16,4,1],
  [1,16,1,5], [1,16,2,4], [1,16,3,3], [1,16,4,2], [1,16,5,1], [1,16,1,6], [1,16,2,5], [1,16,3,4],
  [1,16,4,3], [1,16,5,2], [1,16,6,1], [1,17,1,3], [1,17,2,2], [1,17,3,1], [1,17,1,4], [1,17,2,3],
  [1,17,3,2], [1,17,4,1], [1,17,1,5], [1,17,2,4], [1,17,3,3], [1,17,4,2], [1,17,5,1], [1,17,1,6],
  [1,17,2,5], [1,17,3,4], [1,17,4,3], [1,17,5,2], [1,17,6,1], [1,18,1,3], [1,18,1,4], [1,18,1,5],
  [1,18,1,6], [1,18,4,1], [1,18,4,2], [1,18,4,3], [1,18,5,1], [1,18,5,2], [1,18,6,1], [1,19,1,3],
  [1,19,1,4], [1,19,1,5], [1,19,1,6], [1,19,4,1], [1,19,4,2], [1,19,4,3], [1,19,5,1], [1,19,5,2],
  [1,19,6,1], [1,21,1,3], [1,21,1,4], [1,21,1,5], [1,21,1,6], [1,21,4,1], [1,21,4,2], [1,21,4,3],
  [1,21,5,1], [1,21,5,2], [1,21,6,1], [1,22,1,3], [1,22,1,4], [1,22,1,5], [1,22,1,6], [1,22,4,1],
  [1,22,4,2], [1,22,4,3], [1,22,5,1], [1,22,5,2], [1,22,6,1], [1,20,1,3], [1,20,1,4], [1,20,1,5],
  [1,20,1,6], [1,20,4,1], [1,20,4,2], [1,20,4,3], [1,20,5,1], [1,20,5,2], [1,20,6,1], [1,23,4,1],
  [1,23,4,2], [1,23,4,3], [1,23,5,1], [1,23,5,2], [1,23,6,1], [1,26,3], [1,26,4], [1,26,5],
  [1,26,6], [1,24,3], [1,24,4], [1,24,5], [1,24,6], [1,27,3], [1,27,4], [1,27,5],
  [1,27,6], [1,25,3], [1,25,4], [1,25,5], [1,25,6], [1,28,3], [1,28,4], [1,28,5],
  [1,28,6], [1,29,3], [1,29,4], [1,29,5], [1,29,6], [1,13,8], [3,1,6], [3,1,3,1],
  [3,1,3,2], [3,1,3,3], [3,1,3,4], [3,1,3,5], [3,1,3,6], [3,1,3,7], [3,1,3,8], [3,1,3,9],
  [3,1,3,10], [3,1,4], [3,1,5], [7,3], [4,35], [4,36], [4,37], [4,38],
  [4,39], [4,40], [4,41], [4,42], [4,43], [4,44], [4,23], [4,24],
  [4,25], [4,26], [4,27], [4,28], [4,29], [4,30], [4,7], [4,15],
  [4,8], [4,9], [4,10], [4,11], [4,12], [4,13], [4,14], [4,16],
  [4,17], [4,18], [4,19], [4,20], [4,21], [4,22], [4,2], [4,5],
  [4,6], [4,47], [4,46], [4,4,1], [4,3,1], [4,1,1], [5,2], [5,1]]

theorem paths_length : paths.length = CoreJet.count := by decide +kernel

abbrev JetId := Fin CoreJet.count

def path (i : JetId) := paths[i.val]'(by simpa only [← paths_length] using i.isLt)

def selector (network : Bool) : List Bool := if network then [false] else []

def coreJetWireCode (network : Bool) (i : JetId) :=
  selector network ++ (path i).flatMap encodeNatural

private def key (p : List Nat) := p.foldl (fun acc n => 64 * acc + n) 0

private def lookup (p : List Nat) :=
  if p.all (· ≤ 63) then (paths.map key).findIdx? (· == key p) else none

private def readPath : Nat → List Nat → List Bool → Option (Nat × List Bool)
  | 0, _, _ => none
  | fuel + 1, p, bs => do
    let (n, rest) ← decodeNatural bs
    let next := p ++ [n]
    match lookup next with
    | some i => some (i, rest)
    | none => readPath fuel next rest

def decodeCoreJetCode : Bool → List Bool → Option (Nat × List Bool)
  | false, bs | true, false :: bs => readPath 4 [] bs
  | _, _ => none

/-- Check intermediate switches so a shorter leaf cannot consume the start of a longer path. -/
private def accepts (i : Nat) : Nat → List Nat → List Nat → Bool
  | fuel + 1, p, n :: ns =>
    1 ≤ n && n ≤ 63 &&
      match lookup (p ++ [n]) with
      | some j => j == i && ns.isEmpty
      | none => accepts i fuel (p ++ [n]) ns
  | _, _, _ => false

set_option maxRecDepth 4096 in
private theorem all_paths : ∀ i : JetId, accepts i.val 4 [] (path i) = true := by
  decide +kernel

private theorem readPath_accepts {i k : Nat} {p ns : List Nat} (tail : List Bool)
    (h : accepts i k p ns = true) :
    readPath k p (ns.flatMap encodeNatural ++ tail) = some (i, tail) := by
  induction k generalizing p ns with
  | zero => cases ns <;> contradiction
  | succ k ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hl,hu⟩, h⟩ := h
      simp only [readPath, List.flatMap_cons, List.append_assoc,
        decodeNatural_encodeNatural n hl (by omega), Bind.bind, Option.bind]

      cases e : lookup (p ++ [n]) with
      | none => exact ih (by simpa only [e] using h)
      | some j =>
        simp [e] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl

theorem decodeCoreJetCode_roundtrip (network : Bool) (i : JetId) (tail : List Bool) :
    decodeCoreJetCode network (coreJetWireCode network i ++ tail) = some (i.val, tail) := by
  cases network <;> exact readPath_accepts tail (all_paths i)

theorem coreJetWireCode_prefix_free {network : Bool} {i j : JetId} {xs ys : List Bool}
    (h : coreJetWireCode network i ++ xs = coreJetWireCode network j ++ ys) :
    i = j ∧ xs = ys := by
  have e := congrArg (decodeCoreJetCode network) h
  rw [decodeCoreJetCode_roundtrip, decodeCoreJetCode_roundtrip, Option.some.injEq,
    Prod.mk.injEq] at e
  exact ⟨Fin.ext e.1, e.2⟩

/-- Wire records retain hidden children and use absolute indices. -/
structure WireNode where
  tag : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

def WireNode.children (n : WireNode) : List Nat :=
  if n.tag < 4 then [n.left, n.right]
  else if n.tag < 8 then [n.left]
  else []

def hidden (wire : List WireNode) (i : Nat) : Prop :=
  ∃ n, wire[i]? = some n ∧ n.tag = 12

def ValidEdges (wire : List WireNode) (i : Nat) (n : WireNode) : Prop :=
  (∀ c ∈ n.children, c < i) ∧
  ((∃ c ∈ n.children, hidden wire c) →
    n.tag = 1 ∧ ¬ (hidden wire n.left ∧ hidden wire n.right))

/-- Visit children before their parent.
Completed indices form a prefix, so a repeated visit emits nothing. -/
inductive Postorder (wire : List WireNode) : Nat → List Nat → Nat → Prop where
  | nil (next) : Postorder wire next [] next
  | seen {next i rest stop} : i < next → Postorder wire next rest stop →
      Postorder wire next (i :: rest) stop
  | visit {next i rest stop n} : next ≤ i → wire[i]? = some n →
      Postorder wire next n.children i → Postorder wire (i+1) rest stop →
      Postorder wire next (i :: rest) stop

structure ValidWireDag (wire : List WireNode) (jetCount : Nat := CoreJet.count) : Prop where
  count : 1 ≤ wire.length ∧ wire.length ≤ 8000000
  root : ¬ hidden wire (wire.length - 1)
  edges : ∀ i n, wire[i]? = some n → ValidEdges wire i n
  tags : ∀ n ∈ wire, n.tag ≤ 10 ∨ n.tag = 12 ∨ n.tag = 14 ∨
    (n.tag = 16 ∧ n.right < 32) ∨ (n.tag = 24 ∧ n.left < jetCount)
  canonical : Postorder wire 0 [wire.length - 1] wire.length

end Simplicity.Codec
