import SimplicityCore.Spec.Jets.Word
import SimplicityCore.Spec.Term

/-! Core Simplicity bit operations, half adder, and recursive `2^n`-bit full adder from the paper. -/

namespace Simplicity.Paper

variable {J : Ty → Ty → Type}

/-! ## Bit operations and the half adder (§2) -/

def notTerm : Term J .two .two :=
  .comp (.pair .iden .unit) (.case (.injr .unit) (.injl .unit))

theorem notTerm_isCore : (notTerm (J := J)).IsCore :=
  ⟨⟨trivial, trivial⟩, trivial, trivial⟩

theorem notTerm_correct (a : Ty.two.Sem) :
    CoreJet.toBit ((notTerm (J := J)).evalCore notTerm_isCore a) = !CoreJet.toBit a := by
  cases a <;> rfl

def toBit (a : Ty.two.Sem) : Nat := (CoreJet.toBit a).toNat

def halfAdder : Term J (.prod .two .two) (.prod .two .two) :=
  .case (.drop (.pair (.injl .unit) .iden)) (.drop (.pair .iden notTerm))

theorem halfAdder_isCore : (halfAdder (J := J)).IsCore :=
  ⟨⟨trivial, trivial⟩, trivial, notTerm_isCore⟩

/-- In Theorem 2.2 the carry is the high bit. -/
theorem halfAdder_correct (a b : Ty.two.Sem) :
    let (c, s) := (halfAdder (J := J)).evalCore halfAdder_isCore (a, b)
    toBit a + toBit b = 2 * toBit c + toBit s := by
  cases a <;> cases b <;> rfl

/-! ## Full addition on words (Appendix B) -/

/-- Add the low halves first and pass their carry to the high halves. -/
def fullAdder : (n : Nat) → Term J (.prod (.prod (.word n) (.word n)) .two) (.prod .two (.word n))
  | 0 =>
      -- Add the two bits, add the carry to their sum, then combine the carries.
      .comp (.pair (.take halfAdder) (.drop .iden))
        (.comp
          (.pair (.take (.take .iden))
            (.comp (.pair (.take (.drop .iden)) (.drop .iden)) halfAdder))
          (.pair (.case (.drop (.take .iden)) (.injr .unit)) (.drop (.drop .iden))))
  | n + 1 =>
      .comp
        (.pair
          (.take (.pair (.take (.take .iden)) (.drop (.take .iden))))
          (.comp (.pair (.take (.pair (.take (.drop .iden)) (.drop (.drop .iden)))) (.drop .iden))
            (fullAdder n)))
        (.comp
          (.pair (.drop (.drop .iden))
            (.comp (.pair (.take .iden) (.drop (.take .iden))) (fullAdder n)))
          (.pair (.drop (.take .iden)) (.pair (.drop (.drop .iden)) (.take .iden))))

theorem fullAdder_isCore : (n : Nat) → (fullAdder (J := J) n).IsCore
  | 0 => by simp [fullAdder, Term.IsCore, halfAdder, notTerm]
  | n + 1 => by simp [fullAdder, Term.IsCore, fullAdder_isCore n]

def wordValue (n : Nat) (a : (Ty.word n).Sem) :=
  ((Ty.wordEquiv n).toFun a).toNat

theorem wordValue_pair (n : Nat) (a b : (Ty.word n).Sem) :
    wordValue (n + 1) (a, b) = 2 ^ (2 ^ n) * wordValue n a + wordValue n b := by
  simp only [wordValue, Ty.wordEquiv, BitVec.toNat_cast, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq, Nat.mul_comm]

/-- Theorem B.1 for words of width 2^n, with exact natural-number arithmetic. -/
theorem fullAdder_correct : (n : Nat) → (a b : (Ty.word n).Sem) → (cin : Ty.two.Sem) →
    let (cout, s) := (fullAdder (J := J) n).evalCore (fullAdder_isCore n) ((a, b), cin)
    wordValue n a + wordValue n b + toBit cin = 2 ^ (2 ^ n) * toBit cout + wordValue n s
  | 0, a, b, cin => by
      cases a <;> cases b
      all_goals cases cin <;> rfl
  | n + 1, (ah, al), (bh, bl), cin => by
      let lowSum := (fullAdder (J := J) n).evalCore (fullAdder_isCore n) ((al, bl), cin)
      have low := fullAdder_correct n al bl cin
      have high := fullAdder_correct n ah bh lowSum.1

      -- Scale the high equation so the two occurrences of the carry cancel.
      have scaled := congrArg (2 ^ (2 ^ n) * ·) high
      simp only [lowSum, Nat.mul_add, ← Nat.mul_assoc] at scaled
      dsimp only [fullAdder, Term.evalCore]
      rw [wordValue_pair, wordValue_pair, wordValue_pair, Nat.pow_succ 2 n, Nat.mul_two, Nat.pow_add]
      omega

/-! ## Agreement with the word jet -/

/-- Adapt the jet's carry-first layout to the paper's carry-last layout. -/
def carryFirst (w : WordWidth) : Term J (Inputs.carry2.ty w.bit) w.bit.tagged :=
  .comp (.pair (.drop .iden) (.take .iden)) (fullAdder w.bit.exp)

theorem carryFirst_isCore (w : WordWidth) : (carryFirst (J := J) w).IsCore :=
  ⟨⟨trivial, trivial⟩, fullAdder_isCore _⟩

/-- Check all four catalog widths of 8, 16, 32 and 64 bits. -/
theorem fullAdder_eq_sum (w : WordWidth) (cin : Ty.two.Sem) (a b : w.bit.word.Sem) :
    (carryFirst (J := J) w).evalCore (carryFirst_isCore w) (cin, (a, b)) =
      WordJet.sum w.bit (CoreJet.toBit cin) (w.bit.read a) (w.bit.read b) := by
  have eq := fullAdder_correct (J := J) w.bit.exp a b cin
  change (fullAdder (J := J) w.bit.exp).evalCore (fullAdder_isCore _) ((a, b), cin) = _
  dsimp only [WordJet.sum, BitWidth.read, BitWidth.write, wordValue, toBit] at eq ⊢
  generalize (fullAdder (J := J) w.bit.exp).evalCore (fullAdder_isCore _) ((a, b), cin) = r at eq ⊢
  obtain ⟨c, s⟩ := r
  have hs := ((Ty.wordEquiv w.bit.exp).toFun s).isLt

  apply Prod.ext
  · -- The sum fits in one word exactly when the carry is zero.
    simp only [eq]
    cases c <;> simp [Nat.not_le.mpr hs]
    all_goals rfl
  · -- Reducing the exact sum modulo the word size removes the carry.
    rw [← (Ty.wordEquiv w.bit.exp).left_inv s]
    apply congrArg (Ty.wordEquiv w.bit.exp).invFun
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod,
      eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

end Simplicity.Paper
