import SimplicityCore.Spec.Paper.Examples

namespace Simplicity.Paper

variable {J : Ty → Ty → Type}

def toBit (a : Ty.two.Sem) : Nat := (CoreJet.toBit a).toNat

def halfAdder : Term J (.prod .two .two) (.prod .two .two) :=
  .case (.drop (.pair (.injl .unit) .iden)) (.drop (.pair .iden notTerm))

theorem halfAdder_isCore : (halfAdder (J := J)).IsCore :=
  ⟨⟨trivial, trivial⟩, trivial, notTerm_isCore⟩

/-- Theorem 2.2. The carry is the high bit. -/
theorem halfAdder_correct (a b : Ty.two.Sem) :
    let (c, s) := (halfAdder (J := J)).evalCore halfAdder_isCore (a, b)
    toBit a + toBit b = 2 * toBit c + toBit s := by
  cases a <;> cases b <;> rfl

/-- Appendix B. Add the low halves first and pass their carry to the high halves. -/
def fullAdder : (n : Nat) →
    Term J (.prod (.prod (.word n) (.word n)) .two) (.prod .two (.word n))
  | 0 =>
    .comp (.pair (.take halfAdder) (.drop .iden))
      (.comp (.pair (.take (.take .iden))
                    (.comp (.pair (.take (.drop .iden)) (.drop .iden)) halfAdder))
             (.pair (.case (.drop (.take .iden)) (.injr .unit)) (.drop (.drop .iden))))
  | n + 1 =>
    .comp (.pair (.take (.pair (.take (.take .iden)) (.drop (.take .iden))))
                 (.comp (.pair (.take (.pair (.take (.drop .iden)) (.drop (.drop .iden))))
                               (.drop .iden)) (fullAdder n)))
      (.comp (.pair (.drop (.drop .iden))
                    (.comp (.pair (.take .iden) (.drop (.take .iden))) (fullAdder n)))
             (.pair (.drop (.take .iden)) (.pair (.drop (.drop .iden)) (.take .iden))))

theorem fullAdder_isCore (n : Nat) : (fullAdder (J := J) n).IsCore := by
  induction n with
  | zero => simp only [fullAdder, Term.IsCore, halfAdder, notTerm, and_self]
  | succ n ih => simp only [fullAdder, Term.IsCore, ih, and_self]

def wordValue (n : Nat) (a : (Ty.word n).Sem) := ((Ty.wordEquiv n).toFun a).toNat

theorem wordValue_pair (n : Nat) (a b : (Ty.word n).Sem) :
    wordValue (n + 1) (a, b) = 2 ^ (2 ^ n) * wordValue n a + wordValue n b := by
  simp only [wordValue, Ty.wordEquiv, BitVec.toNat_cast, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq, Nat.mul_comm]

private theorem combine_halves {k ah al bh bl c mid hi lo out : Nat}
    (l : al + bl + c = k * mid + lo) (h : ah + bh + mid = k * out + hi) :
    k * ah + al + (k * bh + bl) + c = k * k * out + (k * hi + lo) := by
  have e := congrArg (k * ·) h
  simp only [Nat.mul_add, ← Nat.mul_assoc] at e
  omega

/-- Theorem B.1 for words of width 2^n, with exact natural-number arithmetic. -/
theorem fullAdder_correct (n : Nat) (a b : (Ty.word n).Sem) (cin : Ty.two.Sem) :
    let (cout, s) := (fullAdder (J := J) n).evalCore (fullAdder_isCore n) ((a, b), cin)
    wordValue n a + wordValue n b + toBit cin = 2 ^ (2 ^ n) * toBit cout + wordValue n s := by
  induction n generalizing cin with
  | zero => cases a <;> cases b <;> cases cin <;> rfl
  | succ n ih =>
    obtain ⟨ah, al⟩ := a
    obtain ⟨bh, bl⟩ := b
    let add := (fullAdder (J := J) n).evalCore (fullAdder_isCore n)
    let l := add ((al, bl), cin)
    let h := add ((ah, bh), l.1)
    change wordValue (n + 1) (ah, al) + wordValue (n + 1) (bh, bl) + toBit cin =
      2 ^ (2 ^ (n + 1)) * toBit h.1 + wordValue (n + 1) (h.2, l.2)
    rw [wordValue_pair, wordValue_pair, wordValue_pair, Nat.pow_succ 2 n, Nat.mul_two, Nat.pow_add]
    exact combine_halves (ih al bl cin) (ih ah bh l.1)

/-- Adapt the jet's carry-first layout to the paper's carry-last layout. -/
def carryFirst (w : WordWidth) : Term J (Inputs.carry2.ty w.bit) w.bit.tagged :=
  .comp (.pair (.drop .iden) (.take .iden)) (fullAdder w.bit.exp)

theorem carryFirst_isCore (w : WordWidth) : (carryFirst (J := J) w).IsCore :=
  ⟨⟨trivial, trivial⟩, fullAdder_isCore _⟩

private theorem sum_unique (w : BitWidth) (x y : w.Vec) (cin : Bool)
    (c : Ty.two.Sem) (s : w.word.Sem)
    (eq : x.toNat + y.toNat + cin.toNat = 2 ^ w.bits * toBit c + (w.read s).toNat) :
    (c, s) = WordJet.sum w cin x y := by
  have hs := (w.read s).isLt
  apply Prod.ext
  · change c = CoreJet.ofBit (decide (2 ^ w.bits ≤ x.toNat + y.toNat + cin.toNat))
    rw [eq]
    cases c with
    | inl => rw [decide_eq_false (by simpa [toBit] using Nat.not_le.mpr hs)]; rfl
    | inr => rw [decide_eq_true (by simp [toBit])]; rfl
  · change s = w.write (x + y + BitVec.ofNat _ cin.toNat)
    have hv : x + y + BitVec.ofNat _ cin.toNat = w.read s := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod,
          Nat.add_mod_mod, eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    rw [hv]
    exact ((Ty.wordEquiv w.exp).left_inv s).symm

/-- All four catalog widths (8, 16, 32 and 64). -/
theorem fullAdder_eq_sum (w : WordWidth) (cin : Ty.two.Sem) (a b : w.bit.word.Sem) :
    (carryFirst (J := J) w).evalCore (carryFirst_isCore w) (cin, (a, b)) =
      WordJet.sum w.bit (CoreJet.toBit cin) (w.bit.read a) (w.bit.read b) :=
  sum_unique _ _ _ _ _ _ (fullAdder_correct (J := J) w.bit.exp a b cin)

end Simplicity.Paper
