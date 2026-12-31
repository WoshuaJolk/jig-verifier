import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

namespace Statements.Erdos850NoPrimePowerTerms

/-- In any three-offset pair for Erdős 850, each of the six terms has at least two distinct prime factors. -/
abbrev statement : Prop :=
  ∀ x y : ℕ, x ≠ y →
    x.primeFactors = y.primeFactors →
    (x + 1).primeFactors = (y + 1).primeFactors →
    (x + 2).primeFactors = (y + 2).primeFactors →
    ∀ i ≤ 2, 2 ≤ (x + i).primeFactors.card ∧ 2 ≤ (y + i).primeFactors.card

theorem target : statement := sorry

end Statements.Erdos850NoPrimePowerTerms
