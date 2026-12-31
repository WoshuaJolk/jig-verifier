import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

namespace Statements.Erdos850TwiceOddBase

abbrev statement : Prop :=
  ∀ x y c a b : ℕ, x ≠ y → 2 ≤ c → Odd c → 1 ≤ a → 1 ≤ b →
    ((x + 2).primeFactors = (y + 2).primeFactors → ¬ (x = 2 * c ^ a ∧ y = 2 * c ^ b)) ∧
    (x.primeFactors = y.primeFactors → (x + 1).primeFactors = (y + 1).primeFactors →
      ¬ (x + 2 = 2 * c ^ a ∧ y + 2 = 2 * c ^ b))

theorem target : statement := sorry

end Statements.Erdos850TwiceOddBase
