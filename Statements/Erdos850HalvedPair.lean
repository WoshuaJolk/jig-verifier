import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.IsPrimePow

namespace Statements.Erdos850HalvedPair

/-- In an Erdős 850 solution x < y with x even and y ≡ x (mod 4), none of
x/2, x/2 + 1, y/2, y/2 + 1 is a prime power. -/
abbrev statement : Prop :=
  ∀ x y : ℕ, x < y →
    x.primeFactors = y.primeFactors →
    (x + 1).primeFactors = (y + 1).primeFactors →
    (x + 2).primeFactors = (y + 2).primeFactors →
    2 ∣ x → 4 ∣ y - x →
    ¬ (IsPrimePow (x / 2) ∨ IsPrimePow (x / 2 + 1) ∨ IsPrimePow (y / 2) ∨ IsPrimePow (y / 2 + 1))

theorem target : statement := sorry

end Statements.Erdos850HalvedPair
