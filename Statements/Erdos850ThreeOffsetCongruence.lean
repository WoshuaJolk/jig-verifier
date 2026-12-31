import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq

namespace Statements.Erdos850ThreeOffsetCongruence

/-- Any three-offset pair has x ≥ 2 and x ≡ y modulo rad(x(x+1)(x+2)), in particular modulo 6. -/
abbrev statement : Prop :=
  ∀ x y : ℕ, x ≠ y →
    x.primeFactors = y.primeFactors →
    (x + 1).primeFactors = (y + 1).primeFactors →
    (x + 2).primeFactors = (y + 2).primeFactors →
    2 ≤ x ∧ Nat.ModEq 6 x y ∧
      Nat.ModEq (∏ p ∈ (x * (x + 1) * (x + 2)).primeFactors, p) x y

theorem target : statement := sorry

end Statements.Erdos850ThreeOffsetCongruence
