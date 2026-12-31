import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.IsPrimePow

namespace Statements.Erdos850BeneluxPrimePow

/-- A two-offset pair x < y with a prime power among x, x+1, y, y+1 has x + 1 a Mersenne prime and y = x(x + 2). -/
abbrev statement : Prop :=
  ∀ x y : ℕ, 0 < x → x < y →
    x.primeFactors = y.primeFactors →
    (x + 1).primeFactors = (y + 1).primeFactors →
    (IsPrimePow x ∨ IsPrimePow (x + 1) ∨ IsPrimePow y ∨ IsPrimePow (y + 1)) →
    (x + 1).Prime ∧ (∃ m, x + 2 = 2 ^ m) ∧ y = x * (x + 2)

theorem target : statement := sorry

end Statements.Erdos850BeneluxPrimePow
