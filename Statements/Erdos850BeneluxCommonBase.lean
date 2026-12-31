import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

namespace Statements.Erdos850BeneluxCommonBase

/-- A two-offset pair x < y whose aligned terms (offset 0 or offset 1) are powers of a common base is in the Erdős family (2^m - 2, 2^m (2^m - 2)). -/
abbrev statement : Prop :=
  ∀ x y c a b : ℕ, 0 < x → x < y →
    x.primeFactors = y.primeFactors →
    (x + 1).primeFactors = (y + 1).primeFactors → 2 ≤ c →
    ((x = c ^ a ∧ y = c ^ b) ∨ (x + 1 = c ^ a ∧ y + 1 = c ^ b)) →
    ∃ m, 2 ≤ m ∧ x = 2 ^ m - 2 ∧ y = 2 ^ m * (2 ^ m - 2)

theorem target : statement := sorry

end Statements.Erdos850BeneluxCommonBase
