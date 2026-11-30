import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Basic

namespace Statements.Erdos307Nonempty

/-- In any solution to Erdős Problem 307 both sets must be nonempty: if either
    Finset were empty its reciprocal sum would be 0 in ℚ, so the product could
    not equal 1. -/
abbrev statement : Prop :=
  ∀ P Q : Finset ℕ,
    (∀ p ∈ P, p.Prime) → (∀ q ∈ Q, q.Prime) →
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 →
    P.Nonempty ∧ Q.Nonempty

theorem target : statement := sorry

end Statements.Erdos307Nonempty
