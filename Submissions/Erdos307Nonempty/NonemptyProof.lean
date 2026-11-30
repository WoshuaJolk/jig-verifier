import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Basic

namespace Submissions.Erdos307Nonempty.NonemptyProof

/-- Any solution to Erdős 307 uses two nonempty sets: an empty set has reciprocal sum
    zero in ℚ, so the product cannot be 1. -/
theorem proof :
    ∀ P Q : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ q ∈ Q, q.Prime) →
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 →
      P.Nonempty ∧ Q.Nonempty := by
  intro P Q hP hQ hprod
  constructor
  · by_contra hne
    have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hPempty] at hprod
    simp at hprod
  · by_contra hne
    have hQempty : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hQempty] at hprod
    simp at hprod

end Submissions.Erdos307Nonempty.NonemptyProof
