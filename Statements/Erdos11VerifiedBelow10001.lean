import Mathlib.Data.Nat.Squarefree

namespace Statements.Erdos11VerifiedBelow10001

/-- Kernel-checkable bounded case of Erdős Problem 11, verified range extended to 10^4. -/
abbrev statement : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n ≤ 10000 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem target : statement := sorry

end Statements.Erdos11VerifiedBelow10001
