import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

namespace Statements.Erdos850LemmaP

/-- If every prime dividing c^b + 1 also divides c^a + 1 (c ≥ 2, 1 ≤ a < b), then (c, a, b) = (2, 1, 3). -/
abbrev statement : Prop :=
  ∀ c a b : ℕ, 2 ≤ c → 1 ≤ a → a < b →
    (∀ q, q.Prime → q ∣ c ^ b + 1 → q ∣ c ^ a + 1) → c = 2 ∧ a = 1 ∧ b = 3

theorem target : statement := sorry

end Statements.Erdos850LemmaP
