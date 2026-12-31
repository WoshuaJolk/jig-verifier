import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

namespace Statements.Erdos850LemmaM

/-- If every prime dividing c^b - 1 also divides c^a - 1 (c ≥ 2, 1 ≤ a < b), then a = 1, b = 2 and c + 1 is a power of 2. -/
abbrev statement : Prop :=
  ∀ c a b : ℕ, 2 ≤ c → 1 ≤ a → a < b →
    (∀ q, q.Prime → q ∣ c ^ b - 1 → q ∣ c ^ a - 1) → a = 1 ∧ b = 2 ∧ ∃ m, c + 1 = 2 ^ m

theorem target : statement := sorry

end Statements.Erdos850LemmaM
