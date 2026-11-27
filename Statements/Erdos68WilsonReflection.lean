import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Group.Nat.Even

namespace Statements.Erdos68WilsonReflection

/-- Wilson reflection for the denominators `n! - 1`: an odd occurrence
`p ∣ n! - 1` with `n < p` reflects to `p ∣ (p - 1 - n)! - 1`. In particular
every prime `p ≥ 5` divides `(p - 2)! - 1`, and `p - 2` is the last index at
which `p` divides a denominator. -/
abbrev statement : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∀ n : ℕ, n < p → Odd n → p ∣ n.factorial - 1 →
      p ∣ (p - 1 - n).factorial - 1) ∧
    p ∣ (p - 2).factorial - 1 ∧
    ∀ m : ℕ, p - 2 < m → ¬p ∣ m.factorial - 1

theorem target : statement := sorry

end Statements.Erdos68WilsonReflection
