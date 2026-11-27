import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace Statements.Erdos68FactorialMinusOneGcd

/-- For `1 ≤ i ≤ j`, the common divisor of `i! - 1` and `j! - 1` divides
`j!/i! - 1`; in particular consecutive denominators `n! - 1` and
`(n+1)! - 1` are coprime for every `n ≥ 1`. -/
abbrev statement : Prop :=
  (∀ i j : ℕ, 1 ≤ i → i ≤ j →
    Nat.gcd (i.factorial - 1) (j.factorial - 1) ∣
      j.factorial / i.factorial - 1) ∧
  ∀ n : ℕ, 1 ≤ n →
    Nat.Coprime (n.factorial - 1) ((n + 1).factorial - 1)

theorem target : statement := sorry

end Statements.Erdos68FactorialMinusOneGcd
