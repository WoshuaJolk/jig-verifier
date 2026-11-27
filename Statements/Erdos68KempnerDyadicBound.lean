import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace Statements.Erdos68KempnerDyadicBound

/-- A divisor `d` of `m!` all of whose prime factors exceed `n ≥ 1` satisfies
`d ≤ 16^(m*J)` whenever `m ≤ n * 2^J`. Applied to `d = n! - 1`: if the row
`1/(n! - 1)` is cleared by `m!`, then `n! - 1 ≤ 16^(m*J)` for every `J` with
`m ≤ n * 2^J`, so the clearing scale is at least of order `n log n / log log n`. -/
abbrev statement : Prop :=
  (∀ d n m J : ℕ, 1 ≤ n → d ∣ m.factorial →
    (∀ p : ℕ, p.Prime → p ∣ d → n < p) →
    m ≤ n * 2 ^ J → d ≤ 16 ^ (m * J)) ∧
  ∀ n m J : ℕ, n.factorial - 1 ∣ m.factorial →
    m ≤ n * 2 ^ J → n.factorial - 1 ≤ 16 ^ (m * J)

theorem target : statement := sorry

end Statements.Erdos68KempnerDyadicBound
