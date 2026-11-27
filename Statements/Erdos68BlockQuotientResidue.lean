import Mathlib.Data.Nat.Factorial.Basic

namespace Statements.Erdos68BlockQuotientResidue

/-- For `2 ≤ n ≤ m`, put `K = ⌊m/n⌋`. Then `(n!)^K` divides `m!`, and the
residue `m! mod (n! - 1)` used in the scaled finite sum equals the residue of
the block quotient `W = m!/(n!)^K`. In particular it equals `W` itself when
`W < n! - 1`. -/
abbrev statement : Prop :=
  ∀ m n : ℕ, 2 ≤ n → n ≤ m →
    n.factorial ^ (m / n) ∣ m.factorial ∧
    m.factorial % (n.factorial - 1) =
      (m.factorial / n.factorial ^ (m / n)) % (n.factorial - 1)

theorem target : statement := sorry

end Statements.Erdos68BlockQuotientResidue
