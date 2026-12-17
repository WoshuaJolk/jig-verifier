/-!
# Erdős problem 336: a uniform quadratic bound on exact order

Every basis of order at most `r` with exact order `k` satisfies
`4k + 3 ≤ 9r² + 6r`, so `limsup h(r)/r² ≤ 9/4`. This is weaker than the
published `5/4` (Erdős–Graham 1980) and `1/2` (Nash 1993), but holds for
every `r`. Definitions match `Statements.Erdos336ExactOrderLimit`.
-/

namespace Statements.Erdos336UniformUpperBound

/-- `n` is a sum of exactly `k` members of `A`, with repetition. -/
def Represents (A : Nat → Prop) (k n : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

/-- Every large `n` is a sum of at most `r` members of `A`. -/
def OrderAtMost (A : Nat → Prop) (r : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ k ≤ r, Represents A k n

/-- Every large `n` is a sum of exactly `k` members of `A`. -/
def CoversExactly (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, Represents A k n

/-- `k` is the least length that covers exactly. -/
def ExactOrder (A : Nat → Prop) (k : Nat) : Prop :=
  CoversExactly A k ∧ ∀ j < k, ¬ CoversExactly A j

abbrev statement : Prop :=
  ∀ (A : Nat → Prop) (r k : Nat),
    OrderAtMost A r → ExactOrder A k → 4 * k + 3 ≤ 9 * r ^ 2 + 6 * r

theorem target : statement := sorry

end Statements.Erdos336UniformUpperBound
