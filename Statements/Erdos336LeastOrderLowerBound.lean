/-!
# Erdős problem 336: a quadratic lower bound for every least order

For every `r ≥ 2` there is a basis whose least variable order is exactly `r`
and whose exact order `k` satisfies `r² + 3r ≤ 3k + 4`. Hence
`liminf g(r)/r² ≥ 1/3` for Erdős–Graham's least-order `g(r)`, and the same
for the at-most `h(r) ≥ g(r)`. The constant `1/3` is Grekos's (1988), and
Plagne (2004) gives `⌊r(r + 4)/3⌋ ≤ X(r)`. Definitions match
`Statements.Erdos336ExactOrderLimit`.
-/

namespace Statements.Erdos336LeastOrderLowerBound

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

/-- Erdős–Graham's `ord(A) = r`: the least variable bound that works. -/
def VariableOrder (A : Nat → Prop) (r : Nat) : Prop :=
  OrderAtMost A r ∧ ∀ j < r, ¬ OrderAtMost A j

abbrev statement : Prop :=
  ∀ r : Nat, 2 ≤ r → ∃ (A : Nat → Prop) (k : Nat),
    VariableOrder A r ∧ ExactOrder A k ∧ r * r + 3 * r ≤ 3 * k + 4

theorem target : statement := sorry

end Statements.Erdos336LeastOrderLowerBound
