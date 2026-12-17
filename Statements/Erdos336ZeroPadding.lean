/-!
# Erdős problem 336: a basis whose exact order exceeds its order omits zero

If `A` has order at most `r` and exact order `k > r`, then `0 ∉ A`:
otherwise every short representation pads with zeros to length `r`,
contradicting the minimality of `k`. Definitions match
`Statements.Erdos336ExactOrderLimit`.
-/

namespace Statements.Erdos336ZeroPadding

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
    OrderAtMost A r → ExactOrder A k → r < k → ¬ A 0

theorem target : statement := sorry

end Statements.Erdos336ZeroPadding
