/-!
# Erdős problem 336: the maximal exact order is attained

For every `r ≥ 2` some basis of order at most `r` has the largest finite
exact order, so the function `h` in Erdős problem 336 exists. This is the
first conjunct of `Statements.Erdos336ExactOrderLimit.statement`; finiteness
goes back to Erdős and Graham (1980). Definitions match that statement.
-/

namespace Statements.Erdos336AttainedMaxima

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

def Attainable (r k : Nat) : Prop :=
  ∃ A, OrderAtMost A r ∧ ExactOrder A k

abbrev statement : Prop :=
  ∃ h : Nat → Nat, ∀ r ≥ 2, Attainable r (h r) ∧ ∀ k, Attainable r k → k ≤ h r

theorem target : statement := sorry

end Statements.Erdos336AttainedMaxima
