/-!
# Erdős problem 336, least-order formulation (Erdős–Graham's `g(r)`)

For `r ≥ 2` let `g(r)` be the largest finite exact order of a basis whose
least variable order is exactly `r`, as in Erdős and Graham, *On bases with
an exact order* (1980), concluding remark 1. The maximum is attained for
every `r ≥ 2`, and `g(r)/r² → 1/3`. Definitions match
`Statements.Erdos336ExactOrderLimit`, plus the least variable order.
-/

namespace Statements.Erdos336LeastOrderLimit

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

def AttainableLeast (r k : Nat) : Prop :=
  ∃ A, VariableOrder A r ∧ ExactOrder A k

/-- `g r` is attained and bounds every attainable exact order, for `r ≥ 2`. -/
def ExtremalLeast (g : Nat → Nat) : Prop :=
  ∀ r ≥ 2, AttainableLeast r (g r) ∧ ∀ k, AttainableLeast r k → k ≤ g r

/-- For each positive `d`, eventually `|g(r)/r² − 1/3| < 1/d`, with both
strict inequalities multiplied by `3 d r²`. -/
def TendsToOneThird (g : Nat → Nat) : Prop :=
  ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
    d * (3 * g r) < d * r ^ 2 + 3 * r ^ 2 ∧
    d * r ^ 2 < d * (3 * g r) + 3 * r ^ 2

abbrev statement : Prop :=
  (∃ g, ExtremalLeast g) ∧ ∀ g, ExtremalLeast g → TendsToOneThird g

theorem target : statement := sorry

end Statements.Erdos336LeastOrderLimit
