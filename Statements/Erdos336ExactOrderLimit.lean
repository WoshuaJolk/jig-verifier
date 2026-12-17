/-!
# Erdős problem 336

For `r ≥ 2` let `h(r)` be the largest finite exact order of a basis of order
at most `r`. Is `lim h(r)/r² = 1/3`?

Order at most `r` lets the number of summands vary with `n`, up to `r`
(Bloom's gloss, and Plagne's `X(r)`). Exact order is the least fixed length
that represents every sufficiently large natural. Repetitions are allowed,
and `0` is usable only when it belongs to `A`.
-/

namespace Statements.Erdos336ExactOrderLimit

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

/-- `h r` is attained and bounds every attainable exact order, for `r ≥ 2`. -/
def Extremal (h : Nat → Nat) : Prop :=
  ∀ r ≥ 2, Attainable r (h r) ∧ ∀ k, Attainable r k → k ≤ h r

/-- For each positive `d`, eventually `|h(r)/r² − 1/3| < 1/d`, with both
strict inequalities multiplied by `3 d r²`. -/
def TendsToOneThird (h : Nat → Nat) : Prop :=
  ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
    d * (3 * h r) < d * r ^ 2 + 3 * r ^ 2 ∧
    d * r ^ 2 < d * (3 * h r) + 3 * r ^ 2

/-- An extremal `h` exists, and every extremal `h` has `h(r)/r² → 1/3`. -/
abbrev statement : Prop :=
  (∃ h, Extremal h) ∧ ∀ h, Extremal h → TendsToOneThird h

theorem target : statement := sorry

end Statements.Erdos336ExactOrderLimit
