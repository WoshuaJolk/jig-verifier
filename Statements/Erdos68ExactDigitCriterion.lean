import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Statements.Erdos68ExactDigitCriterion

noncomputable def factorialDigit (x : ℝ) (m : ℕ) : ℤ :=
  ⌊(m.factorial : ℝ) * x⌋ -
    (m : ℤ) * ⌊((m - 1).factorial : ℝ) * x⌋

/-- For every real `x` and every `s`, all canonical factorial digits of `x`
beyond `s` vanish exactly when `s! * x` is an integer. Consequently a real
number is irrational exactly when its canonical factorial digits are nonzero
at arbitrarily large indices, the converse of the Erdős 68 digit criterion. -/
abbrev statement : Prop :=
  (∀ x : ℝ, ∀ s : ℕ,
    (∀ m : ℕ, s < m → factorialDigit x m = 0) ↔
      ∃ z : ℤ, (s.factorial : ℝ) * x = z) ∧
  ∀ x : ℝ,
    Irrational x ↔ ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ factorialDigit x m ≠ 0

theorem target : statement := sorry

end Statements.Erdos68ExactDigitCriterion
