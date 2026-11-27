import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace Submissions.Erdos68BlockQuotientResidue.Proof

/-- `(n!)^k` divides `(n*k)!`. -/
private lemma pow_factorial_dvd (n : ℕ) : ∀ k : ℕ, n.factorial ^ k ∣ (n * k).factorial
  | 0 => by simp
  | k + 1 => by
    have ih := pow_factorial_dvd n k
    have h : (n * k).factorial * n.factorial ∣ (n * k + n).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add (n * k) n
    rw [pow_succ, show n * (k + 1) = n * k + n by ring]
    exact (Nat.mul_dvd_mul_right ih _).trans h

theorem proof : ∀ m n : ℕ, 2 ≤ n → n ≤ m →
    n.factorial ^ (m / n) ∣ m.factorial ∧
    m.factorial % (n.factorial - 1) =
      (m.factorial / n.factorial ^ (m / n)) % (n.factorial - 1) := by
  intro m n _ _
  have hdvd : n.factorial ^ (m / n) ∣ m.factorial :=
    (pow_factorial_dvd n (m / n)).trans (Nat.factorial_dvd_factorial (Nat.mul_div_le m n))
  refine ⟨hdvd, ?_⟩
  set d := n.factorial - 1
  set W := m.factorial / n.factorial ^ (m / n)
  have hW : m.factorial = W * n.factorial ^ (m / n) := (Nat.div_mul_cancel hdvd).symm
  have hone : n.factorial ≡ 1 [MOD d] := by
    have : n.factorial = d + 1 := by have := Nat.factorial_pos n; omega
    rw [this]
    exact (Nat.add_modEq_left)
  have hpow : n.factorial ^ (m / n) ≡ 1 [MOD d] := by
    simpa using hone.pow (m / n)
  have : W * n.factorial ^ (m / n) ≡ W * 1 [MOD d] := Nat.ModEq.mul_left W hpow
  rw [mul_one, ← hW] at this
  exact this

end Submissions.Erdos68BlockQuotientResidue.Proof
