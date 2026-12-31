import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

namespace Submissions.Erdos850SporadicPair75.Main

theorem proof :
    let x := 75
    let y := 1215
    x ≠ y ∧
      x.primeFactors = y.primeFactors ∧
      (x + 1).primeFactors = (y + 1).primeFactors ∧
      (x + 2).primeFactors ≠ (y + 2).primeFactors := by
  dsimp only
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h1217 : Nat.Prime 1217 := by norm_num
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (75 : ℕ) = 3 * 5 ^ 2 by norm_num, show (1215 : ℕ) = 3 ^ 5 * 5 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) h5, Nat.primeFactors_prime_pow (by norm_num) h3,
      h3.primeFactors, h5.primeFactors]
  · rw [show (75 + 1 : ℕ) = 2 ^ 2 * 19 by norm_num, show (1215 + 1 : ℕ) = 2 ^ 6 * 19 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  · rw [show (75 + 2 : ℕ) = 7 * 11 by norm_num, show (1215 + 2 : ℕ) = 1217 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num), h7.primeFactors, h11.primeFactors,
      h1217.primeFactors]
    intro h
    have : (7 : ℕ) ∈ ({1217} : Finset ℕ) := by rw [← h]; simp
    simp at this

end Submissions.Erdos850SporadicPair75.Main
