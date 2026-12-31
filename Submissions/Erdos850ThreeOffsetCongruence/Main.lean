import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

namespace Submissions.Erdos850ThreeOffsetCongruence.Main

theorem proof :
    ∀ x y : ℕ, x ≠ y →
      x.primeFactors = y.primeFactors →
      (x + 1).primeFactors = (y + 1).primeFactors →
      (x + 2).primeFactors = (y + 2).primeFactors →
      2 ≤ x ∧ Nat.ModEq 6 x y ∧
        Nat.ModEq (∏ p ∈ (x * (x + 1) * (x + 2)).primeFactors, p) x y := by
  intro x y hne h0 h1 h2
  have hx2 : 2 ≤ x := by
    by_contra hlt
    interval_cases x
    · -- x = 0: y has no prime factors, so y ≤ 1
      have hy : y.primeFactors = ∅ := by rw [← h0]; simp
      rw [Nat.primeFactors_eq_empty] at hy
      rcases hy with rfl | rfl
      · exact hne rfl
      · simp [Nat.prime_two.primeFactors] at h1
    · have hy : y.primeFactors = ∅ := by rw [← h0]; simp
      rw [Nat.primeFactors_eq_empty] at hy
      rcases hy with rfl | rfl
      · simp [Nat.prime_two.primeFactors] at h1
      · exact hne rfl
  -- every prime dividing one of the three terms divides y - x
  have key : ∀ p ∈ (x * (x + 1) * (x + 2)).primeFactors, (p : ℤ) ∣ (y : ℤ) - x := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hpp).1 hpd with hpd | hpd
    · rcases (Nat.Prime.dvd_mul hpp).1 hpd with hpd | hpd
      · have : p ∈ y.primeFactors := by
          rw [← h0]; exact Nat.mem_primeFactors.2 ⟨hpp, hpd, by omega⟩
        have hy := Nat.dvd_of_mem_primeFactors this
        exact Int.dvd_sub (Int.natCast_dvd_natCast.2 hy) (Int.natCast_dvd_natCast.2 hpd)
      · have : p ∈ (y + 1).primeFactors := by
          rw [← h1]; exact Nat.mem_primeFactors.2 ⟨hpp, hpd, by omega⟩
        have hy := Nat.dvd_of_mem_primeFactors this
        have := Int.dvd_sub (Int.natCast_dvd_natCast.2 hy) (Int.natCast_dvd_natCast.2 hpd)
        push_cast at this
        simpa using this
    · have : p ∈ (y + 2).primeFactors := by
        rw [← h2]; exact Nat.mem_primeFactors.2 ⟨hpp, hpd, by omega⟩
      have hy := Nat.dvd_of_mem_primeFactors this
      have := Int.dvd_sub (Int.natCast_dvd_natCast.2 hy) (Int.natCast_dvd_natCast.2 hpd)
      push_cast at this
      simpa using this
  have hprod : x ≡ y [MOD ∏ p ∈ (x * (x + 1) * (x + 2)).primeFactors, p] := by
    rw [Nat.modEq_iff_dvd, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime ?_ key
    intro p hp q hq hpq
    exact Nat.isCoprime_iff_coprime.2 <|
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).2 hpq
  have hN : x * (x + 1) * (x + 2) ≠ 0 := by positivity
  have h2mem : 2 ∈ (x * (x + 1) * (x + 2)).primeFactors := by
    refine Nat.mem_primeFactors.2 ⟨Nat.prime_two, ?_, hN⟩
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right ⟨k, by omega⟩ _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ⟨k + 1, by omega⟩ _) _
  have h3mem : 3 ∈ (x * (x + 1) * (x + 2)).primeFactors := by
    refine Nat.mem_primeFactors.2 ⟨Nat.prime_three, ?_, hN⟩
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h | h
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) _) _
    · exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (by omega)) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (by omega)) _) _
  have h6 : 6 ∣ ∏ p ∈ (x * (x + 1) * (x + 2)).primeFactors, p := by
    have := Finset.prod_dvd_prod_of_subset {2, 3} _ (fun p => p)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
    simpa using this
  exact ⟨hx2, Nat.ModEq.of_dvd h6 hprod, hprod⟩

end Submissions.Erdos850ThreeOffsetCongruence.Main
