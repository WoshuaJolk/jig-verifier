import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace Submissions.Erdos68FactorialMinusOneGcd.Proof

private lemma gcd_dvd_quot (i j : ℕ) (hij : i ≤ j) :
    Nat.gcd (i.factorial - 1) (j.factorial - 1) ∣ j.factorial / i.factorial - 1 := by
  obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial hij
  have hi : 0 < i.factorial := Nat.factorial_pos i
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · have := Nat.factorial_pos j; rw [ht, h, mul_zero] at this; omega
    · exact h
  have hq : j.factorial / i.factorial = t := by
    rw [ht, Nat.mul_div_cancel_left t hi]
  rw [hq]
  -- j! - 1 = (i! - 1) * t + (t - 1)
  have hsplit : j.factorial - 1 = (i.factorial - 1) * t + (t - 1) := by
    rw [ht]
    have h1 : 1 ≤ i.factorial := hi
    obtain ⟨a, ha⟩ : ∃ a, i.factorial = a + 1 := ⟨i.factorial - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
    rw [ha, hb]
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  set g := Nat.gcd (i.factorial - 1) (j.factorial - 1)
  have hg1 : g ∣ (i.factorial - 1) * t := Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) t
  have hg2 : g ∣ j.factorial - 1 := Nat.gcd_dvd_right _ _
  rw [hsplit] at hg2
  exact (Nat.dvd_add_right hg1).mp hg2

theorem proof :
    (∀ i j : ℕ, 1 ≤ i → i ≤ j →
      Nat.gcd (i.factorial - 1) (j.factorial - 1) ∣
        j.factorial / i.factorial - 1) ∧
    ∀ n : ℕ, 1 ≤ n →
      Nat.Coprime (n.factorial - 1) ((n + 1).factorial - 1) := by
  refine ⟨fun i j _ hij => gcd_dvd_quot i j hij, ?_⟩
  intro n hn
  have h := gcd_dvd_quot n (n + 1) (Nat.le_succ n)
  have hq : (n + 1).factorial / n.factorial - 1 = n := by
    rw [Nat.factorial_succ, Nat.mul_div_cancel _ (Nat.factorial_pos n)]
    omega
  rw [hq] at h
  set g := Nat.gcd (n.factorial - 1) ((n + 1).factorial - 1)
  -- g divides n, hence n!, and also n! - 1, so g divides 1.
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos h (by omega)
  have hgfac : g ∣ n.factorial := Nat.dvd_factorial hgpos (Nat.le_of_dvd (by omega) h)
  have hgm : g ∣ n.factorial - 1 := Nat.gcd_dvd_left _ _
  have h1 : g ∣ n.factorial - (n.factorial - 1) := Nat.dvd_sub hgfac hgm
  have hf : n.factorial - (n.factorial - 1) = 1 := by
    have := Nat.factorial_pos n; omega
  rw [hf] at h1
  exact Nat.dvd_one.mp h1

end Submissions.Erdos68FactorialMinusOneGcd.Proof
