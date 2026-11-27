import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic

namespace Submissions.Erdos68WilsonReflection.Proof

/-- `p ∣ a - 1` for `a ≥ 1` is the same as `a = 1` in `ZMod p`. -/
private lemma dvd_sub_one_iff {p a : ℕ} (ha : 1 ≤ a) :
    p ∣ a - 1 ↔ (a : ZMod p) = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha, Nat.cast_one, sub_eq_zero]

/-- The reflection identity `(p-1-n)! * n! = (-1)^(n+1)` in `ZMod p`. -/
private lemma reflect {p : ℕ} [hp : Fact p.Prime] :
    ∀ n : ℕ, n < p →
      ((p - 1 - n).factorial : ZMod p) * (n.factorial : ZMod p) = (-1) ^ (n + 1)
  | 0, _ => by simp [ZMod.wilsons_lemma]
  | n + 1, h => by
    have ih := reflect (p := p) n (by omega)
    obtain ⟨k, hk⟩ : ∃ k, p - 1 - n = k + 1 := ⟨p - 1 - (n + 1), by omega⟩
    have hk2 : p - 1 - (n + 1) = k := by omega
    rw [hk, Nat.factorial_succ] at ih
    rw [hk2, Nat.factorial_succ]
    have hcast : ((k : ZMod p) + 1) = -((n : ZMod p) + 1) := by
      have hsum : k + 1 + (n + 1) = p := by omega
      have h2 : ((k + 1 + (n + 1) : ℕ) : ZMod p) = 0 := by rw [hsum, ZMod.natCast_self]
      push_cast at h2
      linear_combination h2
    push_cast at ih ⊢
    rw [hcast] at ih
    linear_combination -ih

theorem proof : ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∀ n : ℕ, n < p → Odd n → p ∣ n.factorial - 1 →
      p ∣ (p - 1 - n).factorial - 1) ∧
    p ∣ (p - 2).factorial - 1 ∧
    ∀ m : ℕ, p - 2 < m → ¬p ∣ m.factorial - 1 := by
  intro p hp h5
  have : Fact p.Prime := ⟨hp⟩
  have hodd : ∀ n : ℕ, n < p → Odd n → p ∣ n.factorial - 1 →
      p ∣ (p - 1 - n).factorial - 1 := by
    intro n hn hno hdvd
    rw [dvd_sub_one_iff (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))] at hdvd
    rw [dvd_sub_one_iff (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have h := reflect n hn
    rw [hdvd, mul_one, (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hno)).neg_one_pow] at h
    exact h
  refine ⟨hodd, ?_, ?_⟩
  · have h := hodd 1 (by omega) odd_one (by simp)
    have : p - 1 - 1 = p - 2 := by omega
    rwa [this] at h
  · intro m hm hdvd
    rw [dvd_sub_one_iff (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))] at hdvd
    rcases Nat.lt_or_ge m p with hlt | hge
    · have hm1 : m = p - 1 := by omega
      rw [hm1, ZMod.wilsons_lemma] at hdvd
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        have : (1 : ZMod p) + 1 = 0 := by
          calc (1 : ZMod p) + 1 = -1 + 1 := by rw [hdvd]
            _ = 0 := by ring
        push_cast; rw [← this]; ring
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have hz : ((m.factorial : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_factorial hp.pos hge
      rw [hz] at hdvd
      exact zero_ne_one hdvd

end Submissions.Erdos68WilsonReflection.Proof
