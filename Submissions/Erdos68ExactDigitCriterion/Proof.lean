import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

namespace Submissions.Erdos68ExactDigitCriterion.Proof

noncomputable def factorialDigit (x : ℝ) (m : ℕ) : ℤ :=
  ⌊(m.factorial : ℝ) * x⌋ -
    (m : ℤ) * ⌊((m - 1).factorial : ℝ) * x⌋

private lemma scale_succ (x : ℝ) (s : ℕ) :
    ((s + 1).factorial : ℝ) * x =
      (((s + 1 : ℕ) : ℤ) * ⌊(s.factorial : ℝ) * x⌋ : ℤ) +
        ((s + 1 : ℕ) : ℝ) * Int.fract ((s.factorial : ℝ) * x) := by
  rw [Nat.factorial_succ]
  push_cast
  have := Int.floor_add_fract ((s.factorial : ℝ) * x)
  linear_combination (-(s : ℝ) - 1) * this

private lemma digit_succ (x : ℝ) (s : ℕ) :
    factorialDigit x (s + 1) =
      ⌊((s + 1 : ℕ) : ℝ) * Int.fract ((s.factorial : ℝ) * x)⌋ := by
  unfold factorialDigit
  rw [scale_succ, Int.floor_intCast_add, Nat.add_sub_cancel]
  push_cast
  ring

private lemma fract_succ (x : ℝ) (s : ℕ) :
    Int.fract (((s + 1).factorial : ℝ) * x) =
      Int.fract (((s + 1 : ℕ) : ℝ) * Int.fract ((s.factorial : ℝ) * x)) := by
  rw [scale_succ, Int.fract_intCast_add]

private lemma forward (x : ℝ) (s : ℕ)
    (h : ∀ m : ℕ, s < m → factorialDigit x m = 0) :
    ∃ z : ℤ, (s.factorial : ℝ) * x = z := by
  set f : ℕ → ℝ := fun k => Int.fract (((s + k).factorial : ℝ) * x) with hf
  -- exact growth law f k * s! = f 0 * (s+k)!
  have key : ∀ k : ℕ, f k * (s.factorial : ℝ) = f 0 * ((s + k).factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := h (s + k + 1) (by omega)
      rw [digit_succ] at hd
      have hfk0 : 0 ≤ Int.fract (((s + k).factorial : ℝ) * x) := Int.fract_nonneg _
      have hlt : ((s + k + 1 : ℕ) : ℝ) * Int.fract (((s + k).factorial : ℝ) * x) < 1 := by
        have := Int.floor_eq_zero_iff.mp hd
        exact this.2
      have hge : 0 ≤ ((s + k + 1 : ℕ) : ℝ) * Int.fract (((s + k).factorial : ℝ) * x) :=
        mul_nonneg (by positivity) hfk0
      have hstep : f (k + 1) = ((s + k + 1 : ℕ) : ℝ) * f k := by
        simp only [hf]
        rw [show s + (k + 1) = (s + k) + 1 by ring, fract_succ,
          Int.fract_eq_self.mpr ⟨hge, hlt⟩]
      rw [hstep, show s + (k + 1) = (s + k) + 1 by ring, Nat.factorial_succ]
      push_cast
      calc ((s : ℝ) + k + 1) * f k * (s.factorial : ℝ)
          = ((s : ℝ) + k + 1) * (f k * (s.factorial : ℝ)) := by ring
        _ = ((s : ℝ) + k + 1) * (f 0 * ((s + k).factorial : ℝ)) := by rw [ih]
        _ = f 0 * (((s : ℝ) + k + 1) * ((s + k).factorial : ℝ)) := by ring
  have hf0 : f 0 = 0 := by
    by_contra hne
    have hpos : 0 < f 0 := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne)
    obtain ⟨k, hk⟩ := exists_nat_gt ((s.factorial : ℝ) / f 0)
    have h1 : f k < 1 := Int.fract_lt_one _
    have hsf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have h2 : f 0 * ((s + k).factorial : ℝ) < s.factorial := by
      rw [← key k]; nlinarith
    have h3 : (k : ℝ) ≤ ((s + k).factorial : ℝ) := by
      exact_mod_cast le_trans (by omega : k ≤ s + k) (Nat.self_le_factorial (s + k))
    have h4 : (s.factorial : ℝ) < f 0 * k := by
      rw [div_lt_iff₀ hpos] at hk; linarith
    nlinarith
  refine ⟨⌊(s.factorial : ℝ) * x⌋, ?_⟩
  have : Int.fract ((s.factorial : ℝ) * x) = 0 := by simpa [hf] using hf0
  rw [Int.fract, sub_eq_zero] at this
  exact this

private lemma backward (x : ℝ) (s : ℕ) (z : ℤ) (hz : (s.factorial : ℝ) * x = z) :
    ∀ m : ℕ, s < m → factorialDigit x m = 0 := by
  intro m hm
  obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial (show s ≤ m - 1 by omega)
  have h1 : ((m - 1).factorial : ℝ) * x = ((t * z : ℤ) : ℝ) := by
    rw [ht]; push_cast; rw [← hz]; ring
  have h2 : (m.factorial : ℝ) * x = ((m * (t * z) : ℤ) : ℝ) := by
    have hm' : m.factorial = m * (m - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    rw [hm']; push_cast
    rw [mul_assoc, h1]; push_cast; ring
  unfold factorialDigit
  rw [h1, h2, Int.floor_intCast, Int.floor_intCast]
  ring

theorem proof :
    (∀ x : ℝ, ∀ s : ℕ,
      (∀ m : ℕ, s < m → factorialDigit x m = 0) ↔
        ∃ z : ℤ, (s.factorial : ℝ) * x = z) ∧
    ∀ x : ℝ,
      Irrational x ↔ ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ factorialDigit x m ≠ 0 := by
  have iff : ∀ x : ℝ, ∀ s : ℕ,
      (∀ m : ℕ, s < m → factorialDigit x m = 0) ↔
        ∃ z : ℤ, (s.factorial : ℝ) * x = z := fun x s =>
    ⟨forward x s, fun ⟨z, hz⟩ => backward x s z hz⟩
  refine ⟨iff, fun x => ⟨?_, ?_⟩⟩
  · intro hx N
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := (iff x N).mp (fun m hm => hcon m hm.le)
    apply hx
    refine ⟨(z : ℚ) / (N.factorial : ℚ), ?_⟩
    have hN : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    push_cast
    rw [div_eq_iff hN, mul_comm, hz]
  · intro h
    rintro ⟨q, rfl⟩
    set b := q.den
    have hb : 0 < b := q.den_pos
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hb (le_refl b)
    have hz : (b.factorial : ℝ) * (q : ℝ) = ((t * q.num : ℤ) : ℝ) := by
      rw [ht, Rat.cast_def]
      have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      push_cast
      field_simp
      ring
    obtain ⟨m, hm, hne⟩ := h (b + 1)
    exact hne (backward (q : ℝ) b _ hz m (by omega))

end Submissions.Erdos68ExactDigitCriterion.Proof
