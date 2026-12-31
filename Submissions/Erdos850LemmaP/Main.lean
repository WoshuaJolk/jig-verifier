import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

namespace Submissions.Erdos850LemmaP.Main

theorem geom (c m : ℕ) :
    (c + 2) * (1 + ∑ j ∈ Finset.range m, (c + 1) ^ (2 * j + 1) * c) =
      (c + 1) ^ (2 * m + 1) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    ring

theorem four_pow_ge (m : ℕ) (hm : 2 ≤ m) : 2 * (2 * m + 1) ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

theorem size_bound (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (hne : ¬(b = 2 ∧ m = 1)) :
    (b + 1) * (2 * m + 1) < b ^ (2 * m + 1) + 1 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    have hb3 : 3 ≤ b := by omega
    have : 9 * b ≤ b ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right b (Nat.mul_le_mul hb3 hb3)
    show (b + 1) * (2 * 1 + 1) < b ^ (2 * 1 + 1) + 1
    norm_num
    omega
  · have h4 : 4 ^ m ≤ b ^ (2 * m) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) m
    have := four_pow_ge m h
    rw [pow_succ]
    nlinarith

theorem bang :
    ∀ b n : ℕ, 2 ≤ b → 1 ≤ n →
      (b ^ n + 1).primeFactors ⊆ (b + 1).primeFactors → n = 1 ∨ (b = 2 ∧ n = 3) := by
  intro b n hb hn hsub
  have hdvd : ∀ q, q.Prime → q ∣ b ^ n + 1 → q ∣ b + 1 := fun q hq hqd =>
    Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.2 ⟨hq, hqd, by positivity⟩))
  have hbn : b ≤ b ^ n := Nat.le_self_pow (by omega) b
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- even exponent: every prime factor of b^n + 1 is 2
    exfalso
    have honly : ∀ q, q.Prime → q ∣ b ^ n + 1 → q = 2 := by
      intro q hq hqd
      have h1 : (b : ℤ) ≡ -1 [ZMOD q] :=
        (Int.modEq_iff_dvd.2 (by
          have := Int.natCast_dvd_natCast.2 (hdvd q hq hqd)
          push_cast at this
          simpa [sub_neg_eq_add] using this)).symm
      have h2 : (b : ℤ) ^ n + 1 ≡ 2 [ZMOD q] := by
        have := (h1.pow n).add_right 1
        have he : ((-1 : ℤ)) ^ n = 1 := Even.neg_one_pow ⟨m, hm⟩
        rw [he, one_add_one_eq_two] at this
        exact this
      have h3 : (q : ℤ) ∣ 2 := by
        have := (Int.ModEq.dvd h2.symm)
        have h4 : (q : ℤ) ∣ (b : ℤ) ^ n + 1 := by exact_mod_cast hqd
        have := dvd_sub h4 this
        simpa using this
      have : q ∣ 2 := by exact_mod_cast h3
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this
    obtain ⟨k, hpow⟩ : ∃ k, b ^ n + 1 = 2 ^ k :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by positivity) (fun hq hqd => honly _ hq hqd)⟩
    have hk : 2 ≤ k := by
      by_contra hk
      have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4 : 4 ∣ b ^ n + 1 := by
      rw [hpow]
      exact Dvd.dvd.trans (by norm_num : 4 ∣ 2 ^ 2) (pow_dvd_pow 2 hk)
    have hbodd : Odd b := by
      by_contra hbe
      rw [Nat.not_odd_iff_even] at hbe
      have : 2 ∣ b ^ n := (even_iff_two_dvd.1 hbe).pow (by omega) |>.trans (dvd_refl _)
      omega
    obtain ⟨t, rfl⟩ := hbodd
    have hmod : (2 * t + 1) ^ n % 4 = 1 := by
      rw [hm, ← two_mul, pow_mul, Nat.pow_mod]
      have : (2 * t + 1) ^ 2 % 4 = 1 := by
        ring_nf; omega
      rw [this]; simp
    omega
  · -- odd exponent n = 2m + 1
    subst hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · left; rfl
    right
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    set Φ := 1 + ∑ j ∈ Finset.range m, (c + 1) ^ (2 * j + 1) * c with hΦ
    have hgeom : (c + 1 + 1) * Φ = (c + 1) ^ (2 * m + 1) + 1 := by
      rw [show c + 1 + 1 = c + 2 by ring]; exact geom c m
    have hΦ0 : Φ ≠ 0 := by omega
    have hΦn : Φ ∣ 2 * m + 1 := by
      rw [← Nat.factorization_le_iff_dvd hΦ0 (by omega)]
      intro q
      by_cases hq : q.Prime
      swap
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
      by_cases hqΦ : q ∣ Φ
      swap
      · simp [Nat.factorization_eq_zero_of_not_dvd hqΦ]
      have hqb1 : q ∣ c + 1 + 1 := hdvd q hq (hgeom ▸ Dvd.dvd.mul_left hqΦ _)
      have hq2 : q ≠ 2 := by
        rintro rfl
        have hc : 2 ∣ c := by omega
        have : 2 ∣ ∑ j ∈ Finset.range m, (c + 1) ^ (2 * j + 1) * c :=
          Finset.dvd_sum fun j _ => Dvd.dvd.mul_left hc _
        omega
      have hqodd : Odd q := hq.odd_of_ne_two hq2
      have hqb : ¬q ∣ c + 1 := by
        intro h
        have : q ∣ 1 := (Nat.dvd_add_right h).1 hqb1
        exact hq.one_lt.ne' (Nat.dvd_one.1 this)
      have := Fact.mk hq
      have hlte := padicValNat.pow_add_pow (x := c + 1) (y := 1) hqodd hqb1 hqb
        (n := 2 * m + 1) (by exact odd_two_mul_add_one m)
      rw [one_pow, ← hgeom, padicValNat.mul (by omega) hΦ0] at hlte
      rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
      omega
    have hle : Φ ≤ 2 * m + 1 := Nat.le_of_dvd (by omega) hΦn
    by_contra hne
    have hne' : ¬(c + 1 = 2 ∧ m = 1) := by
      rintro ⟨h1, h2⟩; exact hne ⟨h1, by omega⟩
    have := size_bound (c + 1) m hb hm1 hne'
    have : (c + 1 + 1) * Φ ≤ (c + 1 + 1) * (2 * m + 1) := Nat.mul_le_mul_left _ hle
    omega

theorem proof :
    ∀ c a b : ℕ, 2 ≤ c → 1 ≤ a → a < b →
      (∀ q, q.Prime → q ∣ c ^ b + 1 → q ∣ c ^ a + 1) → c = 2 ∧ a = 1 ∧ b = 3 := by
  intro c a b hc ha hab h
  set g := Nat.gcd a b with hg
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have hgle : g ≤ a := Nat.le_of_dvd (by omega) hga
  obtain ⟨b', hb'⟩ := hgb
  have hc1 : 1 ≤ c ^ b := Nat.one_le_pow _ _ (by omega)
  have hcg1 : 1 ≤ c ^ g := Nat.one_le_pow _ _ (by omega)
  -- every prime of c^b + 1 divides c^g + 1
  have key : ∀ q, q.Prime → q ∣ c ^ b + 1 → q ∣ c ^ g + 1 := by
    intro q hq hqb
    have hqa := h q hq hqb
    have h2a : q ∣ c ^ (2 * a) - 1 := by
      have : c ^ (2 * a) - 1 = (c ^ a + 1) * (c ^ a - 1) := by
        rw [mul_comm 2 a, pow_mul, ← Nat.sq_sub_sq, one_pow]
      rw [this]; exact Dvd.dvd.mul_right hqa _
    have h2b : q ∣ c ^ (2 * b) - 1 := by
      have : c ^ (2 * b) - 1 = (c ^ b + 1) * (c ^ b - 1) := by
        rw [mul_comm 2 b, pow_mul, ← Nat.sq_sub_sq, one_pow]
      rw [this]; exact Dvd.dvd.mul_right hqb _
    have h2g : q ∣ c ^ (2 * g) - 1 := by
      have := Nat.dvd_gcd h2a h2b
      rwa [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left] at this
    have hfac : c ^ (2 * g) - 1 = (c ^ g + 1) * (c ^ g - 1) := by
      rw [mul_comm 2 g, pow_mul, ← Nat.sq_sub_sq, one_pow]
    rw [hfac] at h2g
    rcases (Nat.Prime.dvd_mul hq).1 h2g with h1 | h1
    · exact h1
    · have hsub : c ^ g - 1 ∣ c ^ b - 1 := by
        have := Nat.sub_dvd_pow_sub_pow (x := c ^ g) (y := 1) (n := b')
        rwa [one_pow, ← pow_mul, ← hb'] at this
      have hqm : q ∣ c ^ b - 1 := dvd_trans h1 hsub
      have hq2 : q ∣ 2 := by
        have := Nat.dvd_sub hqb hqm
        rwa [show c ^ b + 1 - (c ^ b - 1) = 2 by omega] at this
      have hq2' : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hq2
      subst hq2'
      have hcodd : ¬ 2 ∣ c := by
        intro h2c
        have : 2 ∣ c ^ b := dvd_pow h2c (by omega)
        omega
      have : ¬ 2 ∣ c ^ g := fun h2 => hcodd (Nat.prime_two.dvd_of_dvd_pow h2)
      omega
  have hC : 2 ≤ c ^ g := le_trans hc (Nat.le_self_pow (by omega) c)
  have hb'1 : 1 ≤ b' := by
    rcases Nat.eq_zero_or_pos b' with h0 | h0
    · subst h0; omega
    · exact h0
  have hsubset : ((c ^ g) ^ b' + 1).primeFactors ⊆ (c ^ g + 1).primeFactors := by
    intro q hqm
    rw [← pow_mul, ← hb'] at hqm
    have hq := Nat.prime_of_mem_primeFactors hqm
    exact Nat.mem_primeFactors.2 ⟨hq, key q hq (Nat.dvd_of_mem_primeFactors hqm), by omega⟩
  rcases bang (c ^ g) b' hC hb'1 hsubset with h1 | ⟨hC2, hb3⟩
  · subst h1; omega
  · have hg1 : g = 1 := by
      by_contra hne
      have : c ^ 2 ≤ c ^ g := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    rw [hg1, pow_one] at hC2
    subst hC2
    have hb3' : b = 3 := by rw [hb', hg1, hb3]
    subst hb3'
    refine ⟨rfl, ?_, rfl⟩
    by_contra ha1
    have ha2 : a = 2 := by omega
    subst ha2
    have := h 3 (by norm_num) (by norm_num)
    norm_num at this

end Submissions.Erdos850LemmaP.Main
