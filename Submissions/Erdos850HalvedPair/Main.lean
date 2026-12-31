import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.IsPrimePow
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

namespace Submissions.Erdos850HalvedPair.Main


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

theorem pow_of_support (q m : ℕ) (hq : q.Prime) (h : q.primeFactors = m.primeFactors) :
    ∃ n, 1 ≤ n ∧ m = q ^ n := by
  rw [hq.primeFactors] at h
  have hm0 : m ≠ 0 := by rintro rfl; simp at h
  obtain ⟨k, hm⟩ : ∃ k, m = q ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hm0 (p := q) (fun {d} hd hdd => by
      have : d ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hd, hdd, hm0⟩
      rw [← h] at this
      simpa using this)⟩
  refine ⟨k, ?_, hm⟩
  by_contra h0
  have h1 : m = 1 := by rw [hm, show k = 0 by omega, pow_zero]
  subst h1
  simp at h

/-- If `q ∣ C - 1` and `q ∣ C ^ n + 1` then `q ∣ 2`. -/
theorem dvd_two_of_dvd_sub_one {q C n : ℕ} (hC : 1 ≤ C) (hq : q ∣ C - 1)
    (h : q ∣ C ^ n + 1) : q ∣ 2 := by
  have h1 : q ∣ C ^ n - 1 := by
    have := Nat.sub_dvd_pow_sub_pow C 1 n
    rw [one_pow] at this
    exact hq.trans this
  have hCn : 1 ≤ C ^ n := Nat.one_le_pow _ _ hC
  have := Nat.dvd_sub h h1
  rwa [show C ^ n + 1 - (C ^ n - 1) = 2 by omega] at this

theorem sq_pow_sub_one (c a : ℕ) : c ^ (2 * a) - 1 = (c ^ a + 1) * (c ^ a - 1) := by
  rw [pow_mul', ← Nat.sq_sub_sq, one_pow]

/-- A prime dividing `c^a + 1` and `c^b + 1` divides `c^g - 1` or `c^g + 1`, `g = gcd a b`. -/
theorem prime_dvd_gcd_pow {q c a b : ℕ} (hq : q.Prime) (ha : q ∣ c ^ a + 1)
    (hb : q ∣ c ^ b + 1) :
    q ∣ c ^ Nat.gcd a b - 1 ∨ q ∣ c ^ Nat.gcd a b + 1 := by
  have h2a : q ∣ c ^ (2 * a) - 1 := by rw [sq_pow_sub_one]; exact ha.mul_right _
  have h2b : q ∣ c ^ (2 * b) - 1 := by rw [sq_pow_sub_one]; exact hb.mul_right _
  have hg := Nat.dvd_gcd h2a h2b
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, sq_pow_sub_one] at hg
  rcases (Nat.Prime.dvd_mul hq).1 hg with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- `c ^ g + 1` is a power of two only for `g = 1` (when `c ≥ 2`). -/
theorem pow_add_one_eq_two_pow {c g m : ℕ} (hc : 2 ≤ c) (hg : 1 ≤ g)
    (h : c ^ g + 1 = 2 ^ m) : g = 1 := by
  have hcg : c ≤ c ^ g := Nat.le_self_pow (by omega) c
  have hm : m ≠ 0 := by rintro rfl; simp at h; omega
  have heven : Even (c ^ g + 1) := by rw [h, Nat.even_pow]; exact ⟨even_two, hm⟩
  have hcodd : ¬Even c := by
    intro hce
    have : Even (c ^ g) := Nat.even_pow.2 ⟨hce, by omega⟩
    exact (Nat.not_even_iff_odd.2 (Even.add_one this)) heven
  have hsub : (c ^ g + 1).primeFactors ⊆ (c + 1).primeFactors := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rw [h] at hqd
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 (hqp.dvd_of_dvd_pow hqd)
    subst hq2
    refine Nat.mem_primeFactors.2 ⟨Nat.prime_two, ?_, by omega⟩
    rw [Nat.not_even_iff_odd] at hcodd
    exact even_iff_two_dvd.1 hcodd.add_one
  rcases bang c g hc hg hsub with h1 | ⟨rfl, _⟩
  · exact h1
  · exact absurd even_two hcodd

/-- `S ≡ d (mod c)` for `S = ∑_{i<d} (c+1)^i`. -/
theorem geom_sum_mod (c d : ℕ) : ∃ t, ∑ i ∈ Finset.range d, (c + 1) ^ i = d + c * t := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + d + c * t, ?_⟩
    rw [Finset.sum_range_succ, ← geom_sum_mul_add c d, ht]
    ring

theorem bernoulli_strict (c d : ℕ) (hc : 1 ≤ c) (hd : 2 ≤ d) : d * c + 1 < (c + 1) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => nlinarith
  | succ d hd ih =>
    rw [pow_succ]
    have := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < c + 1)
    have e : (d * c + 1) * (c + 1) = d * c * c + ((d + 1) * c + 1) := by ring
    omega

/-- Core of Lemma M: if every prime of `C^d - 1` divides `C - 1` (`C, d ≥ 2`), then `d = 2`
and `C + 1` is a power of two. -/
theorem minus_core {C d : ℕ} (hC : 2 ≤ C) (hd : 2 ≤ d)
    (h : ∀ q, q.Prime → q ∣ C ^ d - 1 → q ∣ C - 1) : d = 2 ∧ ∃ m, C + 1 = 2 ^ m := by
  rcases Nat.even_or_odd d with ⟨e, he⟩ | ⟨e, he⟩
  · -- d = 2e: every prime of C^e + 1 is 2
    have hde : d = 2 * e := by omega
    have honly : ∀ q, q.Prime → q ∣ C ^ e + 1 → q = 2 := by
      intro q hq hqd
      have : q ∣ C ^ d - 1 := by rw [hde, sq_pow_sub_one]; exact hqd.mul_right _
      have h2 := dvd_two_of_dvd_sub_one (by omega) (h q hq this) hqd
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2
    obtain ⟨k, hk⟩ : ∃ k, C ^ e + 1 = 2 ^ k :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
        (fun {q} hq hqd => honly q hq hqd)⟩
    have he1 := pow_add_one_eq_two_pow hC (by omega) hk
    subst he1
    exact ⟨by omega, k, by simpa using hk⟩
  · -- d odd ≥ 3: impossible
    exfalso
    obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
    set S := ∑ i ∈ Finset.range d, (c + 1) ^ i with hS
    have hgeom : S * c + 1 = (c + 1) ^ d := geom_sum_mul_add c d
    have hS0 : S ≠ 0 := by
      intro h0; rw [h0] at hgeom
      have : 1 < (c + 1) ^ d := Nat.one_lt_pow (by omega) (by omega)
      omega
    obtain ⟨t, ht⟩ := geom_sum_mod c d
    have hSd : S ∣ d := by
      rw [← Nat.factorization_le_iff_dvd hS0 (by omega)]
      intro q
      by_cases hq : q.Prime
      swap
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
      by_cases hqS : q ∣ S
      swap
      · simp [Nat.factorization_eq_zero_of_not_dvd hqS]
      have hqc : q ∣ c := by
        have := h q hq (by rw [← hgeom]; simp; exact hqS.mul_right _)
        simpa using this
      have hqd : q ∣ d := by
        have : q ∣ d + c * t := ht ▸ hqS
        exact (Nat.dvd_add_left (hqc.mul_right t)).1 this
      have hq2 : q ≠ 2 := by
        rintro rfl
        rw [he] at hqd
        omega
      have hqodd : Odd q := hq.odd_of_ne_two hq2
      have hqx : ¬q ∣ c + 1 := by
        intro h'
        have : q ∣ 1 := (Nat.dvd_add_right hqc).1 h'
        exact hq.one_lt.ne' (Nat.dvd_one.1 this)
      have := Fact.mk hq
      have hlte := padicValNat.pow_sub_pow (x := c + 1) (y := 1) hqodd (by omega)
        (by simpa using hqc) hqx (n := d) (by omega)
      rw [one_pow, ← hgeom, show S * c + 1 - 1 = S * c by omega,
        padicValNat.mul hS0 (by omega)] at hlte
      simp only [Nat.add_sub_cancel] at hlte
      rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
      omega
    have hle : S ≤ d := Nat.le_of_dvd (by omega) hSd
    have := bernoulli_strict c d (by omega) (by omega)
    have : S * c ≤ d * c := Nat.mul_le_mul_right c hle
    omega

/-- Lemma M (replaces Zsigmondy). -/
theorem minus_lemma {c a b : ℕ} (hc : 2 ≤ c) (ha : 1 ≤ a) (hab : a < b)
    (h : ∀ q, q.Prime → q ∣ c ^ b - 1 → q ∣ c ^ a - 1) :
    a = 1 ∧ b = 2 ∧ ∃ m, c + 1 = 2 ^ m := by
  have hdiv : ∀ q, q.Prime → q ∣ c ^ b - 1 → q ∣ c ^ Nat.gcd a b - 1 := by
    intro q hq hqd
    have := Nat.dvd_gcd (h q hq hqd) hqd
    rwa [Nat.pow_sub_one_gcd_pow_sub_one] at this
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  have hga : Nat.gcd a b ≤ a := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  generalize Nat.gcd a b = g at hdiv hg0 hga hb'
  have hC : 2 ≤ c ^ g := (Nat.le_self_pow (by omega) c).trans' hc
  have hb'2 : 2 ≤ b' := by
    rcases Nat.lt_or_ge b' 2 with h' | h'
    · interval_cases b' <;> simp at hb' <;> omega
    · exact h'
  have hcore : ∀ q, q.Prime → q ∣ (c ^ g) ^ b' - 1 → q ∣ c ^ g - 1 := by
    intro q hq hqd
    rw [← pow_mul, ← hb'] at hqd
    exact hdiv q hq hqd
  obtain ⟨hb2, m, hm⟩ := minus_core hC hb'2 hcore
  have hg1 : g = 1 := pow_add_one_eq_two_pow hc (by omega) hm
  rw [hg1, pow_one] at hm
  refine ⟨?_, by rw [hb', hg1, hb2], m, hm⟩
  have : b = 2 := by rw [hb', hg1, hb2]
  omega

/-- Lemma P (replaces Zsigmondy). -/
theorem plus_lemma {c a b : ℕ} (hc : 2 ≤ c) (ha : 1 ≤ a) (hab : a < b)
    (h : ∀ q, q.Prime → q ∣ c ^ b + 1 → q ∣ c ^ a + 1) :
    c = 2 ∧ a = 1 ∧ b = 3 := by
  have hdiv : ∀ q, q.Prime → q ∣ c ^ b + 1 →
      q ∣ c ^ Nat.gcd a b - 1 ∨ q ∣ c ^ Nat.gcd a b + 1 :=
    fun q hq hqb => prime_dvd_gcd_pow hq (h q hq hqb) hqb
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  have hga : Nat.gcd a b ≤ a := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  generalize Nat.gcd a b = g at hdiv hg0 hga hb'
  have hC : 2 ≤ c ^ g := (Nat.le_self_pow (by omega) c).trans' hc
  have hb'1 : 1 ≤ b' := by
    rcases Nat.eq_zero_or_pos b' with h' | h'
    · rw [h'] at hb'; omega
    · exact h'
  have hsub : ((c ^ g) ^ b' + 1).primeFactors ⊆ (c ^ g + 1).primeFactors := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    refine Nat.mem_primeFactors.2 ⟨hqp, ?_, by omega⟩
    have hqb : q ∣ c ^ b + 1 := by rw [hb', pow_mul]; exact hqd
    rcases hdiv q hqp hqb with h1 | h1
    · have h2 := dvd_two_of_dvd_sub_one (by omega) h1 hqd
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2
      subst hq2
      omega
    · exact h1
  rcases bang (c ^ g) b' hC hb'1 hsub with h1 | ⟨hC2, hb3⟩
  · rw [h1, mul_one] at hb'; omega
  · have hg1 : g = 1 := by
      by_contra hne
      have : c ^ 2 ≤ c ^ g := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    rw [hg1, pow_one] at hC2
    subst hC2
    have hb : b = 3 := by rw [hb', hg1, hb3]
    subst hb
    refine ⟨rfl, ?_, rfl⟩
    have : a = 1 ∨ a = 2 := by omega
    rcases this with h' | rfl
    · exact h'
    · have := h 3 (by norm_num) (by norm_num)
      norm_num at this

/-- `x < y` is a Benelux pair: equal prime supports at offsets 0 and 1. -/
def IsBenelux (x y : ℕ) : Prop :=
  0 < x ∧ x < y ∧ x.primeFactors = y.primeFactors ∧ (x + 1).primeFactors = (y + 1).primeFactors

/-- Strong form of Theorem A for aligned powers. -/
theorem benelux_dependent' {x y c a b : ℕ} (h : IsBenelux x y) (hc : 2 ≤ c)
    (hpow : (x = c ^ a ∧ y = c ^ b) ∨ (x + 1 = c ^ a ∧ y + 1 = c ^ b)) :
    (x = 2 ∧ y = 8) ∨ (x + 1 = c ∧ (∃ m, c + 1 = 2 ^ m) ∧ y + 1 = c ^ 2) := by
  obtain ⟨hx0, hxy, h0, h1⟩ := h
  rcases hpow with ⟨rfl, rfl⟩ | ⟨hxa, hyb⟩
  · have hab : a < b := (Nat.pow_lt_pow_iff_right (by omega)).1 hxy
    have ha : 1 ≤ a := by
      by_contra ha0
      rw [show a = 0 by omega, pow_zero] at h0
      have := Nat.primeFactors_eq_empty.1 (by rw [← h0]; simp)
      have : 1 < c ^ b := Nat.one_lt_pow (by omega) (by omega)
      omega
    obtain ⟨rfl, rfl, rfl⟩ := plus_lemma hc ha hab (fun q hq hqd =>
      Nat.dvd_of_mem_primeFactors (h1 ▸ Nat.mem_primeFactors.2 ⟨hq, hqd, by positivity⟩))
    left; norm_num
  · have hab : a < b := (Nat.pow_lt_pow_iff_right (a := c) (n := a) (m := b) (by omega)).1
      (by rw [← hxa, ← hyb]; omega)
    have ha : 1 ≤ a := by
      by_contra ha0
      rw [show a = 0 by omega, pow_zero] at hxa
      omega
    obtain ⟨rfl, rfl, m, hm⟩ := minus_lemma hc ha hab (fun q hq hqd => by
      have hqy : q ∣ y := by rwa [show y = c ^ b - 1 by omega]
      have := Nat.dvd_of_mem_primeFactors (h0 ▸ Nat.mem_primeFactors.2 ⟨hq, hqy, by omega⟩)
      rwa [show x = c ^ a - 1 by omega] at this)
    right
    exact ⟨by simpa using hxa, ⟨m, hm⟩, hyb⟩

/-- The pairs from Theorem A satisfy `x + 2 = 2^m` and `y = x (x + 2)`. -/
theorem benelux_shape {x y c a b : ℕ} (h : IsBenelux x y) (hc : 2 ≤ c)
    (hpow : (x = c ^ a ∧ y = c ^ b) ∨ (x + 1 = c ^ a ∧ y + 1 = c ^ b)) :
    ∃ m, 2 ≤ m ∧ x + 2 = 2 ^ m ∧ y = x * (x + 2) := by
  rcases benelux_dependent' h hc hpow with ⟨rfl, rfl⟩ | ⟨hx, ⟨m, hm⟩, hy⟩
  · exact ⟨2, le_refl _, by norm_num, by norm_num⟩
  · refine ⟨m, ?_, by omega, ?_⟩
    · by_contra hm2
      have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · subst hx
      have : (x + 1) ^ 2 = x * (x + 2) + 1 := by ring
      omega

/-- Benelux pairs with an aligned pair of powers of a common base are exactly the
Erdős family `(2^m - 2, 2^m (2^m - 2))`. -/
theorem benelux_dependent {x y c a b : ℕ} (h : IsBenelux x y) (hc : 2 ≤ c)
    (hpow : (x = c ^ a ∧ y = c ^ b) ∨ (x + 1 = c ^ a ∧ y + 1 = c ^ b)) :
    ∃ m, 2 ≤ m ∧ x = 2 ^ m - 2 ∧ y = 2 ^ m * (2 ^ m - 2) := by
  obtain ⟨m, hm, hx, hy⟩ := benelux_shape h hc hpow
  refine ⟨m, hm, by omega, ?_⟩
  rw [hy, hx, show x = 2 ^ m - 2 by omega, mul_comm]

theorem pow_of_singleton {p m : ℕ} (hp : p.Prime) (h : m.primeFactors = {p}) :
    ∃ n, 1 ≤ n ∧ m = p ^ n :=
  pow_of_support p m hp (by rw [hp.primeFactors, h])

/-- Benelux pairs with a prime-power entry: `x + 1` is a Mersenne prime and `y = (x+1)^2 - 1`. -/
theorem benelux_primePow {x y : ℕ} (h : IsBenelux x y)
    (hpp : IsPrimePow x ∨ IsPrimePow (x + 1) ∨ IsPrimePow y ∨ IsPrimePow (y + 1)) :
    (x + 1).Prime ∧ (∃ m, x + 2 = 2 ^ m) ∧ y = x * (x + 2) := by
  obtain ⟨hx0, hxy, h0, h1⟩ := h
  have key : ∃ p, p.Prime ∧ ((∃ a b, x = p ^ a ∧ y = p ^ b) ∨
      (∃ a b, x + 1 = p ^ a ∧ y + 1 = p ^ b)) := by
    simp only [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk, hx⟩ | ⟨p, k, hp, hk, hx⟩ | ⟨p, k, hp, hk, hx⟩ |
        ⟨p, k, hp, hk, hx⟩
    · obtain ⟨j, -, hj⟩ := pow_of_singleton hp
        (by rw [← h0, ← hx, Nat.primeFactors_prime_pow hk.ne' hp])
      exact ⟨p, hp, Or.inl ⟨k, j, hx.symm, hj⟩⟩
    · obtain ⟨j, -, hj⟩ := pow_of_singleton hp
        (by rw [← h1, ← hx, Nat.primeFactors_prime_pow hk.ne' hp])
      exact ⟨p, hp, Or.inr ⟨k, j, hx.symm, hj⟩⟩
    · obtain ⟨j, -, hj⟩ := pow_of_singleton hp
        (by rw [h0, ← hx, Nat.primeFactors_prime_pow hk.ne' hp])
      exact ⟨p, hp, Or.inl ⟨j, k, hj, hx.symm⟩⟩
    · obtain ⟨j, -, hj⟩ := pow_of_singleton hp
        (by rw [h1, ← hx, Nat.primeFactors_prime_pow hk.ne' hp])
      exact ⟨p, hp, Or.inr ⟨j, k, hj, hx.symm⟩⟩
  obtain ⟨p, hp, hpow⟩ := key
  have hB : IsBenelux x y := ⟨hx0, hxy, h0, h1⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, (x = p ^ a ∧ y = p ^ b) ∨ (x + 1 = p ^ a ∧ y + 1 = p ^ b) := by
    rcases hpow with ⟨a, b, hab⟩ | ⟨a, b, hab⟩
    · exact ⟨a, b, Or.inl hab⟩
    · exact ⟨a, b, Or.inr hab⟩
  rcases benelux_dependent' hB hp.two_le hab with ⟨rfl, rfl⟩ | ⟨hx, ⟨m, hm⟩, hy⟩
  · exact ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · subst hx
    refine ⟨hp, ⟨m, by omega⟩, ?_⟩
    have : (x + 1) ^ 2 = x * (x + 2) + 1 := by ring
    omega

theorem two_le_of_pair {x y : ℕ} (hne : x ≠ y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors) : 2 ≤ x := by
  by_contra hlt
  interval_cases x
  · have hy : y.primeFactors = ∅ := by rw [← h0]; simp
    rw [Nat.primeFactors_eq_empty] at hy
    rcases hy with rfl | rfl
    · exact hne rfl
    · simp [Nat.prime_two.primeFactors] at h1
  · have hy : y.primeFactors = ∅ := by rw [← h0]; simp
    rw [Nat.primeFactors_eq_empty] at hy
    rcases hy with rfl | rfl
    · simp [Nat.prime_two.primeFactors] at h1
    · exact hne rfl

/-- Offset-0 case: the Theorem A pair fails at offset 2. -/
theorem offset_two_fails {x y m : ℕ} (hm : 2 ≤ m) (hx : x + 2 = 2 ^ m) (hy : y = x * (x + 2))
    (hxy : x < y) (h2 : (x + 2).primeFactors = (y + 2).primeFactors) : False := by
  obtain ⟨k, -, hk⟩ := pow_of_singleton Nat.prime_two
    (by rw [← h2, hx, Nat.primeFactors_prime_pow (by omega) Nat.prime_two])
  obtain ⟨t, ht⟩ : Even x := by
    have : Even (x + 2) := by rw [hx, Nat.even_pow]; exact ⟨even_two, by omega⟩
    exact (Nat.even_add.1 this).2 even_two
  have hy4 : y + 2 = 4 * (t * (t + 1)) + 2 := by rw [hy, ht]; ring
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k <;> omega
  · have : 2 ^ k = 4 * 2 ^ (k - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    omega

/-- Shifted case: `x + 3 = 2^m`, `y + 1 = (x + 1)(x + 3)` contradicts `rad x = rad y`. -/
theorem shifted_fails {x y m : ℕ} (hm : 2 ≤ m) (hx : x + 1 + 2 = 2 ^ m)
    (hy : y + 1 = (x + 1) * (x + 1 + 2)) (hx2 : 2 ≤ x)
    (h0 : x.primeFactors = y.primeFactors) : False := by
  have hxodd : ¬2 ∣ x := by
    intro h2
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega
  obtain ⟨q, hq, hqx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  have hqy : q ∣ y := Nat.dvd_of_mem_primeFactors
    (h0 ▸ Nat.mem_primeFactors.2 ⟨hq, hqx, by omega⟩)
  have hy' : y = x * (x + 4) + 2 := by
    have : (x + 1) * (x + 1 + 2) = x * (x + 4) + 2 + 1 := by ring
    omega
  rw [hy'] at hqy
  have := (Nat.dvd_add_right (hqx.mul_right _)).1 hqy
  have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this
  subst hq2
  exact hxodd hqx

theorem no_dependent_lt {x y c a b : ℕ} (hxy : x < y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) (hc : 2 ≤ c) :
    ∀ i ≤ 2, ¬ (x + i = c ^ a ∧ y + i = c ^ b) := by
  have hx2 := two_le_of_pair hxy.ne h0 h1
  intro i hi ⟨hxa, hyb⟩
  have hB : IsBenelux x y := ⟨by omega, hxy, h0, h1⟩
  have hB1 : IsBenelux (x + 1) (y + 1) := ⟨by omega, by omega, h1, h2⟩
  interval_cases i
  · obtain ⟨m, hm, hx, hy⟩ := benelux_shape hB hc (Or.inl ⟨hxa, hyb⟩)
    exact offset_two_fails hm hx hy hxy h2
  · obtain ⟨m, hm, hx, hy⟩ := benelux_shape hB1 hc (Or.inl ⟨hxa, hyb⟩)
    exact shifted_fails hm hx (by rw [← hy]) hx2 h0
  · obtain ⟨m, hm, hx, hy⟩ := benelux_shape hB1 hc (Or.inr ⟨hxa, hyb⟩)
    exact shifted_fails hm hx (by rw [← hy]) hx2 h0

/-- Erdős 850, partial: in a solution no aligned pair is a pair of powers of one base. -/
theorem erdos850_no_dependent {x y c a b : ℕ} (hxy : x ≠ y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) (hc : 2 ≤ c) :
    ∀ i ≤ 2, ¬ (x + i = c ^ a ∧ y + i = c ^ b) := by
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · exact no_dependent_lt hlt h0 h1 h2 hc
  · intro i hi ⟨hxa, hyb⟩
    exact no_dependent_lt hlt h0.symm h1.symm h2.symm hc i hi ⟨hyb, hxa⟩

theorem two_le_card {n : ℕ} (hn : 2 ≤ n) (h : n.primeFactors.card ≤ 1) :
    ∃ p, p.Prime ∧ n.primeFactors = {p} := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩
  exact ⟨p, hp, Finset.eq_singleton_iff_unique_mem.2
    ⟨hmem, fun q hq => Finset.card_le_one.1 h q hq p hmem⟩⟩

/-- Erdős 850, partial: no term of a solution is a prime power, so each has two prime factors. -/
theorem erdos850_two_primeFactors {x y : ℕ} (hxy : x ≠ y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) :
    ∀ i ≤ 2, 2 ≤ (x + i).primeFactors.card ∧ 2 ≤ (y + i).primeFactors.card := by
  have hx2 := two_le_of_pair hxy h0 h1
  have hy2 := two_le_of_pair hxy.symm h0.symm h1.symm
  intro i hi
  have hsame : (x + i).primeFactors = (y + i).primeFactors := by
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
  suffices hsx : 2 ≤ (x + i).primeFactors.card from ⟨hsx, hsame ▸ hsx⟩
  by_contra hlt
  obtain ⟨p, hp, hpx⟩ := two_le_card (n := x + i) (by omega) (by omega)
  obtain ⟨j, -, hj⟩ := pow_of_singleton hp hpx
  obtain ⟨k, -, hk⟩ := pow_of_singleton hp (hsame ▸ hpx)
  exact erdos850_no_dependent hxy h0 h1 h2 hp.two_le i hi ⟨hj, hk⟩


/-! ## New: halving an even solution with `y ≡ x (mod 4)` -/

/-- Halving: if `2m` and `2n` have the same prime support and `m, n` have the same parity,
then `m` and `n` have the same prime support. -/
theorem primeFactors_half {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : (2 * m).primeFactors = (2 * n).primeFactors) (hpar : 2 ∣ m ↔ 2 ∣ n) :
    m.primeFactors = n.primeFactors := by
  have key : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → (2 * a).primeFactors = (2 * b).primeFactors →
      (2 ∣ a ↔ 2 ∣ b) → ∀ q, q ∈ a.primeFactors → q ∈ b.primeFactors := by
    intro a b ha hb hab hp q hq
    obtain ⟨hqp, hqa, -⟩ := Nat.mem_primeFactors.1 hq
    refine Nat.mem_primeFactors.2 ⟨hqp, ?_, hb⟩
    by_cases hq2 : q = 2
    · subst hq2; exact hp.1 hqa
    · have : q ∈ (2 * b).primeFactors := hab ▸
        Nat.mem_primeFactors.2 ⟨hqp, Dvd.dvd.mul_left hqa 2, by omega⟩
      obtain ⟨-, hqb, -⟩ := Nat.mem_primeFactors.1 this
      rcases (Nat.Prime.dvd_mul hqp).1 hqb with h2 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2) hq2
      · exact h2
  ext q
  exact ⟨key hm hn h hpar q, key hn hm h.symm hpar.symm q⟩

/-- `(2M + 1)(2M + 3) = 2 (2 M (M + 2) + 1) + 1`, so `2M + 1` and `2 M (M + 2) + 1` are
coprime and cannot have the same prime support. -/
theorem erdos_middle_fails {M : ℕ} (hM : 1 ≤ M)
    (h : (2 * M + 1).primeFactors = (2 * (M * (M + 2)) + 1).primeFactors) : False := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show 2 * M + 1 ≠ 1 by omega)
  have hqy : q ∣ 2 * (M * (M + 2)) + 1 := Nat.dvd_of_mem_primeFactors
    (h ▸ Nat.mem_primeFactors.2 ⟨hq, hqd, by omega⟩)
  have hid : (2 * M + 1) * (2 * M + 3) = 2 * (2 * (M * (M + 2)) + 1) + 1 := by ring
  have h1 : q ∣ 2 * (2 * (M * (M + 2)) + 1) + 1 := hid ▸ hqd.mul_right _
  have := (Nat.dvd_add_right (hqy.mul_left 2)).1 h1
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)

/-- Halving lemma (saajidchowdhury/erdos-850, Lemma 1 of the 2026-08-26 note): a solution with
`x` even and `4 ∣ y - x` halves to the Benelux pair `(x/2, y/2)`. -/
theorem halved_benelux {x y : ℕ} (hxy : x < y)
    (h0 : x.primeFactors = y.primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors)
    (hx : 2 ∣ x) (hx0 : 0 < x) (h4 : 4 ∣ y - x) :
    IsBenelux (x / 2) (y / 2) := by
  obtain ⟨M, rfl⟩ := hx
  have hy : 2 ∣ y := Nat.dvd_of_mem_primeFactors
    (h0 ▸ Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_mul_right 2 M, by omega⟩)
  obtain ⟨N, rfl⟩ := hy
  simp only [Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)]
  have hpar : 2 ∣ M ↔ 2 ∣ N := by omega
  refine ⟨by omega, by omega, primeFactors_half (by omega) (by omega) h0 hpar, ?_⟩
  exact primeFactors_half (by omega) (by omega)
    (by rw [show 2 * (M + 1) = 2 * M + 2 by ring, show 2 * (N + 1) = 2 * N + 2 by ring]; exact h2)
    (by omega)

/-- **Theorem H.** In an Erdős 850 solution with `x` even and `y ≡ x (mod 4)`, none of
`x/2, x/2 + 1, y/2, y/2 + 1` is a prime power. -/
theorem halved_not_primePow {x y : ℕ} (hxy : x < y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors)
    (hx : 2 ∣ x) (h4 : 4 ∣ y - x) :
    ¬ (IsPrimePow (x / 2) ∨ IsPrimePow (x / 2 + 1) ∨ IsPrimePow (y / 2) ∨
      IsPrimePow (y / 2 + 1)) := by
  intro hpp
  have hx2 := two_le_of_pair hxy.ne h0 h1
  obtain ⟨-, -, hN⟩ := benelux_primePow (halved_benelux hxy h0 h2 hx (by omega) h4) hpp
  obtain ⟨M, rfl⟩ := hx
  have hy : 2 ∣ y := Nat.dvd_of_mem_primeFactors
    (h0 ▸ Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_mul_right 2 M, by omega⟩)
  obtain ⟨N, rfl⟩ := hy
  simp only [Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)] at hN
  subst hN
  exact erdos_middle_fails (M := M) (by omega) h1

/-- Same as `halved_not_primePow`, for aligned powers of a common base. -/
theorem halved_not_common_base {x y c a b : ℕ} (hxy : x < y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors)
    (hx : 2 ∣ x) (h4 : 4 ∣ y - x) (hc : 2 ≤ c) :
    ¬ ((x / 2 = c ^ a ∧ y / 2 = c ^ b) ∨ (x / 2 + 1 = c ^ a ∧ y / 2 + 1 = c ^ b)) := by
  intro hpow
  have hx2 := two_le_of_pair hxy.ne h0 h1
  obtain ⟨m, -, -, hN⟩ := benelux_shape (halved_benelux hxy h0 h2 hx (by omega) h4) hc hpow
  obtain ⟨M, rfl⟩ := hx
  have hy : 2 ∣ y := Nat.dvd_of_mem_primeFactors
    (h0 ▸ Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_mul_right 2 M, by omega⟩)
  obtain ⟨N, rfl⟩ := hy
  simp only [Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)] at hN
  subst hN
  exact erdos_middle_fails (M := M) (by omega) h1

/-- A number `n ≥ 2` that is not a prime power has at least two prime factors. -/
theorem two_le_card_of_not_primePow {n : ℕ} (hn : 2 ≤ n) (h : ¬ IsPrimePow n) :
    2 ≤ n.primeFactors.card := by
  by_contra hlt
  obtain ⟨p, hp, hpn⟩ := two_le_card (n := n) hn (by omega)
  obtain ⟨j, hj, rfl⟩ := pow_of_singleton hp hpn
  exact h ((isPrimePow_nat_iff _).2 ⟨p, j, hp, hj, rfl⟩)

/-- Card of the prime support of `2 * M` for odd `M`. -/
theorem card_two_mul_odd {M : ℕ} (hM : M ≠ 0) (hodd : ¬ 2 ∣ M) :
    (2 * M).primeFactors.card = M.primeFactors.card + 1 := by
  rw [Nat.primeFactors_mul (by norm_num) hM, Nat.prime_two.primeFactors,
    Finset.singleton_union, Finset.card_insert_of_notMem]
  intro h2
  exact hodd (Nat.dvd_of_mem_primeFactors h2)

/-- **Corollary H1.** In an Erdős 850 solution with `x` even and `y ≡ x (mod 4)`, the terms
`x + i` and `y + i` that are `2 (mod 4)` have at least three distinct prime factors. -/
theorem three_le_card_two_mod_four {x y : ℕ} (hxy : x < y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors)
    (hx : 2 ∣ x) (h4 : 4 ∣ y - x) :
    ∀ i ≤ 2, (x + i) % 4 = 2 →
      3 ≤ (x + i).primeFactors.card ∧ 3 ≤ (y + i).primeFactors.card := by
  intro i hi hmod
  have hB := erdos850_two_primeFactors hxy.ne h0 h1 h2 i hi
  have hnpp := halved_not_primePow hxy h0 h1 h2 hx h4
  have hx2 := two_le_of_pair hxy.ne h0 h1
  have hi02 : i = 0 ∨ i = 2 := by omega
  -- the halves that sit at offset `i`
  have hxh : x + i = 2 * ((x + i) / 2) := by omega
  have hyh : y + i = 2 * ((y + i) / 2) := by omega
  have hxnp : ¬ IsPrimePow ((x + i) / 2) := by
    rcases hi02 with rfl | rfl
    · exact fun h => hnpp (Or.inl h)
    · rw [show (x + 2) / 2 = x / 2 + 1 by omega]; exact fun h => hnpp (Or.inr (Or.inl h))
  have hynp : ¬ IsPrimePow ((y + i) / 2) := by
    rcases hi02 with rfl | rfl
    · exact fun h => hnpp (Or.inr (Or.inr (Or.inl h)))
    · rw [show (y + 2) / 2 = y / 2 + 1 by omega]; exact fun h => hnpp (Or.inr (Or.inr (Or.inr h)))
  -- the halves are at least 2, since `x + i` and `y + i` are not `2`
  have hxi2 : x + i ≠ 2 := by
    intro h; have := hB.1; rw [h, Nat.prime_two.primeFactors] at this; simp at this
  have hyi2 : y + i ≠ 2 := by omega
  constructor
  · rw [hxh, card_two_mul_odd (by omega) (by omega)]
    have := two_le_card_of_not_primePow (n := (x + i) / 2) (by omega) hxnp
    omega
  · rw [hyh, card_two_mul_odd (by omega) (by omega)]
    have := two_le_card_of_not_primePow (n := (y + i) / 2) (by omega) hynp
    omega

/-- **Corollary H2.** If some even term `x + i` or `y + i` of an Erdős 850 solution
(with `i = 0` or `i = 2`) is twice a power of an odd prime, then `y ≡ x + 2 (mod 4)`. -/
theorem twice_odd_primePow_forces {x y : ℕ} (hxy : x < y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors)
    {i p a : ℕ} (hi : i = 0 ∨ i = 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hT : x + i = 2 * p ^ a ∨ y + i = 2 * p ^ a) :
    (y - x) % 4 = 2 := by
  have hx2 := two_le_of_pair hxy.ne h0 h1
  have hpodd : ¬ 2 ∣ p ^ a := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h)).symm
  have hpa0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcard : (2 * p ^ a).primeFactors.card ≤ 2 := by
    rw [card_two_mul_odd hpa0 hpodd]
    have : (p ^ a).primeFactors.card ≤ 1 := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rw [Nat.primeFactors_prime_pow ha.ne' hp]; simp
    omega
  have hle : i ≤ 2 := by omega
  -- `x + i` and `y + i` are even, so `x` and `y` are even
  have hev : 2 ∣ x + i ∧ 2 ∣ y + i := by
    have hsame : (x + i).primeFactors = (y + i).primeFactors := by
      rcases hi with rfl | rfl
      · exact h0
      · exact h2
    rcases hT with hT | hT
    · refine ⟨⟨_, hT⟩, Nat.dvd_of_mem_primeFactors (hsame ▸ Nat.mem_primeFactors.2
        ⟨Nat.prime_two, ⟨_, hT⟩, by omega⟩)⟩
    · refine ⟨Nat.dvd_of_mem_primeFactors (hsame.symm ▸ Nat.mem_primeFactors.2
        ⟨Nat.prime_two, ⟨_, hT⟩, by omega⟩), ⟨_, hT⟩⟩
  have hx : 2 ∣ x := by omega
  by_contra hne
  have h4 : 4 ∣ y - x := by omega
  have hmod : (x + i) % 4 = 2 := by
    rcases hT with hT | hT
    · rw [hT]; omega
    · have : (y + i) % 4 = 2 := by rw [hT]; omega
      omega
  have := three_le_card_two_mod_four hxy h0 h1 h2 hx h4 i hle hmod
  rcases hT with hT | hT
  · rw [hT] at this; omega
  · rw [hT] at this; omega

theorem proof :
    ∀ x y : ℕ, x < y →
      x.primeFactors = y.primeFactors →
      (x + 1).primeFactors = (y + 1).primeFactors →
      (x + 2).primeFactors = (y + 2).primeFactors →
      2 ∣ x → 4 ∣ y - x →
      ¬ (IsPrimePow (x / 2) ∨ IsPrimePow (x / 2 + 1) ∨ IsPrimePow (y / 2) ∨
        IsPrimePow (y / 2 + 1)) :=
  fun _ _ hxy h0 h1 h2 hx h4 => halved_not_primePow hxy h0 h1 h2 hx h4

end Submissions.Erdos850HalvedPair.Main
