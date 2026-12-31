import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.IsPrimePow
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

namespace Submissions.Erdos850TwiceOddBase.Main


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


/-! ### Twice a power of an odd base (the ω = 5 cases A and B)

If `x(x+1)(x+2)` has at most five distinct prime factors in an Erdős 850 triple, then
`x = 2^a p^b` and `x + 2 = 2^c q^e`.  When `x/2` and `y/2` are both odd (case A) or
`(x+2)/2` and `(y+2)/2` are both odd (case B), they are powers of one odd prime, which the
two theorems below rule out for any odd base. -/

theorem primeFactors_two_mul_of_even {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (2 * n).primeFactors = n.primeFactors := by
  rw [Nat.primeFactors_mul (by norm_num) hn, Nat.Prime.primeFactors Nat.prime_two]
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, even_iff_two_dvd.1 he, hn⟩
  exact Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 h2)

/-- Case A, two-term form: `2c^a + 2` and `2c^b + 2` never have the same prime factors
when `c` is odd and `1 ≤ a < b`. -/
theorem twice_odd_pow_add_two {c a b : ℕ} (hc : 2 ≤ c) (hodd : Odd c) (ha : 1 ≤ a)
    (hab : a < b) (h : (2 * c ^ a + 2).primeFactors = (2 * c ^ b + 2).primeFactors) :
    False := by
  have e : ∀ k, 2 * c ^ k + 2 = 2 * (c ^ k + 1) := fun k => by ring
  have hev : ∀ k, Even (c ^ k + 1) := fun k => (hodd.pow).add_one
  rw [e, e, primeFactors_two_mul_of_even (by omega) (hev a),
    primeFactors_two_mul_of_even (by omega) (hev b)] at h
  obtain ⟨rfl, -, -⟩ := plus_lemma hc ha hab (fun q hq hd => by
    have hm : q ∈ (c ^ b + 1).primeFactors := Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩
    rw [← h] at hm
    exact (Nat.mem_primeFactors.1 hm).2.1)
  exact (Nat.not_odd_iff_even.2 even_two) hodd

/-- Case A: no Erdős 850 triple has `x = 2c^a`, `y = 2c^b` with `c` odd and `a, b ≥ 1`.
Only the offset-2 condition is used. -/
theorem erdos850_no_twice_odd_pow_zero {x y c a b : ℕ} (hxy : x ≠ y)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors)
    (hc : 2 ≤ c) (hodd : Odd c) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : x = 2 * c ^ a) (hy : y = 2 * c ^ b) : False := by
  subst hx hy
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact twice_odd_pow_add_two hc hodd ha hab h2
  · exact hxy rfl
  · exact twice_odd_pow_add_two hc hodd hb hab h2.symm

/-- Case B, ordered form. -/
theorem twice_odd_pow_sub_two {x y c a b : ℕ}
    (h0 : x.primeFactors = y.primeFactors) (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (hc : 2 ≤ c) (hodd : Odd c) (ha : 1 ≤ a) (hab : a < b)
    (hx : x + 2 = 2 * c ^ a) (hy : y + 2 = 2 * c ^ b) : False := by
  have hc3 : 3 ≤ c := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hca : c ≤ c ^ a := Nat.le_self_pow (by omega) c
  have hcb : c ≤ c ^ b := Nat.le_self_pow (by omega) c
  have hev : ∀ k, 1 ≤ k → Even (c ^ k - 1) := fun k _ => Nat.Odd.sub_odd hodd.pow odd_one
  have hxe : x = 2 * (c ^ a - 1) := by omega
  have hye : y = 2 * (c ^ b - 1) := by omega
  have h0' : (c ^ a - 1).primeFactors = (c ^ b - 1).primeFactors := by
    rw [hxe, hye, primeFactors_two_mul_of_even (by omega) (hev a ha),
      primeFactors_two_mul_of_even (by omega) (hev b (by omega))] at h0
    exact h0
  obtain ⟨rfl, rfl, -⟩ := minus_lemma hc ha hab (fun q hq hd => by
    have hm : q ∈ (c ^ b - 1).primeFactors := Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩
    rw [← h0'] at hm
    exact (Nat.mem_primeFactors.1 hm).2.1)
  -- now x + 1 = 2c - 1 and y + 1 = 2c² - 1 are coprime and larger than 1
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have hx1 : x + 1 = 2 * d + 1 := by simp at hx; omega
  have hy1 : y + 1 = (d + 1) * (2 * d + 1) + d := by
    have : y + 2 = 2 * (d + 1) ^ 2 := hy
    nlinarith
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show 2 * d + 1 ≠ 1 by omega)
  have hmem : q ∈ (x + 1).primeFactors := by
    rw [hx1]; exact Nat.mem_primeFactors.2 ⟨hq, hqd, by omega⟩
  rw [h1, hy1] at hmem
  have hq1 : q ∣ d := (Nat.dvd_add_right (Dvd.dvd.mul_left hqd _)).1
    (Nat.mem_primeFactors.1 hmem).2.1
  have : q ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left hq1 2)).1 hqd
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)

/-- Case B: no Erdős 850 triple has `x + 2 = 2c^a`, `y + 2 = 2c^b` with `c` odd and
`a, b ≥ 1`. -/
theorem erdos850_no_twice_odd_pow_two {x y c a b : ℕ} (hxy : x ≠ y)
    (h0 : x.primeFactors = y.primeFactors) (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (hc : 2 ≤ c) (hodd : Odd c) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : x + 2 = 2 * c ^ a) (hy : y + 2 = 2 * c ^ b) : False := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact twice_odd_pow_sub_two h0 h1 hc hodd ha hab hx hy
  · exact hxy (by omega)
  · exact twice_odd_pow_sub_two h0.symm h1.symm hc hodd hb hab hy hx

theorem proof :
  ∀ x y c a b : ℕ, x ≠ y → 2 ≤ c → Odd c → 1 ≤ a → 1 ≤ b →
    ((x + 2).primeFactors = (y + 2).primeFactors → ¬ (x = 2 * c ^ a ∧ y = 2 * c ^ b)) ∧
    (x.primeFactors = y.primeFactors → (x + 1).primeFactors = (y + 1).primeFactors →
      ¬ (x + 2 = 2 * c ^ a ∧ y + 2 = 2 * c ^ b))
    := by
  intro x y c a b hxy hc ho ha hb
  constructor
  · rintro h2 ⟨hx, hy⟩
    exact erdos850_no_twice_odd_pow_zero hxy h2 hc ho ha hb hx hy
  · rintro h0 h1 ⟨hx, hy⟩
    exact erdos850_no_twice_odd_pow_two hxy h0 h1 hc ho ha hb hx hy

end Submissions.Erdos850TwiceOddBase.Main
