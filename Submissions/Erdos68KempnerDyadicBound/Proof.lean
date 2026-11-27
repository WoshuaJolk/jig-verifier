import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace Submissions.Erdos68KempnerDyadicBound.Proof

open Finset

/-- The weighted prime product over primes in `(a, b]`, each prime `p` raised to
`m / (p - 1)`, which bounds its exponent in `m!` by Legendre's formula. -/
private def Q (m a b : ℕ) : ℕ :=
  ∏ p ∈ (Ioc a b).filter Nat.Prime, p ^ (m / (p - 1))

/-- One dyadic block: `Q m a (2a) ≤ 16^m`, by Chebyshev's `n# ≤ 4^n`. -/
private lemma block (m a : ℕ) (ha : 1 ≤ a) : Q m a (2 * a) ≤ 16 ^ m := by
  unfold Q
  have h1 : ∏ p ∈ (Ioc a (2 * a)).filter Nat.Prime, p ^ (m / (p - 1)) ≤
      ∏ p ∈ (Ioc a (2 * a)).filter Nat.Prime, p ^ (m / a) := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    rw [mem_filter, mem_Ioc] at hp
    apply Nat.pow_le_pow_right hp.2.pos
    exact Nat.div_le_div_left (by omega) ha
  have h2 : ∏ p ∈ (Ioc a (2 * a)).filter Nat.Prime, p ≤ primorial (2 * a) := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      rw [mem_filter, mem_Ioc] at hp
      rw [mem_filter, mem_range]
      exact ⟨by omega, hp.2⟩
    · intro p hp _
      rw [mem_filter] at hp
      exact hp.2.one_lt.le
  rw [Finset.prod_pow] at h1
  calc _ ≤ (∏ p ∈ (Ioc a (2 * a)).filter Nat.Prime, p) ^ (m / a) := h1
    _ ≤ (4 ^ (2 * a)) ^ (m / a) :=
        Nat.pow_le_pow_left (h2.trans (primorial_le_four_pow _)) _
    _ = 4 ^ (2 * (a * (m / a))) := by rw [← pow_mul]; ring_nf
    _ ≤ 4 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.mul_div_le m a; omega)
    _ = 16 ^ m := by rw [pow_mul]; norm_num

/-- `J` dyadic blocks: `Q m a (a * 2^J) ≤ 16^(m*J)`. -/
private lemma blocks (m : ℕ) : ∀ J a : ℕ, 1 ≤ a → Q m a (a * 2 ^ J) ≤ 16 ^ (m * J)
  | 0, a, _ => by simp [Q]
  | J + 1, a, ha => by
    have ih := blocks m J (2 * a) (by omega)
    have hsplit : Ioc a (a * 2 ^ (J + 1)) = Ioc a (2 * a) ∪ Ioc (2 * a) (2 * a * 2 ^ J) := by
      rw [Finset.Ioc_union_Ioc_eq_Ioc (by omega)]
      · congr 1; ring
      · have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; nlinarith
    have hdisj : Disjoint ((Ioc a (2 * a)).filter Nat.Prime)
        ((Ioc (2 * a) (2 * a * 2 ^ J)).filter Nat.Prime) := by
      apply Finset.disjoint_filter_filter
      rw [Finset.disjoint_left]
      intro x hx hy
      rw [mem_Ioc] at hx hy
      omega
    have : Q m a (a * 2 ^ (J + 1)) = Q m a (2 * a) * Q m (2 * a) (2 * a * 2 ^ J) := by
      unfold Q
      rw [hsplit, Finset.filter_union, Finset.prod_union hdisj]
    rw [this, show m * (J + 1) = m + m * J by ring, pow_add]
    exact Nat.mul_le_mul (block m a ha) ih

/-- Legendre: the exponent of `p` in `m!` is at most `m / (p - 1)`. -/
private lemma val_fact_le (p m : ℕ) (hp : p.Prime) :
    padicValNat p m.factorial ≤ m / (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_factorial (p := p) m
  rw [Nat.le_div_iff_mul_le (by have := hp.two_le; omega), mul_comm]
  omega

private lemma general (d n m J : ℕ) (hn : 1 ≤ n) (hd : d ∣ m.factorial)
    (hp : ∀ p : ℕ, p.Prime → p ∣ d → n < p) (hm : m ≤ n * 2 ^ J) :
    d ≤ 16 ^ (m * J) := by
  have hd0 : d ≠ 0 := by
    rintro rfl; exact Nat.factorial_ne_zero m (Nat.eq_zero_of_zero_dvd hd)
  have hm0 : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  -- write d as a product of prime powers
  have hprod := Nat.prod_pow_prime_padicValNat d hd0 (d + 1) (by omega)
  set A := (range (d + 1)).filter Nat.Prime
  set C := (Ioc n (n * 2 ^ J)).filter Nat.Prime
  have hAC : ∏ p ∈ A, p ^ padicValNat p d ≤ ∏ p ∈ A ∩ C, p ^ (m / (p - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun p => p ∈ C)]
    have hrest : ∏ p ∈ A.filter (fun p => p ∉ C), p ^ padicValNat p d = 1 := by
      apply Finset.prod_eq_one
      intro p hpA
      rw [mem_filter] at hpA
      have hpr : p.Prime := (mem_filter.mp hpA.1).2
      suffices padicValNat p d = 0 by rw [this, pow_zero]
      by_contra hne
      have hpd : p ∣ d := by
        have : Fact p.Prime := ⟨hpr⟩
        exact dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr hne)
      have hnp := hp p hpr hpd
      have hpm : p ≤ m := by
        by_contra hlt
        have := (Nat.Prime.dvd_factorial hpr).mp (hpd.trans hd)
        omega
      exact hpA.2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnp, by omega⟩, hpr⟩)
    rw [hrest, mul_one, Finset.filter_mem_eq_inter]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hpAC
    have hpr : p.Prime := (mem_filter.mp (mem_inter.mp hpAC).1).2
    apply Nat.pow_le_pow_right hpr.pos
    have : Fact p.Prime := ⟨hpr⟩
    exact ((padicValNat_dvd_iff_le hm0).mp
      ((pow_padicValNat_dvd (n := d)).trans hd)).trans (val_fact_le p m hpr)
  have hCsub : ∏ p ∈ A ∩ C, p ^ (m / (p - 1)) ≤ ∏ p ∈ C, p ^ (m / (p - 1)) := by
    apply Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
    intro p hp _
    exact Nat.one_le_pow _ _ (mem_filter.mp hp).2.pos
  calc d = ∏ p ∈ A, p ^ padicValNat p d := hprod.symm
    _ ≤ ∏ p ∈ C, p ^ (m / (p - 1)) := hAC.trans hCsub
    _ = Q m n (n * 2 ^ J) := rfl
    _ ≤ 16 ^ (m * J) := blocks m J n hn

theorem proof :
    (∀ d n m J : ℕ, 1 ≤ n → d ∣ m.factorial →
      (∀ p : ℕ, p.Prime → p ∣ d → n < p) →
      m ≤ n * 2 ^ J → d ≤ 16 ^ (m * J)) ∧
    ∀ n m J : ℕ, n.factorial - 1 ∣ m.factorial →
      m ≤ n * 2 ^ J → n.factorial - 1 ≤ 16 ^ (m * J) := by
  refine ⟨general, ?_⟩
  intro n m J hd hm
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exfalso
    have h0 : n.factorial - 1 = 0 := by
      interval_cases n <;> simp
    rw [h0] at hd
    exact Nat.factorial_ne_zero m (Nat.eq_zero_of_zero_dvd hd)
  · apply general _ n m J (by omega) hd _ hm
    intro p hpr hpd
    by_contra hle
    have hpf : p ∣ n.factorial := Nat.dvd_factorial hpr.pos (by omega)
    have h1 : p ∣ n.factorial - (n.factorial - 1) := Nat.dvd_sub hpf hpd
    have : n.factorial - (n.factorial - 1) = 1 := by
      have := Nat.factorial_pos n; omega
    rw [this] at h1
    exact hpr.one_lt.ne' (Nat.dvd_one.mp h1)

end Submissions.Erdos68KempnerDyadicBound.Proof
