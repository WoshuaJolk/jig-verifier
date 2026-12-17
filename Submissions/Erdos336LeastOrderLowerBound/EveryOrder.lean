/-! Ported from that1nerdy/erdos aa72084 (Erdos336.lean Erdos336/LeastOrder.lean Erdos336/TwoResidue.lean Erdos336/OneThird.lean Erdos336/SmallCases.lean Erdos336/EveryOrder.lean), unchanged except namespaces. -/

/-! Asymptotic additive bases for https://www.erdosproblems.com/336. -/

namespace Submissions.Erdos336LeastOrderLowerBound.EveryOrder

abbrev BasisSet := Nat → Prop

/-- Lists allow repeated summands. Zero is usable only if it belongs to `A`. -/
def Represents (A : BasisSet) (k n : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

/-- The length may depend on `n`; `r` need not be minimal. -/
def OrderAtMost (A : BasisSet) (r : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ k ≤ r, Represents A k n

/-- One length works uniformly beyond a threshold. -/
def CoversExactly (A : BasisSet) (k : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, Represents A k n

/-- The least uniform length, not just any length that works. -/
def ExactOrder (A : BasisSet) (k : Nat) : Prop :=
  CoversExactly A k ∧ ∀ j < k, ¬ CoversExactly A j

def Attainable (r k : Nat) : Prop :=
  ∃ A, OrderAtMost A r ∧ ExactOrder A k

/-- Require an attained maximum. No value is prescribed at 0 or 1. -/
def Extremal (h : Nat → Nat) : Prop :=
  ∀ r ≥ 2, Attainable r (h r) ∧ ∀ k, Attainable r k → k ≤ h r

/-- For each positive `d`, eventually |h(r)/r² − 1/3| < 1/d.
Clear denominators on both sides to avoid division and truncated subtraction. -/
def TendsToOneThird (h : Nat → Nat) : Prop :=
  ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
    d * (3 * h r) < d * r^2 + 3 * r^2 ∧
    d * r^2 < d * (3 * h r) + 3 * r^2

/-- Candidate answer to #336. The existence clause prevents vacuous convergence. -/
def Problem336 : Prop :=
  (∃ h, Extremal h) ∧ ∀ h, Extremal h → TendsToOneThird h

variable {A : BasisSet} {k n r : Nat}

/-- Padding increases length while preserving both the sum and membership. -/
theorem Represents.pad (rep : Represents A k n) (zero : A 0) (bound : k ≤ r) :
    Represents A r n := by
  induction bound with
  | refl => exact rep
  | step _ ih =>
    obtain ⟨xs, length, sum, members⟩ := ih
    refine ⟨0 :: xs, by simp [length], by simp [sum], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact zero
    · exact members x h

theorem OrderAtMost.pad (order : OrderAtMost A r) (zero : A 0) :
    CoversExactly A r := by
  obtain ⟨N, cover⟩ := order
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, bound, rep⟩ := cover n hn
  exact rep.pad zero bound

/-- A basis with exact order above its variable bound must omit zero. -/
theorem ExactOrder.omits_zero (exactOrder : ExactOrder A k) (order : OrderAtMost A r)
    (gap : r < k) : ¬ A 0 := by
  intro zero
  exact exactOrder.2 r gap (order.pad zero)

end Submissions.Erdos336LeastOrderLowerBound.EveryOrder


/-! Erdős and Graham's original formulation (Acta Arith. 37 (1980), 201–207):
`ord(A)` is the **least** `r` such that every sufficiently large integer is a
sum of at most `r` elements of `A`, and `g(r)` maximizes `ord*(A)` over bases
with `ord(A) = r`. Bloom's #336 only bounds the variable order from above;
here the at-most version is the running maximum of the least version. -/

namespace Submissions.Erdos336LeastOrderLowerBound.EveryOrder

/-- The paper's `ord(A)`: the least variable length bound that works. -/
def VariableOrder (A : BasisSet) (r : Nat) : Prop :=
  OrderAtMost A r ∧ ∀ j < r, ¬ OrderAtMost A j

/-- The paper's pairs `(ord(A), ord*(A))`, which `g` maximizes. -/
def AttainableLeast (r k : Nat) : Prop :=
  ∃ A, VariableOrder A r ∧ ExactOrder A k

variable {A : BasisSet} {r s : Nat}

/-- A looser length bound still works. -/
theorem OrderAtMost.mono (order : OrderAtMost A s) (bound : s ≤ r) :
    OrderAtMost A r := by
  obtain ⟨N, cover⟩ := order
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, length, rep⟩ := cover n hn
  exact ⟨k, Nat.le_trans length bound, rep⟩

/-- Every working bound sits above a least one. Minimizing an undecidable
predicate uses excluded middle. -/
theorem OrderAtMost.least (order : OrderAtMost A r) :
    ∃ s ≤ r, VariableOrder A s := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases smaller : ∃ j < r, OrderAtMost A j
    · obtain ⟨j, below, orderJ⟩ := smaller
      obtain ⟨s, bound, least⟩ := ih j below orderJ
      exact ⟨s, Nat.le_trans bound (Nat.le_of_lt below), least⟩
    · exact ⟨r, Nat.le_refl r, order, fun j below orderJ => smaller ⟨j, below, orderJ⟩⟩

/-- Exact order `k` is attainable with variable order at most `r` exactly when
it is attainable with least variable order some `s ≤ r`. So the at-most
maximum at `r` is the running maximum of the paper's `g` over `s ≤ r`. -/
theorem attainable_iff_least {k : Nat} :
    Attainable r k ↔ ∃ s ≤ r, AttainableLeast s k := by
  constructor
  · intro ⟨A, order, exact⟩
    obtain ⟨s, bound, least⟩ := order.least
    exact ⟨s, bound, A, least, exact⟩
  · intro ⟨s, bound, A, least, exact⟩
    exact ⟨A, least.1.mono bound, exact⟩

end Submissions.Erdos336LeastOrderLowerBound.EveryOrder


/-! Periodic bases with two residue classes.

`twoResidue m d` holds the positive integers congruent to `1` or `1 + d`
modulo `m`. A sum of `t` of them with `y` from the second class is congruent
to `t + y * d`, and every large integer in such a class is reachable. So both
orders reduce to arithmetic in `ℤ/m`:

* variable order: every residue is `t + y * d` with `y ≤ t ≤ r`, `0 < t`;
* exact order: if `d` is invertible modulo `m`, it is exactly `m - 1`.

This reduction appears in Erdős and Graham's analysis of bases with an exact
order (Acta Arith. 37 (1980), 201–207). -/

namespace Submissions.Erdos336LeastOrderLowerBound.EveryOrder

/-- Positive integers congruent to `1` or `1 + d` modulo `m`. -/
def twoResidue (m d : Nat) : BasisSet :=
  fun n => 0 < n ∧ (n % m = 1 % m ∨ n % m = (1 + d) % m)

/-- `t` summands, `y ≤ t` of them from the second class, reach residue `c`. -/
def Reaches (m d t c : Nat) : Prop :=
  ∃ y ≤ t, (t + y * d) % m = c

/-- Between one and `r` summands reach every residue. -/
def CoversResidues (m d r : Nat) : Prop :=
  ∀ c < m, ∃ t ≤ r, 0 < t ∧ Reaches m d t c

variable {A : BasisSet} {m d e k n r t y : Nat}

theorem add_mod_congr {a b a' b' : Nat} (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

/-! ## Representations and residues -/

theorem Represents.cons {x : Nat} (member : A x) (rep : Represents A k n) :
    Represents A (k + 1) (x + n) := by
  obtain ⟨xs, length, sum, members⟩ := rep
  refine ⟨x :: xs, by simp [length], by simp [sum], ?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact member
  · exact members z h

/-- Invariant: a list of members has `y ≤ length` second-class entries. -/
theorem twoResidue_sum :
    ∀ xs : List Nat, (∀ x ∈ xs, twoResidue m d x) →
      ∃ y ≤ xs.length, (xs.length + y * d) % m = xs.sum % m
  | [], _ => ⟨0, Nat.le_refl 0, by simp⟩
  | x :: xs, members => by
    have tail : ∀ z ∈ xs, twoResidue m d z :=
      fun z hz => members z (List.mem_cons_of_mem x hz)
    obtain ⟨y, bound, sum⟩ := twoResidue_sum xs tail
    simp only [List.length_cons, List.sum_cons]
    rcases (members x List.mem_cons_self).2 with first | second
    · refine ⟨y, by omega, ?_⟩
      have shape : xs.length + 1 + y * d = 1 + (xs.length + y * d) := by omega
      rw [shape]
      exact add_mod_congr first.symm sum
    · refine ⟨y + 1, by omega, ?_⟩
      have shape : xs.length + 1 + (y + 1) * d = (1 + d) + (xs.length + y * d) := by
        rw [Nat.add_mul]; omega
      rw [shape]
      exact add_mod_congr second.symm sum

/-- The smallest sum: `y` copies of `1 + d` and `t - y` ones. -/
theorem twoResidue_base : ∀ t y, y ≤ t → Represents (twoResidue m d) t (t + y * d)
  | 0, 0, _ => ⟨[], rfl, by simp, by simp⟩
  | 0, _ + 1, bound => absurd bound (by omega)
  | t + 1, 0, _ => by
    have rep := (twoResidue_base t 0 (Nat.zero_le t)).cons (x := 1)
      (A := twoResidue m d) ⟨Nat.one_pos, Or.inl rfl⟩
    simpa [Nat.add_comm] using rep
  | t + 1, y + 1, bound => by
    have rep := (twoResidue_base t y (by omega)).cons (x := 1 + d)
      (A := twoResidue m d) ⟨by omega, Or.inr rfl⟩
    have shape : 1 + d + (t + y * d) = t + 1 + (y + 1) * d := by
      rw [Nat.add_mul]; omega
    rwa [shape] at rep

/-- Periodicity: adding `m` to the head summand keeps every invariant. -/
theorem twoResidue_shift (rep : Represents (twoResidue m d) k n) (pos : 0 < k) :
    ∀ w, Represents (twoResidue m d) k (n + m * w)
  | 0 => by simpa using rep
  | w + 1 => by
    obtain ⟨xs, length, sum, members⟩ := twoResidue_shift rep pos w
    match xs, members with
    | [], _ => simp at length; omega
    | x :: rest, members =>
      have head := members x List.mem_cons_self
      refine ⟨(x + m) :: rest, by simpa using length, ?_, ?_⟩
      · simp at sum ⊢; rw [Nat.mul_add]; omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact ⟨by have := head.1; omega, by simpa [Nat.add_mod_right] using head.2⟩
        · exact members z (List.mem_cons_of_mem x h)

/-- Any large enough integer in the class `t + y * d` is a sum of `t` members. -/
theorem twoResidue_represents (pos : 0 < t) (bound : y ≤ t) (large : t + y * d ≤ n)
    (cong : (t + y * d) % m = n % m) : Represents (twoResidue m d) t n := by
  have divides : (n - (t + y * d)) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq cong.symm
  have split := Nat.div_add_mod (n - (t + y * d)) m
  have shape : n = t + y * d + m * ((n - (t + y * d)) / m) := by omega
  rw [shape]
  exact twoResidue_shift (twoResidue_base t y bound) pos _

/-! ## Variable order -/

theorem orderAtMost_of_covers (modulus : 0 < m) (cover : CoversResidues m d r) :
    OrderAtMost (twoResidue m d) r := by
  refine ⟨r + r * d, fun n large => ?_⟩
  obtain ⟨t, bound, pos, y, below, reach⟩ := cover (n % m) (Nat.mod_lt n modulus)
  have scaled : y * d ≤ r * d := Nat.mul_le_mul_right d (Nat.le_trans below bound)
  have rep := twoResidue_represents pos below (by omega) reach
  exact ⟨t, bound, rep⟩

/-- One residue that no `t ∈ [1, r]` reaches rules out variable order `r`. -/
theorem not_orderAtMost_of_miss {c : Nat} (below : c < m)
    (miss : ¬ ∃ t ≤ r, 0 < t ∧ Reaches m d t c) :
    ¬ OrderAtMost (twoResidue m d) r := by
  intro ⟨N, cover⟩
  have modulus : 0 < m := by omega
  have far : N + 1 ≤ m * (N + 1) := Nat.le_mul_of_pos_left (N + 1) modulus
  obtain ⟨k, bound, xs, length, sum, members⟩ := cover (c + m * (N + 1)) (by omega)
  obtain ⟨y, few, reach⟩ := twoResidue_sum xs members
  have residue : (c + m * (N + 1)) % m = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt below]
  rw [sum, residue, length] at reach
  match k, xs with
  | 0, [] => simp at sum; omega
  | k + 1, _ => exact miss ⟨k + 1, bound, Nat.succ_pos k, y, by omega, reach⟩

/-! ## Exact order -/

/-- Multiplying by `d` is injective when `d` has an inverse. -/
theorem mod_zero_of_mul (inverse : d * e % m = 1) {w : Nat} (zero : w * d % m = 0) :
    w % m = 0 := by
  have unit : w * (d * e) % m = w % m := by
    rw [Nat.mul_mod, inverse, Nat.mul_one, Nat.mod_mod]
  rw [← unit, ← Nat.mul_assoc, ← Nat.mod_mul_mod, zero, Nat.zero_mul, Nat.zero_mod]

/-- With `m - 1` summands, choosing `y ≡ (n + 1) e` reaches residue `n`. -/
theorem coversExactly_of_inverse (two : 2 ≤ m) (inverse : d * e % m = 1) :
    CoversExactly (twoResidue m d) (m - 1) := by
  refine ⟨(m - 1) + (m - 1) * d, fun n large => ?_⟩
  let y := (n + 1) * e % m
  have below : y ≤ m - 1 := by have := Nat.mod_lt ((n + 1) * e) (by omega : 0 < m); omega
  have step : y * d % m = (n + 1) % m := by
    show (n + 1) * e % m * d % m = (n + 1) % m
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm e, Nat.mul_mod, inverse, Nat.mul_one,
      Nat.mod_mod]
  have reach : (m - 1 + y * d) % m = n % m := by
    rw [add_mod_congr rfl step, show m - 1 + (n + 1) = n + m by omega, Nat.add_mod_right]
  have scaled : y * d ≤ (m - 1) * d := Nat.mul_le_mul_right d below
  exact twoResidue_represents (by omega) below (by omega) reach

/-- With `j < m - 1` summands, `j + (j + 1) d` is missed: reaching it with
`y ≤ j` would make `(j + 1 - y) d ≡ 0` with `0 < j + 1 - y < m`. -/
theorem not_coversExactly_of_inverse (two : 2 ≤ m) (inverse : d * e % m = 1)
    {j : Nat} (short : j < m - 1) : ¬ CoversExactly (twoResidue m d) j := by
  intro ⟨N, cover⟩
  let c := (j + (j + 1) * d) % m
  have modulus : 0 < m := by omega
  have far : N + 1 ≤ m * (N + 1) := Nat.le_mul_of_pos_left (N + 1) modulus
  obtain ⟨xs, length, sum, members⟩ := cover (c + m * (N + 1)) (by omega)
  obtain ⟨y, few, reach⟩ := twoResidue_sum xs members
  have residue : (c + m * (N + 1)) % m = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  rw [sum, residue, length] at reach
  -- Invariant: `0 < w < m`, so `w` is not a multiple of `m`.
  let w := j + 1 - y
  have split : j + (j + 1) * d = (j + y * d) + w * d := by
    rw [show j + 1 = y + w by omega, Nat.add_mul]; omega
  have same : (j + y * d + w * d) % m = (j + y * d) % m := by rw [← split, reach]
  have zero : w * d % m = 0 := by
    simpa using Nat.sub_mod_eq_zero_of_mod_eq same
  have bounded : w % m = w := Nat.mod_eq_of_lt (by omega)
  have := mod_zero_of_mul inverse zero
  omega

end Submissions.Erdos336LeastOrderLowerBound.EveryOrder


/-! A one-third family of periodic witnesses.

For `s ≥ 1` let `r = 3s + 1` and `m = 3s² + 6s + 2`, so `3m = r(r + 4) + 1`.
The basis `twoResidue m r`, the positive integers congruent to `1` or `r + 1`
modulo `m`, has least variable order exactly `r` and exact order
`m - 1 = 3s² + 6s + 1`. Hence `h(r) ≥ (r² - 6) / 3` for every `r ≥ 4`, which
is the lower half of the conjectured limit `h(r) / r² → 1/3`.

The constant `1/3` is Grekos's lower bound (1988); this family was found by
a computer search over two-residue bases and proved here independently of
his construction. For `s = 1` it gives `h(4) ≥ 10`, Plagne's lower bound
(2004). Small searches suggest two-residue bases cannot beat `r²/3 + O(r)`:
lattice translates of a triangle cover the plane with density at least `3/2`
(Fáry, 1950). -/

namespace Submissions.Erdos336LeastOrderLowerBound.EveryOrder

/-- The modulus: `3m = r (r + 4) + 1` for `r = 3s + 1`. -/
def oneThirdModulus (s : Nat) : Nat := 3 * (s * s) + 6 * s + 2

/-- The witness basis: residues `1` and `r + 1` modulo `oneThirdModulus s`. -/
def oneThirdBasis (s : Nat) : BasisSet := twoResidue (oneThirdModulus s) (3 * s + 1)

variable {s : Nat}

/-- Base-`b` digits are unique. -/
theorem digits_eq {b t y t' y' : Nat} (low : t < b) (low' : t' < b)
    (same : t + y * b = t' + y' * b) : t = t' ∧ y = y' := by
  have pos : 0 < b := by omega
  have digit := congrArg (· % b) same
  have rest := congrArg (· / b) same
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt low'] at digit
  simp only [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt low, Nat.div_eq_of_lt low'] at rest
  omega

/-- Base-`b` digits: `c = j + q b` with `j < b`, and `q < n` when `c < n b`. -/
theorem exists_digits {b n c : Nat} (below : c < n * b) :
    ∃ q j, c = j + q * b ∧ j < b ∧ q < n := by
  have pos : 0 < b := by
    cases b with
    | zero => simp at below
    | succ b => exact Nat.succ_pos b
  refine ⟨c / b, c % b, ?_, Nat.mod_lt c pos, (Nat.div_lt_iff_lt_mul pos).mpr below⟩
  have := Nat.mod_add_div c b
  rw [Nat.mul_comm b] at this; omega

/-- Covering for `d = r` and `m = (s + 1) r + 2s + 1` whenever `r ≥ 3s + 1`.
Write `c = j + q r`. Either `(t, y) = (j, q)` or `(r, q - 1)` reaches `c`
directly, or `(j + 2s + 1, q + s + 1)` reaches `c + m`. -/
theorem quotient_covers {r m : Nat} (pos : 1 ≤ s) (wide : 3 * s + 1 ≤ r)
    (modulus : m = (s + 1) * r + (2 * s + 1)) : CoversResidues m r r := by
  intro c below
  have room : m < (s + 2) * r := by rw [modulus, Nat.add_mul (s + 1) 1]; omega
  obtain ⟨q, j, digits, low, top⟩ := exists_digits (Nat.lt_trans below room)
  have direct : c % m = c := Nat.mod_eq_of_lt below
  by_cases straight : 0 < j ∧ q ≤ j
  · exact ⟨j, by omega, straight.1, q, straight.2, by rw [← digits]; exact direct⟩
  by_cases carry : j = 0 ∧ 0 < q
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    refine ⟨r, Nat.le_refl r, by omega, p, by omega, ?_⟩
    have shape : r + p * r = c := by rw [digits, carry.1, Nat.add_mul, Nat.one_mul]; omega
    rw [shape]; exact direct
  · -- Invariant here: `j ≤ s` and `q ≤ j + s`, so `y ≤ t ≤ r`.
    refine ⟨j + 2 * s + 1, by omega, by omega, q + s + 1, by omega, ?_⟩
    have shape : j + 2 * s + 1 + (q + s + 1) * r = c + m := by
      rw [digits, modulus, show q + s + 1 = q + (s + 1) by omega, Nat.add_mul]; omega
    rw [shape, Nat.add_mod_right]; exact direct

theorem oneThird_covers (pos : 1 ≤ s) :
    CoversResidues (oneThirdModulus s) (3 * s + 1) (3 * s + 1) :=
  quotient_covers pos (Nat.le_refl _) (by unfold oneThirdModulus; grind)

/-- `c = s + (s + 1) r` needs all `r` summands. Its lifts below `3m` are
`c = s + (s + 1) r`, whose digit `s` is below its quotient, and
`c + m = (2s + 3) r`, whose digit is zero. -/
theorem oneThird_miss :
    ¬ ∃ t ≤ 3 * s, 0 < t ∧
      Reaches (oneThirdModulus s) (3 * s + 1) t (s + (s + 1) * (3 * s + 1)) := by
  intro ⟨t, bound, pos, y, few, reach⟩
  let m := oneThirdModulus s
  have modulus : m = 3 * (s * s) + 6 * s + 2 := rfl
  have scaled : y * (3 * s + 1) ≤ 3 * s * (3 * s + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_trans few bound)
  have small : t + y * (3 * s + 1) ≤ 9 * (s * s) + 6 * s := by grind
  have quotient := Nat.div_add_mod (t + y * (3 * s + 1)) m
  rw [reach] at quotient
  have lifts : (t + y * (3 * s + 1)) / m < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; grind
  generalize (t + y * (3 * s + 1)) / m = k at quotient lifts
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have lift : t + y * (3 * s + 1) = s + (s + 1) * (3 * s + 1) := by omega
    have := digits_eq (by omega) (by omega) lift
    omega
  · have shape : m * 1 + (s + (s + 1) * (3 * s + 1)) = 0 + (2 * s + 3) * (3 * s + 1) := by
      rw [modulus]; grind
    have lift : t + y * (3 * s + 1) = 0 + (2 * s + 3) * (3 * s + 1) := by omega
    have := digits_eq (by omega) (by omega) lift
    omega
  · -- `2m + c` exceeds every value `t + y r` with `t ≤ 3s`.
    grind

/-- `r` is invertible modulo `m`: `r (m - r - 4) = 1 + (3s - 2) m`. -/
theorem oneThird_inverse (pos : 1 ≤ s) :
    (3 * s + 1) * (3 * (s * s) + 3 * s - 3) % oneThirdModulus s = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have identity : (3 * (u + 1) + 1) * (3 * ((u + 1) * (u + 1)) + 3 * (u + 1) - 3)
      = 1 + oneThirdModulus (u + 1) * (3 * u + 1) := by
    unfold oneThirdModulus; grind
  rw [identity, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by unfold oneThirdModulus; omega)

/-- **First milestone.** Least variable order `3s + 1`, exact order `3s² + 6s + 1`. -/
theorem attainableLeast_oneThird (pos : 1 ≤ s) :
    AttainableLeast (3 * s + 1) (3 * (s * s) + 6 * s + 1) := by
  have two : 2 ≤ oneThirdModulus s := by unfold oneThirdModulus; omega
  have pred : oneThirdModulus s - 1 = 3 * (s * s) + 6 * s + 1 := by unfold oneThirdModulus; omega
  have missBelow : s + (s + 1) * (3 * s + 1) < oneThirdModulus s := by
    unfold oneThirdModulus; grind
  refine ⟨oneThirdBasis s, ⟨orderAtMost_of_covers (by omega) (oneThird_covers pos), ?_⟩, ?_⟩
  · intro j short order
    exact not_orderAtMost_of_miss missBelow oneThird_miss (order.mono (by omega))
  · rw [← pred]
    exact ⟨coversExactly_of_inverse two (oneThird_inverse pos),
      fun j short => not_coversExactly_of_inverse two (oneThird_inverse pos) short⟩

/-- Every `r ≥ 4` attains an exact order `k` with `r² ≤ 3k + 6`. -/
theorem attainable_oneThird {r : Nat} (big : 4 ≤ r) : ∃ k, Attainable r k ∧ r * r ≤ 3 * k + 6 := by
  let s := (r - 1) / 3
  have pos : 1 ≤ s := by omega
  have fits : 3 * s + 1 ≤ r := by omega
  have close : r ≤ 3 * s + 3 := by omega
  refine ⟨3 * (s * s) + 6 * s + 1, ?_, ?_⟩
  · exact attainable_iff_least.mpr ⟨3 * s + 1, fits, attainableLeast_oneThird pos⟩
  · have square : r * r ≤ (3 * s + 3) * (3 * s + 3) := Nat.mul_le_mul close close
    grind

/-- Any attained maximum satisfies `r² ≤ 3 h(r) + 6` from `r = 4` on. -/
theorem Extremal.oneThird_le {h : Nat → Nat} (extremal : Extremal h) {r : Nat} (big : 4 ≤ r) :
    r * r ≤ 3 * h r + 6 := by
  obtain ⟨k, attainable, bound⟩ := attainable_oneThird big
  have := (extremal r (by omega)).2 k attainable
  omega

/-- The lower half of `TendsToOneThird`: eventually `h(r)/r² > 1/3 - 1/d`. -/
theorem Extremal.eventually_above {h : Nat → Nat} (extremal : Extremal h) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
      d * r ^ 2 < d * (3 * h r) + 3 * r ^ 2 := by
  intro d _
  refine ⟨2 * d + 4, fun r large _ => ?_⟩
  have lower := extremal.oneThird_le (r := r) (by omega)
  have scaled : d * (r * r) ≤ d * (3 * h r + 6) := Nat.mul_le_mul_left d lower
  have square : r ≤ r * r := Nat.le_mul_self r
  rw [Nat.pow_two, Nat.mul_add] at *
  omega

end Submissions.Erdos336LeastOrderLowerBound.EveryOrder


/-! Two-residue witnesses for the known small values, checked by computation.

`h(2) = 4` is due to Erdős and Graham (1980) and `h(3) = 7` to Nash (1993).
We prove only the lower bounds: the residues `{1, 4}` mod `5` and `{1, 6}`
mod `8` attain them with least variable orders `2` and `3`. -/

namespace Submissions.Erdos336LeastOrderLowerBound.EveryOrder

theorem attainableLeast_two_four : AttainableLeast 2 4 := by
  have cover : CoversResidues 5 3 2 := by unfold CoversResidues Reaches; decide
  refine ⟨twoResidue 5 3, ⟨orderAtMost_of_covers (by decide) cover, ?_⟩, ?_⟩
  · intro j short order
    have miss : ¬ ∃ t ≤ 1, 0 < t ∧ Reaches 5 3 t 0 := by unfold Reaches; decide
    exact not_orderAtMost_of_miss (by decide) miss (order.mono (by omega))
  · have inverse : 3 * 2 % 5 = 1 := by decide
    exact ⟨coversExactly_of_inverse (by decide) inverse,
      fun _ short => not_coversExactly_of_inverse (by decide) inverse short⟩

theorem attainableLeast_three_seven : AttainableLeast 3 7 := by
  have cover : CoversResidues 8 5 3 := by unfold CoversResidues Reaches; decide
  refine ⟨twoResidue 8 5, ⟨orderAtMost_of_covers (by decide) cover, ?_⟩, ?_⟩
  · intro j short order
    have miss : ¬ ∃ t ≤ 2, 0 < t ∧ Reaches 8 5 t 0 := by unfold Reaches; decide
    exact not_orderAtMost_of_miss (by decide) miss (order.mono (by omega))
  · have inverse : 5 * 5 % 8 = 1 := by decide
    exact ⟨coversExactly_of_inverse (by decide) inverse,
      fun _ short => not_coversExactly_of_inverse (by decide) inverse short⟩

end Submissions.Erdos336LeastOrderLowerBound.EveryOrder


/-! Periodic witnesses for every least variable order `r ≥ 2`.

`OneThird.lean` covers `r = 3s + 1`. Here two more two-residue families
cover the other classes modulo `3`; each was found by computer search.

* `r = 3s + 2`: `d = r`, `m = 3s² + 7s + 3 = (s + 1) r + 2s + 1`, and
  `r (r + 3) = 3m + 1`. The shape matches the `3s + 1` family, so the same
  covering works; exact order `m - 1` is a little below the search optimum
  `(r² + 4r)/3`, which needs a less regular `d ≡ -(r + 2)`.
* `r = 3s`: `d = r + 2`, `m = 3s² + 4s + 1`, and `d² = 3m + 1`. Exact order
  `m - 1 = (r² + 4r)/3` matches the search optimum.

Together with `h(2) ≥ 4`, every `r ≥ 2` is the least variable order of a
basis with exact order `k` where `r² + 3r ≤ 3k + 4`. -/

namespace Submissions.Erdos336LeastOrderLowerBound.EveryOrder

variable {s : Nat}

/-! ## `r = 3s + 2` -/

def twoModulus (s : Nat) : Nat := 3 * (s * s) + 7 * s + 3

/-- `(s + 1) r` needs all `r` summands: every sum of fewer has a nonzero
last digit. Its lifts below `3m` are `0 + (s + 1) r` and
`(2s + 1) + (2s + 2) r`, whose digit is below its quotient. -/
theorem two_miss :
    ¬ ∃ t ≤ 3 * s + 1, 0 < t ∧ Reaches (twoModulus s) (3 * s + 2) t ((s + 1) * (3 * s + 2)) := by
  intro ⟨t, bound, pos, y, few, reach⟩
  let m := twoModulus s
  have modulus : m = 3 * (s * s) + 7 * s + 3 := rfl
  have scaled : y * (3 * s + 2) ≤ (3 * s + 1) * (3 * s + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_trans few bound)
  have small : t + y * (3 * s + 2) ≤ 9 * (s * s) + 12 * s + 3 := by grind
  have quotient := Nat.div_add_mod (t + y * (3 * s + 2)) m
  rw [reach] at quotient
  have lifts : (t + y * (3 * s + 2)) / m < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; grind
  generalize (t + y * (3 * s + 2)) / m = k at quotient lifts
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have lift : t + y * (3 * s + 2) = 0 + (s + 1) * (3 * s + 2) := by omega
    have := digits_eq (by omega) (by omega) lift
    omega
  · have shape : m * 1 + (s + 1) * (3 * s + 2) = (2 * s + 1) + (2 * s + 2) * (3 * s + 2) := by
      rw [modulus]; grind
    have lift : t + y * (3 * s + 2) = (2 * s + 1) + (2 * s + 2) * (3 * s + 2) := by omega
    have := digits_eq (by omega) (by omega) lift
    omega
  · -- `2m + c` exceeds every value `t + y r` with `t ≤ 3s + 1`.
    grind

theorem two_inverse : (3 * s + 2) * (3 * s + 5) % twoModulus s = 1 := by
  have identity : (3 * s + 2) * (3 * s + 5) = 1 + twoModulus s * 3 := by
    unfold twoModulus; grind
  rw [identity, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by unfold twoModulus; omega)

/-- Least variable order `3s + 2`, exact order `3s² + 7s + 2`. -/
theorem attainableLeast_two (pos : 1 ≤ s) :
    AttainableLeast (3 * s + 2) (3 * (s * s) + 7 * s + 2) := by
  have two : 2 ≤ twoModulus s := by unfold twoModulus; omega
  have pred : twoModulus s - 1 = 3 * (s * s) + 7 * s + 2 := by unfold twoModulus; omega
  have missBelow : (s + 1) * (3 * s + 2) < twoModulus s := by unfold twoModulus; grind
  have cover : CoversResidues (twoModulus s) (3 * s + 2) (3 * s + 2) :=
    quotient_covers pos (by omega) (by unfold twoModulus; grind)
  refine ⟨twoResidue (twoModulus s) (3 * s + 2), ⟨orderAtMost_of_covers (by omega) cover, ?_⟩, ?_⟩
  · intro j short order
    exact not_orderAtMost_of_miss missBelow two_miss (order.mono (by omega))
  · rw [← pred]
    exact ⟨coversExactly_of_inverse two two_inverse,
      fun _ short => not_coversExactly_of_inverse two two_inverse short⟩

/-! ## `r = 3s` -/

def zeroModulus (s : Nat) : Nat := 3 * (s * s) + 4 * s + 1

/-- Covering in base `D = r + 2`, where digits up to `r = D - 2` are usable.
Write `c = j + q D`. Either `(j, q)` reaches `c` directly, or `c + m` is
reached by `(2s, q + s + 1)` when `j = D - 1` and by `(j + 2s + 1, q + s)`
otherwise. -/
theorem zero_covers (pos : 1 ≤ s) :
    CoversResidues (zeroModulus s) (3 * s + 2) (3 * s) := by
  intro c below
  let m := zeroModulus s
  have modulus : m = s * (3 * s + 2) + (2 * s + 1) := by
    show zeroModulus s = _; unfold zeroModulus; grind
  have room : m < (s + 1) * (3 * s + 2) := by rw [modulus, Nat.add_mul s 1]; omega
  obtain ⟨q, j, digits, low, top⟩ := exists_digits (Nat.lt_trans below room)
  have direct : c % m = c := Nat.mod_eq_of_lt below
  have lifted : (c + m) % m = c := by rw [Nat.add_mod_right]; exact direct
  by_cases straight : 0 < j ∧ q ≤ j ∧ j ≤ 3 * s
  · exact ⟨j, straight.2.2, straight.1, q, straight.2.1, by rw [← digits]; exact direct⟩
  by_cases top_digit : j = 3 * s + 1
  · -- Invariant: `c < m` forces `q < s`, so `y = q + s + 1 ≤ 2s = t`.
    have early : q < s := by
      have : q * (3 * s + 2) < s * (3 * s + 2) := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨2 * s, by omega, by omega, q + s + 1, by omega, ?_⟩
    have shape : 2 * s + (q + s + 1) * (3 * s + 2) = c + m := by
      rw [digits, modulus, top_digit, show q + s + 1 = q + s + 1 * 1 by omega,
        Nat.add_mul, Nat.add_mul]
      omega
    rw [shape]; exact lifted
  · -- Invariant: `j = 0` or `j < q ≤ s`, so `j < s` and `y = q + s ≤ t ≤ 3s`.
    refine ⟨j + 2 * s + 1, by omega, by omega, q + s, by omega, ?_⟩
    have shape : j + 2 * s + 1 + (q + s) * (3 * s + 2) = c + m := by
      rw [digits, modulus, Nat.add_mul]; omega
    rw [shape]; exact lifted

/-- `c = (s - 1) + s D` needs all `r` summands. Its lifts below `3m` are
`c`, whose digit `s - 1` is below its quotient `s`, and
`c + m = 3s + 2s D`, whose digit `3s` exceeds `r - 1`. -/
theorem zero_miss (pos : 1 ≤ s) :
    ¬ ∃ t ≤ 3 * s - 1, 0 < t ∧
      Reaches (zeroModulus s) (3 * s + 2) t ((s - 1) + s * (3 * s + 2)) := by
  intro ⟨t, bound, tpos, y, few, reach⟩
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  let m := zeroModulus (u + 1)
  have modulus : m = 3 * ((u + 1) * (u + 1)) + 4 * (u + 1) + 1 := rfl
  have scaled : y * (3 * (u + 1) + 2) ≤ (3 * u + 2) * (3 * (u + 1) + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have small : t + y * (3 * (u + 1) + 2) ≤ 9 * (u * u) + 24 * u + 12 := by grind
  have quotient := Nat.div_add_mod (t + y * (3 * (u + 1) + 2)) m
  rw [reach] at quotient
  have lifts : (t + y * (3 * (u + 1) + 2)) / m < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; grind
  generalize (t + y * (3 * (u + 1) + 2)) / m = k at quotient lifts
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have lift : t + y * (3 * (u + 1) + 2) = u + (u + 1) * (3 * (u + 1) + 2) := by omega
    have := digits_eq (by omega) (by omega) lift
    omega
  · have shape : m * 1 + (u + 1 - 1 + (u + 1) * (3 * (u + 1) + 2))
        = (3 * u + 3) + (2 * u + 2) * (3 * (u + 1) + 2) := by
      rw [modulus]; grind
    have lift : t + y * (3 * (u + 1) + 2) = (3 * u + 3) + (2 * u + 2) * (3 * (u + 1) + 2) := by
      omega
    have := digits_eq (by omega) (by omega) lift
    omega
  · -- `2m + c` exceeds every value `t + y D` with `t ≤ 3s - 1`.
    grind

theorem zero_inverse (pos : 1 ≤ s) : (3 * s + 2) * (3 * s + 2) % zeroModulus s = 1 := by
  have identity : (3 * s + 2) * (3 * s + 2) = 1 + zeroModulus s * 3 := by
    unfold zeroModulus; grind
  rw [identity, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by unfold zeroModulus; omega)

/-- Least variable order `3s`, exact order `3s² + 4s`. -/
theorem attainableLeast_zero (pos : 1 ≤ s) :
    AttainableLeast (3 * s) (3 * (s * s) + 4 * s) := by
  have two : 2 ≤ zeroModulus s := by unfold zeroModulus; omega
  have pred : zeroModulus s - 1 = 3 * (s * s) + 4 * s := by unfold zeroModulus; omega
  have missBelow : (s - 1) + s * (3 * s + 2) < zeroModulus s := by
    have : s * (3 * s + 2) = 3 * (s * s) + 2 * s := by grind
    unfold zeroModulus; omega
  refine ⟨twoResidue (zeroModulus s) (3 * s + 2),
    ⟨orderAtMost_of_covers (by omega) (zero_covers pos), ?_⟩, ?_⟩
  · intro j short order
    exact not_orderAtMost_of_miss missBelow (zero_miss pos) (order.mono (by omega))
  · rw [← pred]
    exact ⟨coversExactly_of_inverse two (zero_inverse pos),
      fun _ short => not_coversExactly_of_inverse two (zero_inverse pos) short⟩

/-! ## Every order -/

/-- **Milestone.** Every `r ≥ 2` is the least variable order of a basis whose
exact order `k` satisfies `r² + 3r ≤ 3k + 4`. -/
theorem attainableLeast_every {r : Nat} (big : 2 ≤ r) :
    ∃ k, AttainableLeast r k ∧ r * r + 3 * r ≤ 3 * k + 4 := by
  obtain ⟨s, rfl | rfl | rfl⟩ : ∃ s, r = 3 * s ∨ r = 3 * s + 1 ∨ r = 3 * s + 2 :=
    ⟨r / 3, by omega⟩
  · exact ⟨_, attainableLeast_zero (by omega), by grind⟩
  · exact ⟨_, attainableLeast_oneThird (by omega), by grind⟩
  · by_cases zero : s = 0
    · subst zero; exact ⟨4, attainableLeast_two_four, by decide⟩
    · exact ⟨_, attainableLeast_two (by omega), by grind⟩

/-- Any attained maximum satisfies `r² + 3r ≤ 3 h(r) + 4` for every `r ≥ 2`. -/
theorem Extremal.every_le {h : Nat → Nat} (extremal : Extremal h) {r : Nat} (big : 2 ≤ r) :
    r * r + 3 * r ≤ 3 * h r + 4 := by
  obtain ⟨k, least, bound⟩ := attainableLeast_every big
  have := (extremal r big).2 k (attainable_iff_least.mpr ⟨r, Nat.le_refl r, least⟩)
  omega

end Submissions.Erdos336LeastOrderLowerBound.EveryOrder

namespace Submissions.Erdos336LeastOrderLowerBound.EveryOrder

theorem proof : ∀ r : Nat, 2 ≤ r → ∃ (A : Nat → Prop) (k : Nat),
    VariableOrder A r ∧ ExactOrder A k ∧ r * r + 3 * r ≤ 3 * k + 4 := by
  intro r big
  obtain ⟨k, ⟨A, least, exact⟩, bound⟩ := attainableLeast_every big
  exact ⟨A, k, least, exact, bound⟩

end Submissions.Erdos336LeastOrderLowerBound.EveryOrder
