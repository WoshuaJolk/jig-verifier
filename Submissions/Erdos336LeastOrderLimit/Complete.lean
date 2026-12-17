import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Prod
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Port of our repository that1nerdy/erdos 71329f5 to Jig's Lean version (v4.33.0, Mathlib db584cd); no code from Snyder's development. Changes: `CommRing`, `IsLinearOrder` qualified as `Lean.Grind.CommRing`, `Std.IsLinearOrder` in Erdos336.TriangleArithmetic (ambiguous once Mathlib shares the file); `push_cast at sum ⊢` and `push_cast at hn nEq` in Erdos336Real.liftedSum and CosetCovers.coversExactly (newer Mathlib normalizes casts of list sums). Flattened from Erdos336, Erdos336.TriangleArithmetic, Erdos336.LeastOrder, Erdos336.TwoResidue, Erdos336.OneThird, Erdos336.GapAbsorption, Erdos336.UniformBound, Erdos336.TriangleCover, Erdos336Real.TriangleReal, Erdos336Real.RegionCover, Erdos336Real.RegionPhase, Erdos336Real.RegionBasis, Erdos336Real.RegionLattice, Erdos336Real.RegionLift, Erdos336Real.RegionQuotient, Erdos336Real.DensityCount, Erdos336Real.DensityTail, Erdos336Real.RegionQuotientCount, Erdos336Real.RegionRepresentation, Erdos336Real.RegionQuotientCover, Erdos336Real.RegionQuotientGenerate, Erdos336Real.RegionQuotientDensity, Erdos336Real.DensityWords, Erdos336Real.DensityLower, Erdos336Real.DensityUpper, Erdos336Real.DensityIncrement, Erdos336Real.DensityWindowEnergy, Erdos336Real.DensityWindowSelect, Erdos336Real.DensityGrowthChain, Erdos336Real.DensityDoubling, Erdos336Real.DensityGrowth, Erdos336Real.FourierBasic, Erdos336Real.FourierSmoothing, Erdos336Real.FourierSplit, Erdos336Real.FourierExtraction, Erdos336Real.FourierUniform, Erdos336Real.Prefix, Erdos336Real.PrefixBasis, Erdos336Real.PrefixEmbed, Erdos336Real.PrefixWeakDensity, Erdos336Real.FourierTranslation, Erdos336Real.FourierLimit, Erdos336Real.FourierArcLift, Erdos336Real.FourierArc, Erdos336Real.PrefixDefect, Erdos336Real.PrefixPigeonhole, Erdos336Real.PrefixZero, Erdos336Real.PrefixBad, Erdos336Real.PrefixSmoothing, Erdos336Real.PrefixUniform, Erdos336Real.PrefixLimit, Erdos336Real.PrefixCharacter, Erdos336.Attainment, Erdos336.Limit, Erdos336.SmallCases, Erdos336.EveryOrder, Erdos336.LeastAttainment, Erdos336.LeastLimit, Erdos336.LatticeConstants, Erdos336Real.RegionRepresentationBound, Erdos336Real.UpperConditional, Erdos336Real.PrefixGrowth, Erdos336Real.RegionNarrowCoverage. -/

namespace Submissions.Erdos336LeastOrderLimit.Complete

-- Erdos336
section
/-! Asymptotic additive bases for https://www.erdosproblems.com/336. -/

namespace Erdos336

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

end Erdos336
end

-- Erdos336.TriangleArithmetic
section
/-!
# The sharp inequality behind the triangle covering bound

The lattice lemma in the proposed upper bound says: if lattice translates of
the triangle `x, y ≥ 0, x + y ≤ H` cover the plane, then `3 · det ≤ H²`.
Its proof picks one point per coset and finds that the chosen points fill a
rectangle `[0, W) × [0, V)` with the corner `[u, W) × [v, V)` removed. Both
arms stay inside the triangle, so `W + v ≤ H` and `u + V ≤ H`, and the area
`W v + u V - u v` is at most `H (u + v) - u² - u v - v²`. Then
`H² - 3 (H (u + v) - u² - u v - v²) = (H - 3 (u + v) / 2)² + 3 (u - v)² / 4`
gives the bound. Equality holds at `u = v = H / 3`.

These lemmas hold in every linearly ordered commutative ring that `grind`
knows, so they apply to `Int` and `Rat` here and, through Mathlib's `grind`
instances, to the reals. A rectangle without a corner is the case
`u = W, v = V`.
-/

namespace Erdos336

open Lean.Grind Std

variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [LawfulOrderLT R] [Std.IsLinearOrder R]
  [OrderedRing R]

/-- The quadratic bound: `3 (H (u + v) - u² - u v - v²) ≤ H²` for all `H, u, v`.
Multiply by four and complete the square. -/
theorem corner_quadratic_le (H u v : R) :
    3 * (H * (u + v) - u * u - u * v - v * v) ≤ H * H := by
  have centered : 0 ≤ (2 * H - 3 * (u + v)) ^ 2 := OrderedRing.sq_nonneg
  have skew : 0 ≤ (u - v) ^ 2 := OrderedRing.sq_nonneg
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
/-- Equality at `u = v = t`, `H = 3 t`, so the constant `3` is sharp. -/
theorem corner_quadratic_sharp (t : R) :
    3 * (3 * t * (t + t) - t * t - t * t - t * t) = 3 * t * (3 * t) := by
  grind

/-- A rectangle `[0, W) × [0, V)` minus the corner `[u, W) × [v, V)` has area
`W v + u V - u v`. If both arms fit under `x + y ≤ H`, three times that area is
at most `H²`. -/
theorem lShape_area_le {H W V u v : R} (uNonneg : 0 ≤ u) (vNonneg : 0 ≤ v)
    (lowerArm : W + v ≤ H) (leftArm : u + V ≤ H) :
    3 * (W * v + u * V - u * v) ≤ H * H := by
  have lower : W * v ≤ (H - v) * v :=
    OrderedRing.mul_le_mul_of_nonneg_right (by grind) vNonneg
  have left : u * V ≤ u * (H - u) :=
    OrderedRing.mul_le_mul_of_nonneg_left (by grind) uNonneg
  have := corner_quadratic_le H u v
  grind

end Erdos336
end

-- Erdos336.LeastOrder
section

/-! Erdős and Graham's original formulation (Acta Arith. 37 (1980), 201–207):
`ord(A)` is the **least** `r` such that every sufficiently large integer is a
sum of at most `r` elements of `A`, and `g(r)` maximizes `ord*(A)` over bases
with `ord(A) = r`. Bloom's #336 only bounds the variable order from above;
here the at-most version is the running maximum of the least version. -/

namespace Erdos336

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

end Erdos336
end

-- Erdos336.TwoResidue
section

/-! Periodic bases with two residue classes.

`twoResidue m d` holds the positive integers congruent to `1` or `1 + d`
modulo `m`. A sum of `t` of them with `y` from the second class is congruent
to `t + y * d`, and every large integer in such a class is reachable. So both
orders reduce to arithmetic in `ℤ/m`:

* variable order: every residue is `t + y * d` with `y ≤ t ≤ r`, `0 < t`;
* exact order: if `d` is invertible modulo `m`, it is exactly `m - 1`.

This reduction appears in Erdős and Graham's analysis of bases with an exact
order (Acta Arith. 37 (1980), 201–207). -/

namespace Erdos336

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

end Erdos336
end

-- Erdos336.OneThird
section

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

namespace Erdos336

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

end Erdos336
end

-- Erdos336.GapAbsorption
section

/-!
# Absorbing a length gap: large multiples of `d` get one uniform length

First reduction for a uniform upper bound on exact orders, after
Erdős and Graham, *On bases with an exact order*, Acta Arith. 37 (1980),
proof of Theorem 2, steps (8) to (15).

Let `A` have order at most `r`. Two steps:

1. **Length shift.** Some `m` is a sum of `c` elements and also of `r + 1`
   elements, with `1 ≤ c ≤ r`. Take `m = (r + 1) a` for a large `a ∈ A`.
   Put `d = r + 1 - c ≥ 1`.
2. **Absorption.** Mixing the two representations of `m` gives
   `u m` with every length `u c + i d`, `i ≤ u`. A short representation
   of `x` with `k ≤ r` summands, repeated `d` times, has length `d k`; we
   pad it to `d r` by choosing `i = r - k` in `u d m`. Hence every large
   multiple of `d` has a representation of the single length
   `d r + u d c`, once `u d ≥ r - 1`.

The length only depends on `r`, `c` and `d`, never on `A`; with the least
admissible `u` it is at most `(5 r² + 2 r + 1) / 4`. Covering the residues
modulo `d` with one more uniform length is the remaining step toward a
uniform bound on the exact order.
-/

namespace Erdos336

variable {A : BasisSet} {c d j k m n r x y : Nat}

/-! ## Arithmetic on representations -/

theorem Represents.single (member : A x) : Represents A 1 x :=
  ⟨[x], rfl, by simp, by simp [member]⟩

/-- Concatenating representations adds both lengths and sums. -/
theorem Represents.add (left : Represents A j x) (right : Represents A k y) :
    Represents A (j + k) (x + y) := by
  obtain ⟨xs, xsLength, xsSum, xsMembers⟩ := left
  obtain ⟨ys, ysLength, ysSum, ysMembers⟩ := right
  refine ⟨xs ++ ys, by simp [xsLength, ysLength], by simp [xsSum, ysSum], ?_⟩
  intro z member
  rcases List.mem_append.mp member with inXs | inYs
  · exact xsMembers z inXs
  · exact ysMembers z inYs

/-- Repeating one representation `t` times. -/
theorem Represents.repeat (rep : Represents A k x) (t : Nat) :
    Represents A (t * k) (t * x) := by
  induction t with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ t ih =>
    have sum := ih.add rep
    rw [show (t + 1) * k = t * k + k by grind, show (t + 1) * x = t * x + x by grind]
    exact sum

/-- Only the empty list has length zero, so it represents only zero. -/
theorem Represents.length_pos (rep : Represents A k n) (positive : 0 < n) : 0 < k := by
  obtain ⟨xs, length, sum, _⟩ := rep
  cases xs with
  | nil => simp at sum; omega
  | cons _ _ => simp at length; omega

/-- With `x` from `A` at most `bound`, a sum of `k` summands is at most `k * bound`. -/
theorem Represents.le_mul {bound : Nat} (rep : Represents A k n) (small : ∀ x, A x → x ≤ bound) :
    n ≤ k * bound := by
  obtain ⟨xs, length, sum, members⟩ := rep
  subst length sum
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := small x (members x (by simp))
    have tail := ih (fun z inXs => members z (by simp [inXs]))
    simp only [List.sum_cons, List.length_cons]
    grind

/-- If `m` has `c` and `c + d` summands, then `p * m` has `p * c + i * d`
summands for every `i ≤ p`: use the longer representation `i` times. -/
theorem Represents.mix (low : Represents A c m) (high : Represents A (c + d) m)
    {i p : Nat} (atMost : i ≤ p) : Represents A (p * c + i * d) (p * m) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le atMost
  have mixed := (high.repeat i).add (low.repeat q)
  rw [show i * (c + d) + q * c = (i + q) * c + i * d by grind,
    show i * m + q * m = (i + q) * m by grind] at mixed
  exact mixed

/-! ## Step 1: a length shift -/

/-- A basis of order at most `r` is unbounded: otherwise its `r`-fold sums are bounded. -/
theorem OrderAtMost.unbounded (order : OrderAtMost A r) (floor : Nat) :
    ∃ a, A a ∧ floor ≤ a := by
  obtain ⟨N, cover⟩ := order
  refine Classical.byContradiction fun noLarge => ?_
  have small : ∀ x, A x → x ≤ floor := by
    intro x member
    refine Nat.le_of_not_lt fun large => noLarge ⟨x, member, ?_⟩
    omega
  obtain ⟨k, bound, rep⟩ := cover (N + r * floor + 1) (by omega)
  have sumBound := rep.le_mul small
  have lengthBound : k * floor ≤ r * floor := Nat.mul_le_mul_right floor bound
  omega

/-- Erdős–Graham (10): some `m` has `c ≤ r` summands and also `r + 1` summands. -/
theorem OrderAtMost.lengthShift (order : OrderAtMost A r) :
    ∃ c m, 1 ≤ c ∧ c ≤ r ∧ Represents A c m ∧ Represents A (r + 1) m := by
  obtain ⟨N, cover⟩ := order
  obtain ⟨a, member, large⟩ := OrderAtMost.unbounded ⟨N, cover⟩ (N + 1)
  have long : Represents A (r + 1) ((r + 1) * a) := by
    have rep := (Represents.single member).repeat (r + 1)
    rwa [Nat.mul_one] at rep
  have atLeast : N ≤ (r + 1) * a := by
    have : a ≤ (r + 1) * a := Nat.le_mul_of_pos_left a (by omega)
    omega
  obtain ⟨c, bound, short⟩ := cover ((r + 1) * a) atLeast
  have positive : 0 < (r + 1) * a := Nat.mul_pos (by omega) (by omega)
  exact ⟨c, (r + 1) * a, short.length_pos positive, bound, short, long⟩

/-! ## Step 2: absorbing the gap -/

/-- Erdős–Graham (14): with `m` of lengths `c` and `c + d` and `r ≤ u d + 1`,
every large multiple of `d` has exactly `d r + u d c` summands. -/
theorem OrderAtMost.absorb (order : OrderAtMost A r)
    (low : Represents A c m) (high : Represents A (c + d) m)
    (u : Nat) (enough : r ≤ u * d + 1) :
    ∃ N, ∀ x ≥ N, Represents A (d * r + u * d * c) (d * x) := by
  obtain ⟨N, cover⟩ := order
  refine ⟨N + 1 + u * m, fun x large => ?_⟩
  -- `x = y + u m` with `y ≥ N + 1`, so `y` has a short representation.
  obtain ⟨y, split, yLarge⟩ : ∃ y, x = y + u * m ∧ N + 1 ≤ y := ⟨x - u * m, by omega, by omega⟩
  obtain ⟨k, bound, short⟩ := cover y (by omega)
  have positive : 0 < k := short.length_pos (by omega)
  -- `d y` has `d k` summands; `u d m` makes up the missing `(r - k) d`.
  have spread := short.repeat d
  have filler := low.mix high (i := r - k) (p := u * d) (by omega)
  have total := spread.add filler
  have lengthEq : d * k + (u * d * c + (r - k) * d) = d * r + u * d * c := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le bound
    rw [show k + s - k = s by omega]
    grind
  have sumEq : d * y + u * d * m = d * x := by
    subst split
    grind
  rw [lengthEq, sumEq] at total
  exact total

/-- The least `u` with `r ≤ u d + 1`, written without truncated subtraction. -/
def gapRepeats (r d : Nat) : Nat := (r + d - 2) / d

theorem gapRepeats_enough (positive : 1 ≤ d) (rPositive : 1 ≤ r) :
    r ≤ gapRepeats r d * d + 1 := by
  have split := Nat.div_add_mod (r + d - 2) d
  have remainder := Nat.mod_lt (r + d - 2) (show 0 < d by omega)
  unfold gapRepeats
  rw [Nat.mul_comm]
  omega

theorem gapRepeats_mul_le : gapRepeats r d * d ≤ r + d - 2 := by
  unfold gapRepeats
  rw [Nat.mul_comm]
  exact Nat.mul_div_le (r + d - 2) d

/-- The absorbed length, with `c = r + 1 - d`. -/
def absorbedLength (r d : Nat) : Nat := d * r + gapRepeats r d * d * (r + 1 - d)

theorem signedSquare_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with nonneg | nonpos
  · exact Int.mul_nonneg nonneg nonneg
  · exact Int.mul_nonneg_of_nonpos_of_nonpos nonpos nonpos

/-- The polynomial bound behind `absorbedLength_le`, over `Int` so that the
square `(2 d - r - 3)²` can stay signed:
`4 (d r + (r + d - 2)(r + 1 - d)) + (2 d - r - 3)² = 5 r² + 2 r + 1`. -/
theorem absorbedPolynomial_le (d r filler : Int)
    (fillerBound : filler ≤ (r + d - 2) * (r + 1 - d)) :
    4 * (d * r + filler) ≤ 5 * r ^ 2 + 2 * r + 1 := by
  have square := signedSquare_nonneg (2 * d - r - 3)
  grind

/-- Every absorbed length is at most `(5 r² + 2 r + 1) / 4`. Equality needs
`2 d = r + 3` and `d ∣ r - 2`; for example `r = 7`, `d = 5` gives `65`. -/
theorem absorbedLength_le (positive : 1 ≤ d) (atMost : d ≤ r) :
    4 * absorbedLength r d ≤ 5 * r ^ 2 + 2 * r + 1 := by
  have repeats := gapRepeats_mul_le (r := r) (d := d)
  unfold absorbedLength
  generalize gapRepeats r d * d = ud at repeats ⊢
  have natStep : ud * (r + 1 - d) ≤ (r + d - 2) * (r + 1 - d) :=
    Nat.mul_le_mul_right _ repeats
  have intStep := Int.ofNat_le.mpr natStep
  rw [Int.natCast_mul, Int.natCast_mul,
    show ((r + d - 2 : Nat) : Int) = (r : Int) + d - 2 by omega,
    show ((r + 1 - d : Nat) : Int) = (r : Int) + 1 - d by omega] at intStep
  have bound := absorbedPolynomial_le d r _ intStep
  apply Int.ofNat_le.mp
  push_cast [show ((r + 1 - d : Nat) : Int) = (r : Int) + 1 - d by omega]
  exact bound

/-- **First reduction.** A basis of order at most `r` has some `d` with
`1 ≤ d ≤ r` such that all large multiples of `d` are sums of exactly
`absorbedLength r d ≤ (5 r² + 2 r + 1) / 4` elements. -/
theorem OrderAtMost.multiplesUniform (order : OrderAtMost A r) :
    ∃ d, 1 ≤ d ∧ d ≤ r ∧ ∃ N, ∀ x ≥ N, Represents A (absorbedLength r d) (d * x) := by
  obtain ⟨c, m, cPositive, cAtMost, low, long⟩ := order.lengthShift
  refine ⟨r + 1 - c, by omega, by omega, ?_⟩
  have high : Represents A (c + (r + 1 - c)) m := by
    rwa [show c + (r + 1 - c) = r + 1 by omega]
  have absorbed := order.absorb low high (gapRepeats r (r + 1 - c))
    (gapRepeats_enough (by omega) (by omega))
  unfold absorbedLength
  rwa [show r + 1 - (r + 1 - c) = c by omega]

end Erdos336
end

-- Erdos336.UniformBound
section

/-!
# A uniform upper bound on the exact order

`GapAbsorption` covers all large multiples of some `d ≤ r` with one length
`L ≤ (5 r² + 2 r + 1) / 4`. Here we cover the residues modulo `d` with one
more length `W < d² + d`, so every large integer is a sum of exactly
`L + W` elements. If `A` has exact order `k`, minimality gives `k ≤ L + W`,
hence `4 k + 3 ≤ 9 r² + 6 r` for every basis of order at most `r`.

Erdős and Graham (1980) cover residues by a chain of `gcd`s of at most
`log₂ d` steps, which yields their `5/4` constant. We instead shorten the
exact-order representation itself: among the prefixes of lengths
`0, d, 2 d, …, d²`, two have equal sums modulo `d` (pigeonhole), and
deleting the block between them keeps both the sum and the length modulo
`d`. This costs up to `d²` extra summands but needs no `gcd` theory.
Neither constant is near the conjectured `1/3`; the point is a bound that
depends on `r` alone.
-/

namespace Erdos336

variable {A : BasisSet} {d k n r : Nat}

/-! ## Pigeonhole and shortening -/

/-- `d + 1` values below `d` repeat. -/
theorem pigeonhole (f : Nat → Nat) (d : Nat) (below : ∀ i ≤ d, f i < d) :
    ∃ i j, i < j ∧ j ≤ d ∧ f i = f j := by
  induction d generalizing f with
  | zero => exact absurd (below 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ d ih =>
    by_cases repeatsLast : ∃ i, i ≤ d ∧ f i = f (d + 1)
    · obtain ⟨i, atMost, same⟩ := repeatsLast
      exact ⟨i, d + 1, by omega, Nat.le_refl _, same⟩
    · -- Close the gap at `f (d + 1)`: the other values fit below `d`.
      let g := fun i => if f i < f (d + 1) then f i else f i - 1
      have gBelow : ∀ i ≤ d, g i < d := by
        intro i atMost
        have differs : f i ≠ f (d + 1) := fun same => repeatsLast ⟨i, atMost, same⟩
        have fi := below i (by omega)
        have last := below (d + 1) (Nat.le_refl _)
        simp only [g]
        split <;> omega
      obtain ⟨i, j, lt, atMost, same⟩ := ih g gBelow
      have iDiffers : f i ≠ f (d + 1) := fun s => repeatsLast ⟨i, by omega, s⟩
      have jDiffers : f j ≠ f (d + 1) := fun s => repeatsLast ⟨j, atMost, s⟩
      refine ⟨i, j, lt, by omega, ?_⟩
      simp only [g] at same
      split at same <;> split at same <;> omega

/-- Cutting the block between two prefixes with equal sums modulo `d` keeps the
sum and the length modulo `d`. -/
theorem cutBlock (xs : List Nat) {p q : Nat} (before : p ≤ q) (inside : q ≤ xs.length)
    (sameSum : (xs.take p).sum % d = (xs.take q).sum % d) :
    let ys := xs.take p ++ xs.drop q
    ys.length + (q - p) = xs.length ∧ ys.sum % d = xs.sum % d ∧ ys.sum ≤ xs.sum := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le before
  have takeSplit : xs.take (p + gap) = xs.take p ++ (xs.drop p).take gap := List.take_add ..
  have dropSplit : xs.drop (p + gap) = (xs.drop p).drop gap := by simp [List.drop_drop]
  have whole : xs = xs.take p ++ ((xs.drop p).take gap ++ (xs.drop p).drop gap) := by
    rw [List.take_append_drop, List.take_append_drop]
  -- Name the three pieces: prefix, deleted block, suffix.
  generalize prefixDef : xs.take p = pre at *
  generalize blockDef : (xs.drop p).take gap = block at *
  generalize suffixDef : (xs.drop p).drop gap = suffix at *
  rw [takeSplit, List.sum_append] at sameSum
  rw [dropSplit]
  have lengths : pre.length + (block.length + suffix.length) = xs.length := by
    rw [whole]; simp
  have blockLength : block.length = gap := by
    rw [← blockDef, List.length_take, List.length_drop]; omega
  have sums : xs.sum = pre.sum + (block.sum + suffix.sum) := by
    rw [whole]; simp
  refine ⟨by simp; omega, ?_, by simp; omega⟩
  -- `pre + block ≡ pre`, so adding `suffix` to both sides keeps the congruence.
  rw [sums, List.sum_append, ← Nat.add_assoc, Nat.add_mod (pre.sum + block.sum),
    ← sameSum, ← Nat.add_mod]

/-- Any representation can be cut to at most `d²` summands while keeping the
sum and the length modulo `d`, and without increasing the sum. -/
theorem shorten (positive : 0 < d) (xs : List Nat) (members : ∀ x ∈ xs, A x) :
    ∃ ys : List Nat, (∀ y ∈ ys, A y) ∧ ys.length ≤ d * d ∧
      ys.length % d = xs.length % d ∧ ys.sum % d = xs.sum % d ∧ ys.sum ≤ xs.sum := by
  by_cases short : xs.length ≤ d * d
  · exact ⟨xs, members, short, rfl, rfl, Nat.le_refl _⟩
  · -- Prefixes of lengths `0, d, …, d · d` take `d + 1` residues below `d`.
    obtain ⟨i, j, lt, atMost, same⟩ :=
      pigeonhole (fun i => (xs.take (i * d)).sum % d) d (fun _ _ => Nat.mod_lt _ positive)
    have before : i * d ≤ j * d := Nat.mul_le_mul_right d (Nat.le_of_lt lt)
    have inside : j * d ≤ xs.length := by
      have := Nat.mul_le_mul_right d atMost
      omega
    have gapPositive : i * d < j * d := Nat.mul_lt_mul_of_pos_right lt positive
    obtain ⟨lengths, sums, smaller⟩ := cutBlock (d := d) xs before inside same
    have cutMembers : ∀ y ∈ xs.take (i * d) ++ xs.drop (j * d), A y := by
      intro y member
      rcases List.mem_append.mp member with inPrefix | inSuffix
      · exact members y (List.mem_of_mem_take inPrefix)
      · exact members y (List.mem_of_mem_drop inSuffix)
    obtain ⟨zs, zsMembers, zsShort, zsLength, zsSum, zsSmaller⟩ :=
      shorten positive _ cutMembers
    refine ⟨zs, zsMembers, zsShort, ?_, by rw [zsSum, sums], by omega⟩
    -- The deleted block has `(j - i) d` summands, a multiple of `d`.
    rw [zsLength, ← lengths, show j * d - i * d = (j - i) * d from (Nat.sub_mul ..).symm,
      Nat.add_mul_mod_self_right]
termination_by xs.length
decreasing_by
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-! ## Residues modulo `d` with one length -/

/-- Pad with copies of one element `a`; adding a multiple of `d` copies keeps
the sum modulo `d`. -/
theorem Represents.padMultiple {a ℓ s : Nat} (rep : Represents A ℓ s) (member : A a)
    (extra : Nat) : Represents A (ℓ + d * extra) (s + d * extra * a) := by
  have copies := (Represents.single member).repeat (d * extra)
  rw [Nat.mul_one] at copies
  exact rep.add copies

/-- An exact covering length `k` gives every residue modulo `d` a representative
with exactly `d * d + k % d` summands, all below one bound. -/
theorem CoversExactly.residues (covers : CoversExactly A k) (positive : 0 < d)
    {a : Nat} (member : A a) :
    ∃ bound, ∀ ρ < d, ∃ s, s ≤ bound ∧ s % d = ρ ∧ Represents A (d * d + k % d) s := by
  obtain ⟨N, cover⟩ := covers
  refine ⟨d * N + d + (d * d + d) * a, fun ρ below => ?_⟩
  have target : (d * N + ρ) % d = ρ := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt below]
  have atLeast : N ≤ d * N + ρ := by
    have := Nat.le_mul_of_pos_left N positive
    omega
  obtain ⟨xs, length, sum, members⟩ := cover (d * N + ρ) atLeast
  obtain ⟨ys, ysMembers, ysShort, ysLength, ysSum, ysSmaller⟩ := shorten positive xs members
  -- `ys` has `ℓ ≡ k` summands with `ℓ ≤ d²`; pad by a multiple of `d` up to `d² + k % d`.
  have split := Nat.div_add_mod ys.length d
  have kSplit := Nat.div_add_mod k d
  rw [length] at ysLength
  have quotient : ys.length / d ≤ d := by
    refine (Nat.div_le_iff_le_mul_add_pred positive).mpr ?_
    have : d * d ≤ d * d + (d - 1) := Nat.le_add_right _ _
    rw [Nat.mul_comm] at ysShort
    omega
  have padded := Represents.padMultiple (d := d) ⟨ys, rfl, rfl, ysMembers⟩ member
    (d - ys.length / d)
  have lengthEq : ys.length + d * (d - ys.length / d) = d * d + k % d := by
    rw [Nat.mul_sub, ← ysLength]
    have : d * (ys.length / d) ≤ d * d := Nat.mul_le_mul_left d quotient
    omega
  rw [lengthEq] at padded
  refine ⟨_, ?_, ?_, padded⟩
  · have extraBound : d * (d - ys.length / d) * a ≤ (d * d + d) * a := by
      apply Nat.mul_le_mul_right
      have : d * (d - ys.length / d) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le _ _)
      omega
    omega
  · rw [Nat.mul_assoc, Nat.add_mul_mod_self_left, ysSum, sum, target]

/-! ## The uniform bound -/

/-- Every large integer is a sum of exactly `absorbedLength r d + (d * d + k % d)`
elements, for the `d` of `OrderAtMost.multiplesUniform`. -/
theorem OrderAtMost.coversUniform (order : OrderAtMost A r) (covers : CoversExactly A k) :
    ∃ d, 1 ≤ d ∧ d ≤ r ∧ CoversExactly A (absorbedLength r d + (d * d + k % d)) := by
  obtain ⟨d, positive, atMost, N, multiples⟩ := order.multiplesUniform
  obtain ⟨a, member, _⟩ := order.unbounded 0
  obtain ⟨bound, residues⟩ := covers.residues (d := d) (by omega) member
  refine ⟨d, positive, atMost, bound + d * N, fun n large => ?_⟩
  obtain ⟨s, small, sameResidue, rep⟩ := residues (n % d) (Nat.mod_lt n (by omega))
  -- `n - s` is a large multiple of `d`, covered with the absorbed length.
  have divides : d ∣ n - s := Nat.dvd_of_mod_eq_zero
    (Nat.sub_mod_eq_zero_of_mod_eq sameResidue.symm)
  have multipleLarge : N ≤ (n - s) / d := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    rw [Nat.mul_comm]
    omega
  have total := (multiples ((n - s) / d) multipleLarge).add rep
  rwa [Nat.mul_div_cancel' divides, Nat.sub_add_cancel (by omega)] at total

/-- **Uniform bound.** A basis of order at most `r` with exact order `k`
has `4 k + 3 ≤ 9 r² + 6 r`, so `h(r) ≤ (9 r² + 6 r - 3) / 4`. -/
theorem ExactOrder.uniformBound (exactOrder : ExactOrder A k) (order : OrderAtMost A r) :
    4 * k + 3 ≤ 9 * r ^ 2 + 6 * r := by
  obtain ⟨d, positive, atMost, covers⟩ := order.coversUniform exactOrder.1
  have notBelow : ¬ absorbedLength r d + (d * d + k % d) < k :=
    fun below => exactOrder.2 _ below covers
  have absorbed := absorbedLength_le positive atMost
  have residue := Nat.mod_lt k (show 0 < d by omega)
  have square : d * d ≤ r * r := Nat.mul_le_mul atMost atMost
  rw [Nat.pow_two] at absorbed ⊢
  omega

end Erdos336
end

-- Erdos336.TriangleCover
section

/-!
# Corner removal: a triangle covering bound for subgroups of `ℤ²`

This is the corner-removal argument from the proposed upper bound, carried
out on integer points. Let `Λ` be a subgroup of `ℤ²` such that every integer
point is congruent to one with `x, y ≥ 0` and `x + y ≤ H`. Then any `n`
pairwise incongruent points satisfy `3 n ≤ (H + 2)²`
(`PlaneLattice.three_mul_le_of_triangleCovers`).

In every class we select the point of the quadrant that comes first by
`x + y`, then by `x`. A point is selected exactly when it lies on or above no
lattice vector that comes after zero in this order (`KeyPositive`). Let `W`
be the least first coordinate of such a vector with second coordinate at most
zero, and `V` the symmetric bound. Every selected point lies in
`[0, W) × [0, V)`. If some vector with both coordinates positive lies inside
the rectangle, the one with the least first coordinate, `(u, v)`, removes the
corner `[u, W) × [v, V)`. Otherwise take `(u, v) = (W, V)`. The corners
`(u - 1, V - 1)` and `(W - 1, v - 1)` are themselves selected, so they lie in
the triangle. That gives `u + V ≤ H + 2` and `W + v ≤ H + 2`, and
`lShape_area_le` finishes.

The `+ 2` is the price of counting integer points: the integer triangle of
side `H` covers the same points as the real triangle of side `H + 2` minus
its boundary layer. The bound is sharp: `{0, 1, 2}` modulo `3` with `H = 1`
gives `3 · 3 = 9 = (1 + 2)²` (`cyclic_triangle_sharp`).
-/

namespace Erdos336

/-- A subgroup of `ℤ²`, given by its membership predicate. -/
structure PlaneLattice where
  Mem : Int → Int → Prop
  zero_mem : Mem 0 0
  add_mem : ∀ {a b c d}, Mem a b → Mem c d → Mem (a + c) (b + d)
  neg_mem : ∀ {a b}, Mem a b → Mem (-a) (-b)

/-- `(a, b)` comes after zero when ordered by `a + b`, then by `a`. -/
def KeyPositive (a b : Int) : Prop := 0 < a + b ∨ (a + b = 0 ∧ 0 < a)

/-- Among `m` and the naturals below it, some least one satisfies `P`. -/
theorem exists_least {P : Nat → Prop} (m : Nat) (holds : P m) :
    ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  by_cases smaller : ∃ j < m, P j
  · obtain ⟨j, lt, pj⟩ := smaller
    exact exists_least j pj
  · exact ⟨m, holds, fun j lt pj => smaller ⟨j, lt, pj⟩⟩
termination_by m

namespace PlaneLattice

variable (Λ : PlaneLattice) {x y x' y' x'' y'' H : Int}

/-- Points differ by a lattice vector. -/
def Congr (x y x' y' : Int) : Prop := Λ.Mem (x - x') (y - y')

/-- The first point of its class in the quadrant: no lattice vector of positive
key lies weakly below and to the left of it. -/
def Selected (x y : Int) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ∀ a b, Λ.Mem a b → KeyPositive a b → ¬ (a ≤ x ∧ b ≤ y)

/-- Every integer point is congruent to one in the triangle `x, y ≥ 0`, `x + y ≤ H`. -/
def TriangleCovers (H : Int) : Prop :=
  ∀ x y, ∃ x' y', 0 ≤ x' ∧ 0 ≤ y' ∧ x' + y' ≤ H ∧ Λ.Congr x y x' y'

variable {Λ}

theorem mem_of_eq {a b a' b' : Int} (mem : Λ.Mem a b) (first : a = a') (second : b = b') :
    Λ.Mem a' b' := first ▸ second ▸ mem

theorem Congr.refl (x y : Int) : Λ.Congr x y x y :=
  mem_of_eq Λ.zero_mem (by omega) (by omega)

theorem Congr.symm (c : Λ.Congr x y x' y') : Λ.Congr x' y' x y :=
  mem_of_eq (Λ.neg_mem c) (by omega) (by omega)

theorem Congr.trans (c : Λ.Congr x y x' y') (c' : Λ.Congr x' y' x'' y'') :
    Λ.Congr x y x'' y'' :=
  mem_of_eq (Λ.add_mem c c') (by omega) (by omega)

/-- A quadrant point that is not selected lies above some lattice vector of
positive key. -/
theorem exists_below_of_not_selected (xNonneg : 0 ≤ x) (yNonneg : 0 ≤ y)
    (notSelected : ¬ Λ.Selected x y) :
    ∃ a b, Λ.Mem a b ∧ KeyPositive a b ∧ a ≤ x ∧ b ≤ y :=
  Classical.byContradiction fun none =>
    notSelected ⟨xNonneg, yNonneg, fun a b mem key below =>
      none ⟨a, b, mem, key, below.1, below.2⟩⟩

/-- Subtracting such vectors strictly lowers `(x + y, x)`, so every quadrant
point is congruent to a selected point with no larger coordinate sum. -/
theorem exists_selected (x y : Int) (xNonneg : 0 ≤ x) (yNonneg : 0 ≤ y) :
    ∃ x' y', Λ.Selected x' y' ∧ Λ.Congr x y x' y' ∧ x' + y' ≤ x + y := by
  by_cases selected : Λ.Selected x y
  · exact ⟨x, y, selected, Congr.refl x y, Int.le_refl _⟩
  · obtain ⟨a, b, mem, key, aBelow, bBelow⟩ :=
      exists_below_of_not_selected xNonneg yNonneg selected
    have lower : (x - a + (y - b)).toNat < (x + y).toNat ∨
        ((x - a + (y - b)).toNat = (x + y).toNat ∧ (x - a).toNat < x.toNat) := by
      unfold KeyPositive at key
      omega
    obtain ⟨x', y', selected', c, sum⟩ :=
      exists_selected (x - a) (y - b) (by omega) (by omega)
    refine ⟨x', y', selected', Congr.trans (mem_of_eq mem (by omega) (by omega)) c, ?_⟩
    unfold KeyPositive at key
    omega
termination_by ((x + y).toNat, x.toNat)
decreasing_by
  rcases lower with fewer | ⟨same, fewer⟩
  · exact Prod.Lex.left _ _ fewer
  · rw [same]
    exact Prod.Lex.right _ fewer

/-- A class has at most one selected point. -/
theorem selected_unique (selected : Λ.Selected x y) (selected' : Λ.Selected x' y')
    (c : Λ.Congr x y x' y') : x = x' ∧ y = y' := by
  apply Classical.byContradiction
  intro distinct
  have := selected.1
  have := selected.2.1
  have := selected'.1
  have := selected'.2.1
  have : KeyPositive (x - x') (y - y') ∨ KeyPositive (x' - x) (y' - y) := by
    unfold KeyPositive
    omega
  rcases this with key | key
  · exact selected.2.2 _ _ c key ⟨by omega, by omega⟩
  · exact selected'.2.2 _ _ c.symm key ⟨by omega, by omega⟩

section Covering

variable (cover : Λ.TriangleCovers H)
include cover

/-- Every integer point is congruent to a selected point. -/
theorem exists_selected_rep (x y : Int) : ∃ x' y', Λ.Selected x' y' ∧ Λ.Congr x y x' y' := by
  obtain ⟨x₀, y₀, xNonneg, yNonneg, _, c⟩ := cover x y
  obtain ⟨x', y', selected, c', _⟩ := exists_selected x₀ y₀ xNonneg yNonneg
  exact ⟨x', y', selected, c.trans c'⟩

/-- Selected points lie in the triangle. -/
theorem selected_sum_le (selected : Λ.Selected x y) : x + y ≤ H := by
  obtain ⟨x₀, y₀, xNonneg, yNonneg, inTriangle, c⟩ := cover x y
  obtain ⟨x', y', selected', c', sum⟩ := exists_selected x₀ y₀ xNonneg yNonneg
  have := selected_unique selected selected' (c.trans c')
  omega

theorem height_nonneg : 0 ≤ H := by
  obtain ⟨_, _, _, _, _, _⟩ := cover 0 0
  omega

/-- The bound `W` exists: `(H + 1, 0)` is not selected, so some lattice vector of
positive key has second coordinate at most zero. Take the least first
coordinate among those. -/
theorem exists_width : ∃ W : Nat, 0 < W ∧
    (∃ b, Λ.Mem W b ∧ KeyPositive W b ∧ b ≤ 0) ∧
    ∀ a b, Λ.Mem a b → KeyPositive a b → b ≤ 0 → (W : Int) ≤ a := by
  have := height_nonneg cover
  have notSelected : ¬ Λ.Selected (H + 1) 0 := fun s => by
    have := selected_sum_le cover s
    omega
  obtain ⟨a, b, mem, key, _, bBelow⟩ :=
    exists_below_of_not_selected (by omega) (Int.le_refl 0) notSelected
  obtain ⟨W, ⟨b', memW, keyW, b'Below⟩, least⟩ :=
    exists_least (P := fun k => ∃ b, Λ.Mem k b ∧ KeyPositive k b ∧ b ≤ 0) a.toNat
      ⟨b, mem_of_eq mem (by unfold KeyPositive at key; omega) rfl,
        by unfold KeyPositive at key ⊢; omega, bBelow⟩
  refine ⟨W, by unfold KeyPositive at keyW; omega, ⟨b', memW, keyW, b'Below⟩, ?_⟩
  intro a b mem key bBelow
  apply Classical.byContradiction
  intro lt
  have positive : 0 < a := by unfold KeyPositive at key; omega
  exact least a.toNat (by omega)
    ⟨b, mem_of_eq mem (by unfold KeyPositive at key; omega) rfl,
      by unfold KeyPositive at key ⊢; omega, bBelow⟩

/-- The bound `V`, symmetric to `W`. -/
theorem exists_height : ∃ V : Nat, 0 < V ∧
    (∃ a, Λ.Mem a V ∧ KeyPositive a V ∧ a ≤ 0) ∧
    ∀ a b, Λ.Mem a b → KeyPositive a b → a ≤ 0 → (V : Int) ≤ b := by
  have := height_nonneg cover
  have notSelected : ¬ Λ.Selected 0 (H + 1) := fun s => by
    have := selected_sum_le cover s
    omega
  obtain ⟨a, b, mem, key, aBelow, _⟩ :=
    exists_below_of_not_selected (Int.le_refl 0) (by omega) notSelected
  obtain ⟨V, ⟨a', memV, keyV, a'Below⟩, least⟩ :=
    exists_least (P := fun k => ∃ a, Λ.Mem a k ∧ KeyPositive a k ∧ a ≤ 0) b.toNat
      ⟨a, mem_of_eq mem rfl (by unfold KeyPositive at key; omega),
        by unfold KeyPositive at key ⊢; omega, aBelow⟩
  refine ⟨V, by unfold KeyPositive at keyV; omega, ⟨a', memV, keyV, a'Below⟩, ?_⟩
  intro a b mem key aBelow
  apply Classical.byContradiction
  intro lt
  have positive : 0 < b := by unfold KeyPositive at key; omega
  exact least b.toNat (by omega)
    ⟨a, mem_of_eq mem rfl (by unfold KeyPositive at key; omega),
      by unfold KeyPositive at key ⊢; omega, aBelow⟩

end Covering

theorem keyPositive_or_neg {a b : Int} (nonzero : a ≠ 0 ∨ b ≠ 0) :
    KeyPositive a b ∨ KeyPositive (-a) (-b) := by
  unfold KeyPositive
  omega

/-- The removed corner. If some lattice vector with both coordinates positive lies
in `[0, W) × [0, V)`, take the one with the least first coordinate, `(u, v)`.
Every other such vector lies weakly above and to the right of it: otherwise
their difference, oriented to have positive key, would undercut `W` or `V`.
If there is none, take `(u, v) = (W, V)`, and no corner is removed. -/
theorem exists_corner {W V : Nat} (widthPos : 0 < W) (heightPos : 0 < V)
    (widthBelow : ∀ a b, Λ.Mem a b → KeyPositive a b → b ≤ 0 → (W : Int) ≤ a)
    (heightBelow : ∀ a b, Λ.Mem a b → KeyPositive a b → a ≤ 0 → (V : Int) ≤ b) :
    ∃ u v : Nat, 0 < u ∧ u ≤ W ∧ 0 < v ∧ v ≤ V ∧ (Λ.Mem u v ∨ (u = W ∧ v = V)) ∧
      ∀ a b, Λ.Mem a b → 0 < a → 0 < b → a < W → b < V → (u : Int) ≤ a ∧ (v : Int) ≤ b := by
  by_cases inside : ∃ a b, Λ.Mem a b ∧ 0 < a ∧ 0 < b ∧ a < W ∧ b < V
  · obtain ⟨a, b, mem, aPos, bPos, aLt, bLt⟩ := inside
    obtain ⟨u, ⟨uPos, v, memUV, vPos, uLt, vLt⟩, least⟩ :=
      exists_least (P := fun k : Nat => 0 < k ∧ ∃ b : Int, Λ.Mem k b ∧ 0 < b ∧ (k : Int) < W ∧ b < V)
        a.toNat ⟨by omega, b, mem_of_eq mem (by omega) rfl, bPos, by omega, bLt⟩
    refine ⟨u, v.toNat, uPos, by omega, by omega, by omega,
      Or.inl (mem_of_eq memUV rfl (by omega)), fun a' b' mem' aPos' bPos' aLt' bLt' => ?_⟩
    have uLe : (u : Int) ≤ a' := Classical.byContradiction fun lt =>
      least a'.toNat (by omega) ⟨by omega, b', mem_of_eq mem' (by omega) rfl, bPos', by omega, bLt'⟩
    refine ⟨uLe, Classical.byContradiction fun lt => ?_⟩
    have diff : Λ.Mem (a' - u) (b' - v) :=
      mem_of_eq (Λ.add_mem mem' (Λ.neg_mem memUV)) (by omega) (by omega)
    rcases keyPositive_or_neg (a := a' - u) (b := b' - v) (by omega) with key | key
    · have := widthBelow _ _ diff key (by omega)
      omega
    · have := heightBelow _ _ (Λ.neg_mem diff) key (by omega)
      omega
  · exact ⟨W, V, widthPos, Nat.le_refl W, heightPos, Nat.le_refl V, Or.inr ⟨rfl, rfl⟩,
      fun a b mem aPos bPos aLt bLt => (inside ⟨a, b, mem, aPos, bPos, aLt, bLt⟩).elim⟩

/-- Every point of the L-shape `[0, W) × [0, V)` minus `[u, W) × [v, V)` is selected. -/
theorem selected_of_lShape {W V u v : Nat}
    (widthBelow : ∀ a b, Λ.Mem a b → KeyPositive a b → b ≤ 0 → (W : Int) ≤ a)
    (heightBelow : ∀ a b, Λ.Mem a b → KeyPositive a b → a ≤ 0 → (V : Int) ≤ b)
    (candidates : ∀ a b, Λ.Mem a b → 0 < a → 0 < b → a < W → b < V →
      (u : Int) ≤ a ∧ (v : Int) ≤ b)
    (xNonneg : 0 ≤ x) (yNonneg : 0 ≤ y) (xLt : x < W) (yLt : y < V) (outside : x < u ∨ y < v) :
    Λ.Selected x y := by
  refine ⟨xNonneg, yNonneg, fun a b mem key below => ?_⟩
  by_cases bPos : 0 < b
  · by_cases aPos : 0 < a
    · have := candidates a b mem aPos bPos (by omega) (by omega)
      omega
    · have := heightBelow a b mem key (by omega)
      omega
  · have := widthBelow a b mem key (by omega)
    omega

/-- Conversely, every selected point lies in the L-shape. -/
theorem lShape_of_selected {W V u v : Nat}
    (widthWitness : ∃ b, Λ.Mem W b ∧ KeyPositive W b ∧ b ≤ 0)
    (heightWitness : ∃ a, Λ.Mem a V ∧ KeyPositive a V ∧ a ≤ 0)
    (uPos : 0 < u) (vPos : 0 < v) (corner : Λ.Mem u v ∨ (u = W ∧ v = V))
    (selected : Λ.Selected x y) : x < W ∧ y < V ∧ (x < u ∨ y < v) := by
  obtain ⟨xNonneg, yNonneg, avoids⟩ := selected
  obtain ⟨b, memW, keyW, bNonpos⟩ := widthWitness
  obtain ⟨a, memV, keyV, aNonpos⟩ := heightWitness
  have xLt : x < W := Classical.byContradiction fun _ =>
    avoids _ _ memW keyW ⟨by omega, by omega⟩
  have yLt : y < V := Classical.byContradiction fun _ =>
    avoids _ _ memV keyV ⟨by omega, by omega⟩
  refine ⟨xLt, yLt, ?_⟩
  rcases corner with mem | ⟨rfl, rfl⟩
  · exact Classical.byContradiction fun _ =>
      avoids _ _ mem (by unfold KeyPositive; omega) ⟨by omega, by omega⟩
  · omega

end PlaneLattice

/-! ## Counting the L-shape -/

/-- Number the L-shape row by row: rows below `v` have `W` points, rows from
`v` up have `u`. -/
def lIndex (W u v x y : Nat) : Nat := if y < v then y * W + x else v * W + (y - v) * u + x

theorem lIndex_injective {W u v x y x' y' : Nat}
    (inShape : x < W ∧ (x < u ∨ y < v)) (inShape' : x' < W ∧ (x' < u ∨ y' < v))
    (same : lIndex W u v x y = lIndex W u v x' y') : x = x' ∧ y = y' := by
  unfold lIndex at same
  by_cases low : y < v <;> by_cases low' : y' < v <;> simp only [low, low', ↓reduceIte] at same
  · exact digits_eq inShape.1 inShape'.1 (by rw [Nat.add_comm x, Nat.add_comm x']; exact same)
  · have : (y + 1) * W ≤ v * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at this
    omega
  · have : (y' + 1) * W ≤ v * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at this
    omega
  · have := digits_eq (b := u) (t := x) (t' := x') (y := y - v) (y' := y' - v)
      (by omega) (by omega) (by omega)
    omega

theorem lIndex_lt {W V u v x y : Nat} (vLe : v ≤ V) (xLt : x < W) (yLt : y < V)
    (outside : x < u ∨ y < v) : lIndex W u v x y < v * W + (V - v) * u := by
  unfold lIndex
  split
  · have : (y + 1) * W ≤ v * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at this
    omega
  · have : (y - v + 1) * u ≤ (V - v) * u := Nat.mul_le_mul_right u (by omega)
    rw [Nat.succ_mul] at this
    omega

namespace PlaneLattice

variable {Λ : PlaneLattice} {H : Int}

/-- **Triangle covering bound for subgroups of `ℤ²`.** If every integer point is
congruent to one in the triangle `x, y ≥ 0`, `x + y ≤ H`, then any `n` pairwise
incongruent points satisfy `3 n ≤ (H + 2)²`. Taking `n` to be the index gives
`3 [ℤ² : Λ] ≤ (H + 2)²`. -/
theorem three_mul_le_of_triangleCovers (cover : Λ.TriangleCovers H) {n : Nat}
    (px py : Nat → Int)
    (incongruent : ∀ i j, i < j → j < n → ¬ Λ.Congr (px i) (py i) (px j) (py j)) :
    3 * (n : Int) ≤ (H + 2) * (H + 2) := by
  obtain ⟨W, widthPos, widthWitness, widthBelow⟩ := exists_width cover
  obtain ⟨V, heightPos, heightWitness, heightBelow⟩ := exists_height cover
  obtain ⟨u, v, uPos, uLe, vPos, vLe, corner, candidates⟩ :=
    exists_corner widthPos heightPos widthBelow heightBelow
  have inShape := fun (x y : Int) (s : Λ.Selected x y) =>
    lShape_of_selected widthWitness heightWitness uPos vPos corner s
  -- The inner corners of the L are selected, so they lie in the triangle.
  have lowerArm : (W : Int) + v ≤ H + 2 := by
    have := selected_sum_le cover (selected_of_lShape (x := (W : Int) - 1) (y := (v : Int) - 1)
      widthBelow heightBelow candidates (by omega) (by omega) (by omega) (by omega) (by omega))
    omega
  have leftArm : (u : Int) + V ≤ H + 2 := by
    have := selected_sum_le cover (selected_of_lShape (x := (u : Int) - 1) (y := (V : Int) - 1)
      widthBelow heightBelow candidates (by omega) (by omega) (by omega) (by omega) (by omega))
    omega
  -- Distinct classes have distinct selected points, which the L-shape numbers.
  obtain ⟨sx, hsx⟩ := Classical.skolem.mp fun i => exists_selected_rep cover (px i) (py i)
  obtain ⟨sy, rep⟩ := Classical.skolem.mp hsx
  have counted : n ≤ v * W + (V - v) * u := by
    apply Classical.byContradiction
    intro more
    obtain ⟨i, j, lt, atMost, same⟩ :=
      pigeonhole (fun i => lIndex W u v (sx i).toNat (sy i).toNat) (v * W + (V - v) * u)
        fun i _ => by
          obtain ⟨xLt, yLt, outside⟩ := inShape _ _ (rep i).1
          have := (rep i).1.1
          have := (rep i).1.2.1
          exact lIndex_lt vLe (by omega) (by omega) (by omega)
    obtain ⟨xLt, yLt, outside⟩ := inShape _ _ (rep i).1
    obtain ⟨xLt', yLt', outside'⟩ := inShape _ _ (rep j).1
    have := (rep i).1.1
    have := (rep i).1.2.1
    have := (rep j).1.1
    have := (rep j).1.2.1
    have eq := lIndex_injective ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ same
    have sxEq : sx i = sx j := by omega
    have syEq : sy i = sy j := by omega
    apply incongruent i j lt (by omega)
    have ci := (rep i).2
    rw [sxEq, syEq] at ci
    exact ci.trans (rep j).2.symm
  have area : 3 * ((W : Int) * v + u * V - u * v) ≤ (H + 2) * (H + 2) :=
    lShape_area_le (by omega) (by omega) lowerArm leftArm
  have countedInt : (n : Int) ≤ ((v * W + (V - v) * u : Nat) : Int) := Int.ofNat_le.mpr counted
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub vLe] at countedInt
  have expand : (v : Int) * W + (V - v) * u = W * v + u * V - u * v := by grind
  omega

end PlaneLattice

/-! ## Sharpness -/

/-- The index-three subgroup `a + 2 b ≡ 0 (mod 3)`. -/
def mod3Lattice : PlaneLattice where
  Mem a b := (a + 2 * b) % 3 = 0
  zero_mem := by omega
  add_mem := by intro a b c d h h'; omega
  neg_mem := by intro a b h; omega

/-- The points `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def unitTriangleX (i : Nat) : Int := if i = 1 then 1 else 0
def unitTriangleY (i : Nat) : Int := if i = 2 then 1 else 0

/-- `+ 2` cannot be dropped: the unit triangle `H = 1` meets all three classes
of `mod3Lattice`, and `3 · 3 = (1 + 2)²`. -/
theorem cyclic_triangle_sharp :
    mod3Lattice.TriangleCovers 1 ∧
    (∀ i j, i < j → j < 3 →
      ¬ mod3Lattice.Congr (unitTriangleX i) (unitTriangleY i) (unitTriangleX j) (unitTriangleY j)) ∧
    3 * (3 : Int) = (1 + 2) * (1 + 2) := by
  refine ⟨fun x y => ?_, fun i j lt atMost => ?_, by decide⟩
  · have : (x + 2 * y) % 3 = 0 ∨ (x + 2 * y) % 3 = 1 ∨ (x + 2 * y) % 3 = 2 := by omega
    rcases this with r | r | r
    · exact ⟨0, 0, by omega, by omega, by omega, show (x - 0 + 2 * (y - 0)) % 3 = 0 by omega⟩
    · exact ⟨1, 0, by omega, by omega, by omega, show (x - 1 + 2 * (y - 0)) % 3 = 0 by omega⟩
    · exact ⟨0, 1, by omega, by omega, by omega, show (x - 0 + 2 * (y - 1)) % 3 = 0 by omega⟩
  · have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PlaneLattice.Congr, mod3Lattice, unitTriangleX, unitTriangleY]

end Erdos336
end

-- Erdos336Real.TriangleReal
section

/-!
# The triangle covering bound for the real lattice of the upper-bound note

`docs/upper-bound.md` §1 rescales by `1/w` and uses the lattice generated by
`(1, -γ/w)` and `(0, d/w)`, whose points are `(m, -m g + j D)` with `g = γ/w`
and `D = d/w`. Its translates of `R = {0 ≤ x ≤ r + 1, 0 ≤ y ≤ x + 1}` cover the
plane, and §2 needs `3 D ≤ (r + 2)²`.

We prove it without fundamental domains or measure theory, from the integer
theorem `PlaneLattice.three_mul_le_of_triangleCovers`:

1. `RealTriangleCovers.perturb`: moving `g` and `D` by at most `δ` keeps a
   triangle cover after enlarging the triangle by `O(δ)`. Reduce the point to
   the box `[0, 1) × [0, D')` first, so the lattice vector the old cover uses
   has bounded coefficients.
2. `RealTriangleCovers.rational_bound`: with `g = p/N` and `D = q/N`, scaling
   by `N` gives a subgroup of `ℤ²` covered by the integer triangle of side
   `⌊N H⌋`, with `N q` incongruent points. So `3 N q ≤ (N H + 2)²`.
3. `RealTriangleCovers.three_mul_le`: rounding `N g` and `N D` gives
   `3 N² D ≤ (N H + c)²` for every `N ≥ 1`, with `c` independent of `N`;
   letting `N` grow gives `3 D ≤ H²`.

`three_mul_le_of_regionCover` then reflects `R` onto the triangle of side `r + 2`.
-/

namespace Erdos336

/-- Translates of `T_H = {x, y ≥ 0, x + y ≤ H}` by the lattice of points
`(m, -m g + j D)` cover the plane. -/
def RealTriangleCovers (g D H : ℝ) : Prop :=
  ∀ x y : ℝ, ∃ m j : ℤ, 0 ≤ x - m ∧ 0 ≤ y - (-(m : ℝ) * g + j * D) ∧
    (x - m) + (y - (-(m : ℝ) * g + j * D)) ≤ H

namespace RealTriangleCovers

theorem height_nonneg {g D H : ℝ} (cover : RealTriangleCovers g D H) : 0 ≤ H := by
  obtain ⟨m, j, first, second, sum⟩ := cover 0 0
  linarith

/-- Moving the lattice parameters by at most `δ` costs `2 K δ` in the side of the
triangle, where `K` bounds the coefficients the old cover needs for points of
the box `[0, 1) × [0, D')`. -/
theorem perturb {g D H g' D' δ : ℝ} (cover : RealTriangleCovers g D H)
    (pos : 0 < D) (pos' : 0 < D') (near : D' ≤ D + 1)
    (gClose : |g' - g| ≤ δ) (dClose : |D' - D| ≤ δ) :
    RealTriangleCovers g' D' (H + 2 * (H + 1 + (D + 1 + (H + 1) * |g| + H) / D) * δ) := by
  obtain ⟨K, hK⟩ : ∃ K, K = H + 1 + (D + 1 + (H + 1) * |g| + H) / D := ⟨_, rfl⟩
  rw [← hK]
  have Hnonneg := cover.height_nonneg
  intro x y
  -- Reduce `(x, y - K δ)` to the box `[0, 1) × [0, D')` with the new lattice.
  obtain ⟨m₀, x₀nonneg, x₀lt⟩ : ∃ m₀ : ℤ, 0 ≤ x - m₀ ∧ x - m₀ < 1 :=
    ⟨⌊x⌋, sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  obtain ⟨j₀, y₀nonneg, y₀lt⟩ : ∃ j₀ : ℤ,
      0 ≤ (y - K * δ) - (-(m₀ : ℝ) * g' + j₀ * D') ∧
      (y - K * δ) - (-(m₀ : ℝ) * g' + j₀ * D') < D' := by
    refine ⟨⌊(y - K * δ + m₀ * g') / D'⌋, ?_, ?_⟩
    · have below := Int.floor_le ((y - K * δ + m₀ * g') / D')
      rw [le_div_iff₀ pos'] at below
      linarith
    · have above := Int.lt_floor_add_one ((y - K * δ + m₀ * g') / D')
      rw [div_lt_iff₀ pos'] at above
      linarith
  obtain ⟨m, j, tx, ty, sum⟩ := cover (x - m₀) ((y - K * δ) - (-(m₀ : ℝ) * g' + j₀ * D'))
  -- The old cover's coefficients are bounded.
  have mBound : |(m : ℝ)| ≤ H + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have mgBound : |(m : ℝ) * g| ≤ (H + 1) * |g| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right mBound (abs_nonneg g)
  have jDBound : |(j : ℝ) * D| ≤ D + 1 + (H + 1) * |g| + H :=
    abs_le.mpr ⟨by linarith [neg_abs_le ((m : ℝ) * g)], by linarith [le_abs_self ((m : ℝ) * g)]⟩
  rw [abs_mul, abs_of_pos pos] at jDBound
  have jBound : |(j : ℝ)| ≤ (D + 1 + (H + 1) * |g| + H) / D := (le_div_iff₀ pos).mpr jDBound
  have first : |(m : ℝ) * (g' - g)| ≤ (H + 1) * δ := by
    rw [abs_mul]
    exact mul_le_mul mBound gClose (abs_nonneg _) (by linarith)
  have second : |(j : ℝ) * (D' - D)| ≤ (D + 1 + (H + 1) * |g| + H) / D * δ := by
    rw [abs_mul]
    exact mul_le_mul jBound dClose (abs_nonneg _) (le_trans (abs_nonneg _) jBound)
  -- So swapping in the new lattice moves the point by at most `K δ` vertically.
  have shiftLow : -(K * δ) ≤ (m : ℝ) * (g' - g) - j * (D' - D) := by
    rw [hK]
    linarith [neg_abs_le ((m : ℝ) * (g' - g)), le_abs_self ((j : ℝ) * (D' - D))]
  have shiftHigh : (m : ℝ) * (g' - g) - j * (D' - D) ≤ K * δ := by
    rw [hK]
    linarith [le_abs_self ((m : ℝ) * (g' - g)), neg_abs_le ((j : ℝ) * (D' - D))]
  refine ⟨m₀ + m, j₀ + j, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Scaled by `N`, the lattice with `g = p/N` and `D = q/N` is a subgroup of `ℤ²`. -/
def scaledLattice (N : ℕ) (p q : ℤ) : PlaneLattice where
  Mem a b := ∃ m j : ℤ, a = N * m ∧ b = -m * p + j * q
  zero_mem := ⟨0, 0, by simp, by simp⟩
  add_mem := by
    rintro a b c d ⟨m, j, rfl, rfl⟩ ⟨m', j', rfl, rfl⟩
    exact ⟨m + m', j + j', by ring, by ring⟩
  neg_mem := by
    rintro a b ⟨m, j, rfl, rfl⟩
    exact ⟨-m, -j, by ring, by ring⟩

/-- The `N q` points `(i mod N, i / N)` are pairwise incongruent modulo the scaled
lattice: a lattice vector with first coordinate in `(-N, N)` is vertical, and a
vertical one with second coordinate in `(-q, q)` is zero. -/
theorem scaledLattice_incongruent {N : ℕ} {p q : ℤ} (Npos : 0 < N) :
    ∀ i k, i < k → k < N * q.toNat →
      ¬ (scaledLattice N p q).Congr ((i % N : ℕ) : ℤ) ((i / N : ℕ) : ℤ)
        ((k % N : ℕ) : ℤ) ((k / N : ℕ) : ℤ) := by
  rintro i k lt atMost ⟨m, j, first, second⟩
  have iMod := Nat.mod_lt i Npos
  have kMod := Nat.mod_lt k Npos
  have iDiv : i / N < q.toNat := Nat.div_lt_of_lt_mul (lt.trans atMost)
  have kDiv : k / N < q.toNat := Nat.div_lt_of_lt_mul atMost
  have iSplit := Nat.div_add_mod i N
  have kSplit := Nat.div_add_mod k N
  generalize i % N = iLow at *
  generalize i / N = iHigh at *
  generalize k % N = kLow at *
  generalize k / N = kHigh at *
  have Nint : (0 : ℤ) < N := by exact_mod_cast Npos
  have mZero : m = 0 := by
    rcases lt_trichotomy m 0 with neg | zero | positive
    · have : (N : ℤ) * m ≤ -N := by nlinarith
      omega
    · exact zero
    · have : (N : ℤ) ≤ N * m := by nlinarith
      omega
  subst mZero
  simp only [neg_zero, zero_mul, zero_add] at second
  have qpos : 0 < q := by omega
  have jZero : j = 0 := by
    rcases lt_trichotomy j 0 with neg | zero | positive
    · have : j * q ≤ -q := by nlinarith
      omega
    · exact zero
    · have : q ≤ j * q := by nlinarith
      omega
  subst jZero
  have sameHigh : iHigh = kHigh := by omega
  have sameLow : iLow = kLow := by omega
  subst sameHigh sameLow
  omega

/-- **Rational lattices.** If `g = p/N` and `D = q/N`, the integer theorem applied
to the scaled lattice gives `3 N q ≤ (N H + 2)²`. -/
theorem rational_bound {N : ℕ} {p q : ℤ} {H : ℝ} (Npos : 0 < N) (qpos : 0 < q)
    (cover : RealTriangleCovers ((p : ℝ) / N) ((q : ℝ) / N) H) :
    3 * ((N : ℝ) * q) ≤ (N * H + 2) ^ 2 := by
  have Hnonneg := cover.height_nonneg
  have Nreal : (0 : ℝ) < N := by exact_mod_cast Npos
  have intCover : (scaledLattice N p q).TriangleCovers ⌊(N : ℝ) * H⌋ := by
    intro X Y
    obtain ⟨m, j, tx, ty, sum⟩ := cover (X / N) (Y / N)
    have xScale : (((X - N * m : ℤ)) : ℝ) = N * (X / N - m) := by
      push_cast
      field_simp
    have yScale : (((Y - (-m * p + j * q) : ℤ)) : ℝ) =
        N * (Y / N - (-(m : ℝ) * (p / N) + j * (q / N))) := by
      push_cast
      field_simp
    refine ⟨X - N * m, Y - (-m * p + j * q), ?_, ?_, ?_, ⟨m, j, by ring, by ring⟩⟩
    · have : (0 : ℝ) ≤ ((X - N * m : ℤ) : ℝ) := by
        rw [xScale]
        exact mul_nonneg Nreal.le tx
      exact_mod_cast this
    · have : (0 : ℝ) ≤ ((Y - (-m * p + j * q) : ℤ) : ℝ) := by
        rw [yScale]
        exact mul_nonneg Nreal.le ty
      exact_mod_cast this
    · apply Int.le_floor.mpr
      push_cast at xScale yScale ⊢
      rw [xScale, yScale, ← mul_add]
      exact mul_le_mul_of_nonneg_left sum Nreal.le
  have count := PlaneLattice.three_mul_le_of_triangleCovers intCover
    (n := N * q.toNat) (fun i => ((i % N : ℕ) : ℤ)) (fun i => ((i / N : ℕ) : ℤ))
    (scaledLattice_incongruent Npos)
  have countReal := (Int.cast_le (R := ℝ)).mpr count
  push_cast [Int.toNat_of_nonneg qpos.le] at countReal
  have floorLow : (0 : ℝ) ≤ ⌊(N : ℝ) * H⌋ := by
    exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg Nreal.le Hnonneg)
  have floorHigh : (⌊(N : ℝ) * H⌋ : ℝ) ≤ N * H := Int.floor_le _
  nlinarith

/-- **Triangle covering bound for the real lattice.** If translates of
`T_H` by the points `(m, -m g + j D)` cover the plane, then `3 D ≤ H²`. -/
theorem three_mul_le {g D H : ℝ} (cover : RealTriangleCovers g D H) (pos : 0 < D) :
    3 * D ≤ H ^ 2 := by
  have Hnonneg := cover.height_nonneg
  obtain ⟨K, hK⟩ : ∃ K, K = H + 1 + (D + 1 + (H + 1) * |g| + H) / D := ⟨_, rfl⟩
  have Knonneg : 0 ≤ K := by
    have : 0 ≤ (H + 1) * |g| := mul_nonneg (by linarith) (abs_nonneg g)
    rw [hK]
    have := div_nonneg (by linarith : 0 ≤ D + 1 + (H + 1) * |g| + H) pos.le
    linarith
  -- For every `N ≥ 1`, rounding `N g` and `N D` gives `3 N² D ≤ (N H + 2 K + 2)²`.
  have scaled : ∀ N : ℕ, 0 < N → 3 * ((N : ℝ) ^ 2 * D) ≤ (N * H + (2 * K + 2)) ^ 2 := by
    intro N Npos
    have Nreal : (0 : ℝ) < N := by exact_mod_cast Npos
    have qpos : 0 < ⌈(N : ℝ) * D⌉ := Int.ceil_pos.mpr (mul_pos Nreal pos)
    have qLow := Int.le_ceil ((N : ℝ) * D)
    have qHigh := Int.ceil_lt_add_one ((N : ℝ) * D)
    have pLow := Int.floor_le ((N : ℝ) * g)
    have pHigh := Int.lt_floor_add_one ((N : ℝ) * g)
    have dDiff : (⌈(N : ℝ) * D⌉ : ℝ) / N - D = ((⌈(N : ℝ) * D⌉ : ℝ) - N * D) / N := by
      field_simp
    have gDiff : (⌊(N : ℝ) * g⌋ : ℝ) / N - g = ((⌊(N : ℝ) * g⌋ : ℝ) - N * g) / N := by
      field_simp
    have dClose : |(⌈(N : ℝ) * D⌉ : ℝ) / N - D| ≤ 1 / N := by
      rw [dDiff, abs_div, abs_of_pos Nreal]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) Nreal.le
    have gClose : |(⌊(N : ℝ) * g⌋ : ℝ) / N - g| ≤ 1 / N := by
      rw [gDiff, abs_div, abs_of_pos Nreal]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) Nreal.le
    have oneOver : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one Nreal]
      exact_mod_cast Npos
    have dPos : 0 < (⌈(N : ℝ) * D⌉ : ℝ) / N := div_pos (by exact_mod_cast qpos) Nreal
    have near : (⌈(N : ℝ) * D⌉ : ℝ) / N ≤ D + 1 := by
      linarith [le_abs_self ((⌈(N : ℝ) * D⌉ : ℝ) / N - D)]
    have moved := perturb cover pos dPos near gClose dClose
    rw [← hK] at moved
    have bound := rational_bound Npos qpos moved
    have simplify : (N : ℝ) * (H + 2 * K * (1 / N)) + 2 = N * H + (2 * K + 2) := by
      field_simp
      ring
    rw [simplify] at bound
    nlinarith
  -- Letting `N` grow removes the additive constant.
  by_contra notBelow
  have above := not_le.mp notBelow
  obtain ⟨N, large⟩ := exists_nat_gt ((2 * H * (2 * K + 2) + (2 * K + 2) ^ 2) / (3 * D - H ^ 2))
  have gap : 0 < 3 * D - H ^ 2 := by linarith
  have numerator : 0 ≤ 2 * H * (2 * K + 2) + (2 * K + 2) ^ 2 := by positivity
  have Nreal : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg numerator gap.le) large
  have Npos : 0 < N := by exact_mod_cast Nreal
  have Nge : (1 : ℝ) ≤ N := by exact_mod_cast Npos
  rw [div_lt_iff₀ gap] at large
  have := scaled N Npos
  nlinarith [mul_lt_mul_of_pos_left large Nreal]

end RealTriangleCovers

/-- **The form used in `docs/upper-bound.md` §1.** If translates of
`R = {0 ≤ x ≤ r + 1, 0 ≤ y ≤ x + 1}` by the points `(m, -m g + j D)` cover the
plane, then `3 D ≤ (r + 2)²`. The reflection `x ↦ r + 1 - x` maps `R` into
the triangle of side `r + 2` and the lattice to the one with parameter `-g`. -/
theorem three_mul_le_of_regionCover {g D r : ℝ} (pos : 0 < D)
    (cover : ∀ x y : ℝ, ∃ m j : ℤ, 0 ≤ x - m ∧ x - m ≤ r + 1 ∧
      0 ≤ y - (-(m : ℝ) * g + j * D) ∧ y - (-(m : ℝ) * g + j * D) ≤ (x - m) + 1) :
    3 * D ≤ (r + 2) ^ 2 := by
  refine RealTriangleCovers.three_mul_le (g := -g) (fun x y => ?_) pos
  obtain ⟨m, j, left, right, low, high⟩ := cover (r + 1 - x) y
  refine ⟨-m, j, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

/-- With the note's names: the lattice generated by `(1, -γ/w)` and `(0, d/w)`
covering the plane with translates of `R` forces `3 d / w ≤ (r + 2)²`. -/
theorem three_mul_div_le_of_regionCover {γ d w r : ℝ} (dpos : 0 < d) (wpos : 0 < w)
    (cover : ∀ x y : ℝ, ∃ m j : ℤ, 0 ≤ x - m ∧ x - m ≤ r + 1 ∧
      0 ≤ y - (m * (-γ / w) + j * (d / w)) ∧ y - (m * (-γ / w) + j * (d / w)) ≤ (x - m) + 1) :
    3 * (d / w) ≤ (r + 2) ^ 2 := by
  refine three_mul_le_of_regionCover (g := γ / w) (div_pos dpos wpos) (fun x y => ?_)
  obtain ⟨m, j, left, right, low, high⟩ := cover x y
  have same : (m : ℝ) * (-γ / w) = -(m : ℝ) * (γ / w) := by ring
  rw [same] at low high
  exact ⟨m, j, left, right, low, high⟩

end Erdos336
end

-- Erdos336Real.RegionCover
section

/-!
# From a circle cover to the plane cover of §1

`docs/upper-bound.md` §1 shows that the intervals `iγ + [0, (i+1)w]`,
`0 ≤ i ≤ r`, cover the circle `ℝ/dℤ`. It then rescales by `1/w`: the lattice
generated by `(1, -γ/w)` and `(0, d/w)` has translates of
`R = {0 ≤ x ≤ r + 1, 0 ≤ y ≤ x + 1}` covering the plane.

For a point `(x₀, y₀)`, put `m = ⌊x₀⌋` and cover `w y₀ + m γ` by some interval
`i`, shifted by `j d`. The lattice point with coefficients `m - i` and `j`
leaves the remainder `(x₀ - m + i, y₀ + (m - i) γ/w - j d/w)`, whose first
coordinate lies in `[i, i + 1)` and whose second lies in `[0, i + 1]`. So it
lies in `R`, and `three_mul_div_le_of_regionCover` gives `3 d / w ≤ (r + 2)²`.
-/

namespace Erdos336

/-- The intervals `iγ + [0, (i+1)w]` for `i ≤ r` cover the circle `ℝ/dℤ`. -/
def CircleCovers (r : ℕ) (γ d w : ℝ) : Prop :=
  ∀ Y : ℝ, ∃ i : ℕ, i ≤ r ∧ ∃ j : ℤ, i * γ ≤ Y - j * d ∧ Y - j * d ≤ i * γ + (i + 1) * w

/-- **Circle to plane.** A circle cover gives the plane cover by translates of
`R` that §1 feeds to the triangle bound. -/
theorem CircleCovers.regionCover {r : ℕ} {γ d w : ℝ} (cover : CircleCovers r γ d w)
    (wpos : 0 < w) (x₀ y₀ : ℝ) :
    ∃ m j : ℤ, 0 ≤ x₀ - m ∧ x₀ - m ≤ r + 1 ∧
      0 ≤ y₀ - (m * (-γ / w) + j * (d / w)) ∧
      y₀ - (m * (-γ / w) + j * (d / w)) ≤ (x₀ - m) + 1 := by
  obtain ⟨i, atMost, j, low, high⟩ := cover (w * y₀ + ⌊x₀⌋ * γ)
  have floorLow := Int.floor_le x₀
  have floorHigh := Int.lt_floor_add_one x₀
  have iReal : (i : ℝ) ≤ r := by exact_mod_cast atMost
  -- The second coordinate of the remainder, multiplied by `w`.
  have scaled : w * (y₀ - ((⌊x₀⌋ - i : ℤ) * (-γ / w) + j * (d / w))) =
      (w * y₀ + ⌊x₀⌋ * γ - j * d) - i * γ := by
    push_cast
    field_simp
    ring
  have yLow : 0 ≤ y₀ - ((⌊x₀⌋ - i : ℤ) * (-γ / w) + j * (d / w)) := by
    have : 0 ≤ w * (y₀ - ((⌊x₀⌋ - i : ℤ) * (-γ / w) + j * (d / w))) := by
      rw [scaled]
      linarith
    exact nonneg_of_mul_nonneg_right (by linarith) wpos
  have yHigh : y₀ - ((⌊x₀⌋ - i : ℤ) * (-γ / w) + j * (d / w)) ≤ i + 1 := by
    have : w * (y₀ - ((⌊x₀⌋ - i : ℤ) * (-γ / w) + j * (d / w))) ≤ w * (i + 1) := by
      rw [scaled]
      linarith
    exact le_of_mul_le_mul_left this wpos
  refine ⟨⌊x₀⌋ - i, j, ?_, ?_, yLow, ?_⟩ <;> push_cast at yHigh ⊢ <;> linarith

/-- **§1's covering bound from a circle cover:** `3 d / w ≤ (r + 2)²`. -/
theorem CircleCovers.three_mul_div_le {r : ℕ} {γ d w : ℝ} (cover : CircleCovers r γ d w)
    (dpos : 0 < d) (wpos : 0 < w) : 3 * (d / w) ≤ ((r : ℝ) + 2) ^ 2 :=
  three_mul_div_le_of_regionCover dpos wpos (cover.regionCover wpos)

end Erdos336
end

-- Erdos336Real.RegionPhase
section

/-!
# From the phases of large integers to the circle cover

In `docs/upper-bound.md` §1, the weak cover puts the phase `Nβ mod d` of every
large `N` in some interval `iγ + [0, iw]` with `i ≤ r`. The note then covers
the whole circle by the enlarged intervals `iγ + [0, (i+1)w]`, splitting into
a dense irrational orbit and a rational grid.

We use a single step instead of that case split. The lifted difference
`s = y_v - y_u` satisfies `s = tβ + j₀d` with `t = v - u`, and `0 < s ≤ w`. So
moving `N` to `N + t` moves the phase forward by `s`. From a large enough start,
the phases `N₁β + ks` for `0 ≤ k ≤ ⌈d/s⌉` meet every arc of length `w`
of the circle, and every such `N₁ + kt` is still large. A point `Y` of the circle lies
within `w` after the phase of some large `N`, and that phase lies in
`iγ + [0, iw]`, so `Y` lies in `iγ + [0, (i+1)w]`. This never uses
irrationality, and `t` may have either sign.
-/

namespace Erdos336

/-- The phase `Nβ mod d` of every integer `N ≥ N₀` lies in some `iγ + [0, iw]`
with `i ≤ r`. -/
def PhaseCovers (r : ℕ) (β γ d w : ℝ) (N₀ : ℤ) : Prop :=
  ∀ N : ℤ, N₀ ≤ N → ∃ i : ℕ, i ≤ r ∧ ∃ j : ℤ, i * γ ≤ N * β - j * d ∧ N * β - j * d ≤ i * γ + i * w

/-- Multiples of `s > 0` meet every interval `[a, a + s)` with `0 ≤ a < d`, using a
multiplier at most `⌈d/s⌉`. -/
theorem exists_multiple_near {a d s : ℝ} (spos : 0 < s) (aNonneg : 0 ≤ a) (aLt : a < d) :
    ∃ k : ℕ, a ≤ k * s ∧ k * s < a + s ∧ k ≤ ⌈d / s⌉.toNat := by
  have ceilNonneg : 0 ≤ ⌈a / s⌉ := Int.ceil_nonneg (div_nonneg aNonneg spos.le)
  have cast : ((⌈a / s⌉.toNat : ℕ) : ℝ) = (⌈a / s⌉ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ceilNonneg]
  refine ⟨⌈a / s⌉.toNat, ?_, ?_, ?_⟩
  · rw [cast, ← div_le_iff₀ spos]
    exact Int.le_ceil _
  · rw [cast]
    have below : (⌈a / s⌉ : ℝ) - 1 < a / s := by linarith [Int.ceil_lt_add_one (a / s)]
    rw [lt_div_iff₀ spos] at below
    linarith
  · exact Int.toNat_le_toNat (Int.ceil_mono (div_le_div_of_nonneg_right aLt.le spos.le))

/-- **Phases to circle.** A phase cover of the large integers and a step
`s = tβ + j₀d` with `0 < s ≤ w` give the circle cover by the enlarged
intervals. -/
theorem PhaseCovers.circleCovers {r : ℕ} {β γ d w s : ℝ} {N₀ t j₀ : ℤ}
    (phase : PhaseCovers r β γ d w N₀) (dpos : 0 < d) (spos : 0 < s) (sLe : s ≤ w)
    (step : s = t * β + j₀ * d) : CircleCovers r γ d w := by
  intro Y
  -- Start far enough out that `⌈d/s⌉` steps of `t` stay above `N₀`.
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈d / s⌉.toNat := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℤ, N₁ = N₀ + |t| * K := ⟨_, rfl⟩
  -- Reduce the target `Y - w - N₁β` into `[0, d)`.
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = ⌊(Y - w - N₁ * β) / d⌋ := ⟨_, rfl⟩
  have reducedLow : 0 ≤ Y - w - N₁ * β - J * d := by
    have := Int.floor_le ((Y - w - N₁ * β) / d)
    rw [← hJ, le_div_iff₀ dpos] at this
    linarith
  have reducedHigh : Y - w - N₁ * β - J * d < d := by
    have := Int.lt_floor_add_one ((Y - w - N₁ * β) / d)
    rw [← hJ, div_lt_iff₀ dpos] at this
    linarith
  obtain ⟨k, kLow, kHigh, kLe⟩ := exists_multiple_near spos reducedLow reducedHigh
  rw [← hK] at kLe
  -- `N = N₁ + k t` is large and its phase is `N₁ β + k s` modulo `d`.
  have large : N₀ ≤ N₁ + k * t := by
    have more : |t| * (k : ℤ) ≤ |t| * K := mul_le_mul_of_nonneg_left (by exact_mod_cast kLe) (abs_nonneg t)
    have back : -(|t| * (k : ℤ)) ≤ k * t := by
      have := neg_abs_le t
      nlinarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
    omega
  obtain ⟨i, atMost, j, low, high⟩ := phase (N₁ + k * t) large
  have phaseShift : ((N₁ + k * t : ℤ) : ℝ) * β = N₁ * β + k * s - (k * j₀ : ℤ) * d := by
    rw [step]
    push_cast
    ring
  refine ⟨i, atMost, J + k * j₀ + j, ?_, ?_⟩ <;> push_cast at phaseShift low high ⊢ <;> linarith

end Erdos336
end

-- Erdos336Real.RegionBasis
section

/-!
# The covering bound for a basis with lifted phases

This module starts from the basis itself. Let `A` have order at most `r`. Each
`a ∈ A` gets a real lift `y a` in the arc `[γ_A, γ_A + w]`, with
`y a = aβ + c + j d` for some integer `j`. In `docs/upper-bound.md` §1, `β` and
`d` describe the lattice `{(n, nβ + jd)}` generated by the lifts, and
`c = y_u - uβ`. A sum of `i` members of `A` equal to `N` then has lifted sum
`Nβ + ic` modulo `d`, inside `i[γ_A, γ_A + w]`. So the phases of large `N`
are covered (`OrderAtMost.phaseCovers`). Two members with different lifts give the step
`s = y_v - y_u`, and `RegionPhase` and `RegionCover` finish:

  `3 d / w ≤ (r + 2)²`  (`OrderAtMost.three_mul_div_le`).

With `d = 1`, `β = θ` and `c = 0`, this says a character `θ` that maps `A` into an arc
with two distinct lifts has arc width at least `3/(r + 2)²`
(`OrderAtMost.three_div_le_of_thinCharacter`).

The theorem holds for every `β`, `c` and `d > 0` satisfying the lift equation. §1
needs the largest such `d`, the generator of the lattice's vertical kernel,
because it compares `d / w` with the exact order. Constructing that lattice
from the lifts is not formalized here.
-/

namespace Erdos336

variable {A : BasisSet} {r : ℕ} {y : ℕ → ℝ} {β c d γA w : ℝ}

/-- The lifted sum of a list of members is `(sum) β + (length) c` modulo `d`,
and lies in `length · [γ_A, γ_A + w]`. -/
theorem liftedSum {xs : List ℕ} (members : ∀ x ∈ xs, A x)
    (lift : ∀ a, A a → ∃ j : ℤ, y a = a * β + c + j * d)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) :
    ∃ J : ℤ, (xs.map y).sum = (xs.sum : ℝ) * β + xs.length * c + J * d ∧
      xs.length * γA ≤ (xs.map y).sum ∧ (xs.map y).sum ≤ xs.length * (γA + w) := by
  induction xs with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨J, sum, low, high⟩ := ih fun x hx => members x (List.mem_cons_of_mem a hx)
    have member := members a List.mem_cons_self
    obtain ⟨j, hj⟩ := lift a member
    obtain ⟨aLow, aHigh⟩ := arc a member
    refine ⟨j + J, ?_, ?_, ?_⟩ <;> simp only [List.map_cons, List.sum_cons, List.length_cons] <;>
      push_cast at sum ⊢ <;> linarith

/-- The weak cover puts the phase of every large `N` in `i(γ_A - c) + [0, iw]`. -/
theorem OrderAtMost.phaseCovers (order : OrderAtMost A r)
    (lift : ∀ a, A a → ∃ j : ℤ, y a = a * β + c + j * d)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) :
    ∃ N₀ : ℤ, PhaseCovers r β (γA - c) d w N₀ := by
  obtain ⟨N₀, cover⟩ := order
  refine ⟨N₀, fun N large => ?_⟩
  obtain ⟨k, atMost, xs, length, sum, members⟩ := cover N.toNat (by omega)
  obtain ⟨J, lifted, low, high⟩ := liftedSum members lift arc
  have Ncast : ((xs.sum : ℕ) : ℝ) = (N : ℝ) := by
    rw [sum, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [Ncast, length] at lifted
  rw [length] at low high
  refine ⟨k, atMost, -J, ?_, ?_⟩ <;> push_cast <;> linarith

/-- **Covering bound from the basis.** Lifts `y a = aβ + c + j d` in an arc of
width `w`, with two members whose lifts differ, give `3 d / w ≤ (r + 2)²`. -/
theorem OrderAtMost.three_mul_div_le (order : OrderAtMost A r) (dpos : 0 < d)
    (lift : ∀ a, A a → ∃ j : ℤ, y a = a * β + c + j * d)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w)
    {u v : ℕ} (hu : A u) (hv : A v) (differ : y u < y v) :
    3 * (d / w) ≤ ((r : ℝ) + 2) ^ 2 := by
  obtain ⟨N₀, phase⟩ := order.phaseCovers lift arc
  obtain ⟨ju, hju⟩ := lift u hu
  obtain ⟨jv, hjv⟩ := lift v hv
  have sLe : y v - y u ≤ w := by linarith [(arc u hu).1, (arc v hv).2]
  have step : y v - y u = ((v : ℤ) - u : ℤ) * β + (jv - ju : ℤ) * d := by
    push_cast
    rw [hju, hjv]
    ring
  have circle := phase.circleCovers dpos (by linarith) sLe step
  exact circle.three_mul_div_le dpos (by linarith)

/-- **Thin characters are not too thin.** If `θ` maps a basis of order at most `r`
into an arc of width `w`, through lifts `y a ≡ θ a (mod 1)` that are not all
equal, then `3 / w ≤ (r + 2)²`. -/
theorem OrderAtMost.three_div_le_of_thinCharacter (order : OrderAtMost A r) {θ : ℝ}
    (lift : ∀ a, A a → ∃ j : ℤ, y a = a * θ + j)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w)
    {u v : ℕ} (hu : A u) (hv : A v) (differ : y u < y v) :
    3 / w ≤ ((r : ℝ) + 2) ^ 2 := by
  have bound := order.three_mul_div_le (β := θ) (c := 0) (d := 1) one_pos
    (fun a member => by
      obtain ⟨j, hj⟩ := lift a member
      exact ⟨j, by rw [hj]; ring⟩)
    arc hu hv differ
  rwa [mul_one_div] at bound

end Erdos336
end

-- Erdos336Real.RegionLattice
section

/-!
# Subgroups of `ℤ × ℝ` with an integral vertical kernel

`docs/upper-bound.md` §1 lets `L ⊆ ℤ × ℝ` be the group generated by the lifts
of a basis. It projects onto `ℤ`, and its vertical kernel `{z : (0, z) ∈ L}`
is a nonzero subgroup of `ℤ`. So

  `L = {(n, nβ + jd) : n, j ∈ ℤ}`  for some `β` and an integer `d ≥ 1`.

`Generated S` is the subgroup generated by `S`, written as an inductive
predicate on pairs. `Generated.exists_structure` proves the displayed form:
`(1, β) ∈ L` gives the projection, and `d` is the least positive kernel element.
Division with remainder shows every kernel element is a multiple of `d`.
-/

namespace Erdos336

/-- The subgroup of `ℤ × ℝ` generated by the pairs satisfying `S`. -/
inductive Generated (S : ℤ → ℝ → Prop) : ℤ → ℝ → Prop
  | of {n z} : S n z → Generated S n z
  | zero : Generated S 0 0
  | add {n z n' z'} : Generated S n z → Generated S n' z' → Generated S (n + n') (z + z')
  | neg {n z} : Generated S n z → Generated S (-n) (-z)

namespace Generated

variable {S : ℤ → ℝ → Prop} {n n' : ℤ} {z z' β : ℝ}

theorem of_eq (g : Generated S n z) (first : n = n') (second : z = z') : Generated S n' z' :=
  first ▸ second ▸ g

theorem sub (g : Generated S n z) (g' : Generated S n' z') : Generated S (n - n') (z - z') :=
  (g.add g'.neg).of_eq (by ring) (by ring)

theorem nat_mul (g : Generated S n z) : ∀ m : ℕ, Generated S (m * n) (m * z)
  | 0 => zero.of_eq (by simp) (by simp)
  | m + 1 => ((g.nat_mul m).add g).of_eq (by push_cast; ring) (by push_cast; ring)

theorem int_mul (g : Generated S n z) (m : ℤ) : Generated S (m * n) (m * z) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact (g.nat_mul k).of_eq (by simp) (by simp)
  · exact (g.nat_mul k).neg.of_eq (by ring) (by push_cast; ring)

/-- A nonzero integral kernel element gives a positive one. -/
theorem exists_pos_kernel {m : ℤ} (nonzero : m ≠ 0) (g : Generated S 0 m) :
    ∃ k : ℕ, 0 < k ∧ Generated S 0 k := by
  refine ⟨m.natAbs, by omega, ?_⟩
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · have flip : ((m.natAbs : ℤ)) = -m := by omega
    exact g.neg.of_eq (by simp) (by rw [← Int.cast_natCast, flip, Int.cast_neg])
  · have same : ((m.natAbs : ℤ)) = m := by omega
    exact g.of_eq rfl (by rw [← Int.cast_natCast, same])

/-- **Structure of the lattice.** If `(1, β) ∈ L`, the vertical kernel of `L` lies
in `ℤ`, and it is nonzero, then `L = {(n, nβ + jd)}` for a positive integer `d`. -/
theorem exists_structure (unit : Generated S 1 β)
    (integral : ∀ z, Generated S 0 z → ∃ m : ℤ, z = m)
    (nonzero : ∃ z, z ≠ 0 ∧ Generated S 0 z) :
    ∃ d : ℕ, 0 < d ∧ ∀ n z, Generated S n z ↔ ∃ j : ℤ, z = n * β + j * d := by
  obtain ⟨z, ne, g⟩ := nonzero
  obtain ⟨m, rfl⟩ := integral z g
  obtain ⟨k, kpos, gk⟩ := exists_pos_kernel (by exact_mod_cast ne) g
  -- `d` is the least positive kernel element.
  obtain ⟨d, ⟨dpos, gd⟩, least⟩ :=
    exists_least (P := fun k : ℕ => 0 < k ∧ Generated S 0 k) k ⟨kpos, gk⟩
  have dvd : ∀ m : ℤ, Generated S 0 m → ∃ q : ℤ, (m : ℝ) = q * d := by
    intro m gm
    have split := Int.mul_ediv_add_emod m d
    have castSplit : (m : ℝ) = (d : ℤ) * (m / d : ℤ) + (m % (d : ℤ) : ℤ) := by
      exact_mod_cast split.symm
    have remNonneg := Int.emod_nonneg m (by omega : (d : ℤ) ≠ 0)
    have remLt := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < d)
    have gRem : Generated S 0 (m % (d : ℤ) : ℤ) :=
      (gm.sub (gd.int_mul (m / d))).of_eq (by ring) (by push_cast at castSplit ⊢; linarith)
    have remZero : m % (d : ℤ) = 0 := by
      by_contra remPos
      apply least (m % (d : ℤ)).toNat (by omega)
      refine ⟨by omega, gRem.of_eq rfl ?_⟩
      have back : ((m % (d : ℤ)).toNat : ℤ) = m % (d : ℤ) := Int.toNat_of_nonneg remNonneg
      exact_mod_cast back.symm
    refine ⟨m / d, ?_⟩
    rw [castSplit, remZero]
    push_cast
    ring
  refine ⟨d, dpos, fun n z => ⟨fun gz => ?_, fun ⟨j, hz⟩ => ?_⟩⟩
  · -- Subtract `n (1, β)` to land in the kernel.
    have kernel : Generated S 0 (z - n * β) := (gz.sub (unit.int_mul n)).of_eq (by ring) rfl
    obtain ⟨m, hm⟩ := integral _ kernel
    obtain ⟨q, hq⟩ := dvd m (kernel.of_eq rfl hm)
    exact ⟨q, by linarith⟩
  · exact ((unit.int_mul n).add (gd.int_mul j)).of_eq (by ring) (by rw [hz])

end Generated

end Erdos336
end

-- Erdos336Real.RegionLift
section

/-!
# The lattice of a basis's lifts

Let `θ` map a basis `A` into an arc through lifts `y a ≡ aθ (mod 1)` in
`[γ_A, γ_A + w]`, and fix `u ∈ A`. `docs/upper-bound.md` §1 takes the group
`L ⊆ ℤ × ℝ` generated by the pairs `(a - u, y a - y u)` for `a ∈ A`
(`liftLattice`) and claims `L = {(n, nβ + jd)}` with `d` a positive integer.
We check the three hypotheses of `Generated.exists_structure`:

* **Integral kernel** (`liftLattice_integral`): every `(n, z) ∈ L` has
  `z - nθ ∈ ℤ`, because each generator does.
* **Projection onto `ℤ`** (`CoversExactly.exists_unit`): with exact order `k`,
  both `N` and `N + 1` are sums of `k` members. Subtracting their lifted sums
  puts some `(1, β)` in `L`. This replaces the note's `gcd(B) = 1`.
* **Nonzero kernel** (`CoversExactly.kernel_nonzero`): if the kernel were
  zero, every lift would be `y a - y u = (a - u)β`. Two different lifts force
  `β ≠ 0`, and lifts in an arc of width `w` then bound `A` by `u + w/|β|`.
  But `k` bounded summands cannot reach every large integer.

`OrderAtMost.three_mul_div_le_of_lifts` feeds the resulting `β` and `d` to
`OrderAtMost.three_mul_div_le`: the kernel generator `d` of the actual lattice
satisfies `3 d / w ≤ (r + 2)²`.
-/

namespace Erdos336

/-- The generators `(a - u, y a - y u)` for `a ∈ A`. -/
def liftGenerators (A : BasisSet) (y : ℕ → ℝ) (u : ℕ) (n : ℤ) (z : ℝ) : Prop :=
  ∃ a, A a ∧ n = (a : ℤ) - u ∧ z = y a - y u

/-- The group generated by the lifts of `A - u`. -/
abbrev liftLattice (A : BasisSet) (y : ℕ → ℝ) (u : ℕ) : ℤ → ℝ → Prop :=
  Generated (liftGenerators A y u)

variable {A : BasisSet} {y : ℕ → ℝ} {u v k r : ℕ} {θ γA w : ℝ}

/-- Every element `(n, z)` of the lift lattice has `z ≡ nθ (mod 1)`. -/
theorem liftLattice_integral (lift : ∀ a, A a → ∃ j : ℤ, y a = a * θ + j) (hu : A u)
    {n : ℤ} {z : ℝ} (g : liftLattice A y u n z) : ∃ j : ℤ, z = n * θ + j := by
  induction g with
  | of generator =>
    obtain ⟨a, ha, rfl, rfl⟩ := generator
    obtain ⟨ja, hja⟩ := lift a ha
    obtain ⟨ju, hju⟩ := lift u hu
    exact ⟨ja - ju, by push_cast; rw [hja, hju]; ring⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨j, rfl⟩ := ih
    obtain ⟨j', rfl⟩ := ih'
    exact ⟨j + j', by push_cast; ring⟩
  | neg _ ih =>
    obtain ⟨j, rfl⟩ := ih
    exact ⟨-j, by push_cast; ring⟩

/-- A sum of members lifts to a lattice element. -/
theorem liftLattice_listSum {xs : List ℕ} (members : ∀ x ∈ xs, A x) :
    liftLattice A y u ((xs.sum : ℤ) - xs.length * u) ((xs.map y).sum - xs.length * y u) := by
  induction xs with
  | nil => exact Generated.zero.of_eq (by simp) (by simp)
  | cons a xs ih =>
    have rest := ih fun x hx => members x (List.mem_cons_of_mem a hx)
    have first : liftLattice A y u ((a : ℤ) - u) (y a - y u) :=
      .of ⟨a, members a List.mem_cons_self, rfl, rfl⟩
    exact (first.add rest).of_eq
      (by simp only [List.sum_cons, List.length_cons]; push_cast; ring)
      (by simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; ring)

/-- **Projection onto `ℤ`.** With an exact order, `L` contains some `(1, β)`. -/
theorem CoversExactly.exists_unit {k : ℕ} (exact : CoversExactly A k) :
    ∃ β, liftLattice A y u 1 β := by
  obtain ⟨N, cover⟩ := exact
  obtain ⟨xs, length, sum, members⟩ := cover N (Nat.le_refl N)
  obtain ⟨xs', length', sum', members'⟩ := cover (N + 1) (Nat.le_succ N)
  have g := (liftLattice_listSum (y := y) (u := u) members').sub
    (liftLattice_listSum (y := y) (u := u) members)
  exact ⟨_, g.of_eq (by rw [sum, sum', length, length']; push_cast; ring) rfl⟩

/-- A list whose members are at most `M` sums to at most `length · M`. -/
theorem sum_le_length_mul {M : ℕ} : ∀ {xs : List ℕ}, (∀ x ∈ xs, x ≤ M) → xs.sum ≤ xs.length * M
  | [], _ => by simp
  | a :: xs, bound => by
    have rest := sum_le_length_mul fun x hx => bound x (List.mem_cons_of_mem a hx)
    have first := bound a List.mem_cons_self
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **Nonzero kernel.** Two members with different lifts in an arc force a
nonzero vertical element of `L`. -/
theorem CoversExactly.kernel_nonzero {k : ℕ} (exact : CoversExactly A k)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v) (differ : y u < y v)
    {β : ℝ} (unit : liftLattice A y u 1 β) :
    ∃ z, z ≠ 0 ∧ liftLattice A y u 0 z := by
  by_contra none
  have trivial : ∀ z, liftLattice A y u 0 z → z = 0 :=
    fun z g => Classical.byContradiction fun ne => none ⟨z, ne, g⟩
  -- Without a vertical element, every lift lies on the line of slope `β`.
  have along : ∀ a, A a → y a - y u = (a - u : ℝ) * β := by
    intro a ha
    have g : liftLattice A y u 0 ((y a - y u) - ((a : ℤ) - u : ℤ) * β) :=
      ((Generated.of ⟨a, ha, rfl, rfl⟩).sub (unit.int_mul ((a : ℤ) - u))).of_eq (by ring) rfl
    have := trivial _ g
    push_cast at this
    linarith
  have slope : 0 < |β| := by
    have := along v hv
    refine abs_pos.mpr fun zero => ?_
    rw [zero, mul_zero] at this
    linarith
  -- So `A` is bounded by `M`.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈(u : ℝ) + w / |β|⌉₊ := ⟨_, rfl⟩
  have bounded : ∀ a, A a → a ≤ M := by
    intro a ha
    have close : |(a - u : ℝ) * β| ≤ w := by
      rw [← along a ha]
      exact abs_le.mpr ⟨by linarith [(arc a ha).1, (arc u hu).2], by linarith [(arc a ha).2, (arc u hu).1]⟩
    rw [abs_mul] at close
    have gap : (a - u : ℝ) ≤ w / |β| :=
      (le_div_iff₀ slope).mpr (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) slope.le) close)
    have : (a : ℝ) ≤ M := by
      rw [hM]
      exact le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  -- But `k` summands at most `M` cannot reach `N + k M + 1`.
  obtain ⟨N, cover⟩ := exact
  obtain ⟨xs, length, sum, members⟩ := cover (N + k * M + 1) (by omega)
  have := sum_le_length_mul fun x hx => bounded x (members x hx)
  rw [length] at this
  omega

/-- **The lift lattice is `{(n, nβ + jd)}`** with `d` a positive integer. -/
theorem CoversExactly.liftLattice_structure {k : ℕ} (exact : CoversExactly A k)
    (lift : ∀ a, A a → ∃ j : ℤ, y a = a * θ + j)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v) (differ : y u < y v) :
    ∃ β : ℝ, ∃ d : ℕ, 0 < d ∧ ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d := by
  obtain ⟨β, unit⟩ := exact.exists_unit (y := y) (u := u)
  refine ⟨β, Generated.exists_structure unit (fun z g => ?_)
    (exact.kernel_nonzero arc hu hv differ unit)⟩
  obtain ⟨j, hj⟩ := liftLattice_integral lift hu g
  exact ⟨j, by rw [hj]; push_cast; ring⟩

/-- **§1's covering bound for the actual lift lattice.** For a basis of order at most
`r` with an exact order, a character with lifts in an arc of width `w`, not all
equal, has lift lattice `{(n, nβ + jd)}` with `d` a positive integer and
`3 d / w ≤ (r + 2)²`. -/
theorem OrderAtMost.three_mul_div_le_of_lifts {k : ℕ} (order : OrderAtMost A r)
    (exact : CoversExactly A k) (lift : ∀ a, A a → ∃ j : ℤ, y a = a * θ + j)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v) (differ : y u < y v) :
    ∃ β : ℝ, ∃ d : ℕ, 0 < d ∧
      (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) ∧
      3 * ((d : ℝ) / w) ≤ ((r : ℝ) + 2) ^ 2 := by
  obtain ⟨β, d, dpos, shape⟩ := exact.liftLattice_structure lift arc hu hv differ
  refine ⟨β, d, dpos, shape, order.three_mul_div_le (β := β) (c := y u - u * β)
    (by exact_mod_cast dpos) (fun a ha => ?_) arc hu hv differ⟩
  obtain ⟨j, hj⟩ := (shape _ _).mp (Generated.of ⟨a, ha, rfl, rfl⟩)
  refine ⟨j, ?_⟩
  push_cast at hj
  linarith

end Erdos336
end

-- Erdos336Real.RegionQuotient
section

/-!
# The quotient `Q = L / ℤp ≅ ℤ × ℤ/g` of §1

`docs/upper-bound.md` §1 writes the lift lattice as `L = {(n, nβ + jd)}` and
quotients by `p = (t, s)`, where `t = v - u` and `s = tβ + j₀d`. In the
coordinates `(n, j)` of `L`, `p` is `(t, j₀)`, so `Q ≅ ℤ² / ℤ(t, j₀)`.

Let `g = gcd(t, j₀)`, `t = g a`, `j₀ = g b`, and choose Bézout coefficients
with `a x + b y = 1`. The map

  `quotientHom (n, j) = (n b - j a, (n x + j y) mod g)`

is a surjective homomorphism `ℤ² → ℤ × ZMod g` whose kernel is exactly
`ℤ(t, j₀)` (`quotientHom_eq_zero_iff`, `quotientHom_surjective`). Its first
coordinate is the note's height up to the positive factor `dg/s`:

  `(d g / s) · (quotientHom (n, j)).1 = n - t (nβ + jd) / s`  (`height_eq`).

So the torsion `ZMod g` is the kernel of the height, as the note says, and
the target is the group `ℤ × T` of `DensityCount` with `T = ZMod g`. The
kernel test needs no coprimality lemma: `n b = j a` already gives
`n = a (n x + j y)` and `j = b (n x + j y)`.
-/

namespace Erdos336.Quotient

variable (t j₀ : ℤ)

/-- `g = gcd(t, j₀)`, the order of the torsion of `Q`. -/
abbrev torsion : ℕ := Int.gcd t j₀

/-- `t / g`. -/
def a : ℤ := t / torsion t j₀
/-- `j₀ / g`. -/
def b : ℤ := j₀ / torsion t j₀

theorem t_eq : t = torsion t j₀ * a t j₀ := (Int.mul_ediv_cancel' (Int.gcd_dvd_left t j₀)).symm
theorem j₀_eq : j₀ = torsion t j₀ * b t j₀ :=
  (Int.mul_ediv_cancel' (Int.gcd_dvd_right t j₀)).symm

variable {t j₀}

theorem torsion_pos (ht : t ≠ 0) : 0 < torsion t j₀ :=
  Nat.pos_of_ne_zero fun zero => ht (Int.gcd_eq_zero_iff.mp zero).1

/-- `ZMod g` is finite once `t ≠ 0`; use as `haveI := neZero ht`. -/
theorem neZero (ht : t ≠ 0) : NeZero (torsion t j₀) := ⟨(torsion_pos ht).ne'⟩

/-- Bézout for the reduced pair: `a x + b y = 1`. -/
theorem bezout (ht : t ≠ 0) :
    a t j₀ * Int.gcdA t j₀ + b t j₀ * Int.gcdB t j₀ = 1 := by
  have gpos : (0 : ℤ) < torsion t j₀ := by exact_mod_cast torsion_pos ht
  have ta := t_eq t j₀
  have jb := j₀_eq t j₀
  have gab := Int.gcd_eq_gcd_ab t j₀
  have scaled : (torsion t j₀ : ℤ) * (a t j₀ * Int.gcdA t j₀ + b t j₀ * Int.gcdB t j₀) =
      torsion t j₀ * 1 := by
    linear_combination (-Int.gcdA t j₀) * ta - Int.gcdB t j₀ * jb - gab
  exact Int.eq_of_mul_eq_mul_left gpos.ne' scaled

variable (t j₀)

/-- The quotient map `ℤ² → ℤ × ZMod g` in the coordinates `(n, j)` of `L`. -/
def quotientHom : ℤ × ℤ →+ ℤ × ZMod (torsion t j₀) :=
  AddMonoidHom.mk'
    (fun c => (c.1 * b t j₀ - c.2 * a t j₀, ((c.1 * Int.gcdA t j₀ + c.2 * Int.gcdB t j₀ : ℤ) :
      ZMod (torsion t j₀))))
    (fun c c' => by
      simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
      congr 1
      · ring
      · push_cast
        ring)

variable {t j₀}

@[simp] theorem quotientHom_fst (c : ℤ × ℤ) :
    (quotientHom t j₀ c).1 = c.1 * b t j₀ - c.2 * a t j₀ := rfl

@[simp] theorem quotientHom_snd (c : ℤ × ℤ) :
    (quotientHom t j₀ c).2 = ((c.1 * Int.gcdA t j₀ + c.2 * Int.gcdB t j₀ : ℤ) :
      ZMod (torsion t j₀)) := rfl

/-- **Kernel.** `quotientHom c = 0` exactly when `c` is a multiple of `p = (t, j₀)`. -/
theorem quotientHom_eq_zero_iff (ht : t ≠ 0) (c : ℤ × ℤ) :
    quotientHom t j₀ c = 0 ↔ ∃ m : ℤ, c = (m * t, m * j₀) := by
  have one := bezout (j₀ := j₀) ht
  have ta := t_eq t j₀
  have jb := j₀_eq t j₀
  constructor
  · intro zero
    have first : c.1 * b t j₀ - c.2 * a t j₀ = 0 := congrArg Prod.fst zero
    have second := congrArg Prod.snd zero
    simp only [quotientHom_snd, Prod.snd_zero] at second
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp second
    -- `n b = j a` makes `(n, j)` a multiple of `(a, b)` with multiplier `n x + j y`.
    have nEq : c.1 = a t j₀ * (c.1 * Int.gcdA t j₀ + c.2 * Int.gcdB t j₀) := by
      linear_combination (-c.1) * one + Int.gcdB t j₀ * first
    have jEq : c.2 = b t j₀ * (c.1 * Int.gcdA t j₀ + c.2 * Int.gcdB t j₀) := by
      linear_combination (-c.2) * one - Int.gcdA t j₀ * first
    refine ⟨m, Prod.ext ?_ ?_⟩
    · linear_combination nEq + a t j₀ * hm - m * ta
    · linear_combination jEq + b t j₀ * hm - m * jb
  · rintro ⟨m, rfl⟩
    refine Prod.ext ?_ ?_
    · simp only [quotientHom_fst, Prod.fst_zero]
      linear_combination m * b t j₀ * ta - m * a t j₀ * jb
    · simp only [quotientHom_snd, Prod.snd_zero]
      have : m * t * Int.gcdA t j₀ + m * j₀ * Int.gcdB t j₀ = (torsion t j₀ : ℤ) * m := by
        rw [Int.gcd_eq_gcd_ab t j₀]
        ring
      rw [this]
      push_cast
      simp

/-- Two coordinates have the same image exactly when they differ by a multiple of `p`. -/
theorem quotientHom_eq_iff (ht : t ≠ 0) (c c' : ℤ × ℤ) :
    quotientHom t j₀ c = quotientHom t j₀ c' ↔ ∃ m : ℤ, c - c' = (m * t, m * j₀) := by
  rw [← quotientHom_eq_zero_iff ht, map_sub, sub_eq_zero]

/-- **Surjectivity.** `(n, j) = (y h + a e, b e - x h)` maps to `(h, e)`. -/
theorem quotientHom_surjective (ht : t ≠ 0) : Function.Surjective (quotientHom t j₀) := by
  rintro ⟨h, e⟩
  have one := bezout (j₀ := j₀) ht
  refine ⟨(Int.gcdB t j₀ * h + a t j₀ * (e.cast : ℤ), b t j₀ * (e.cast : ℤ) - Int.gcdA t j₀ * h), ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [quotientHom_fst]
    linear_combination h * one
  · simp only [quotientHom_snd]
    have : (Int.gcdB t j₀ * h + a t j₀ * (e.cast : ℤ)) * Int.gcdA t j₀ +
        (b t j₀ * (e.cast : ℤ) - Int.gcdA t j₀ * h) * Int.gcdB t j₀ = (e.cast : ℤ) := by
      linear_combination (e.cast : ℤ) * one
    rw [this, ZMod.intCast_zmod_cast]

/-- **Height.** With `s = tβ + j₀ d`, the first coordinate of the image of `(n, j)`
is the note's height `n - t (nβ + jd)/s`, divided by `d g / s`. -/
theorem height_eq {β d s : ℝ} (spos : 0 < s) (step : s = t * β + j₀ * d) (c : ℤ × ℤ) :
    d * torsion t j₀ / s * (quotientHom t j₀ c).1 = c.1 - t * (c.1 * β + c.2 * d) / s := by
  have ta : (t : ℝ) = torsion t j₀ * a t j₀ := by exact_mod_cast t_eq t j₀
  have jb : (j₀ : ℝ) = torsion t j₀ * b t j₀ := by exact_mod_cast j₀_eq t j₀
  simp only [quotientHom_fst]
  push_cast
  field_simp
  rw [step, ta, jb]
  ring

end Erdos336.Quotient
end

-- Erdos336Real.DensityCount
section

/-!
# Full-fiber counts in `ℤ × T`

This file sets up the counting used by `docs/density-growth.md`, §1. The group is `ℤ × T` with
`T` finite, and the *height* of `(n, t)` is `n`. Every count is over full fibers: a window of
heights `[n, n + R)` contains `R * |T|` elements.

* `fiber Y k` counts the elements of `Y` at height `k`.
* `count Y n R` counts the elements of `Y` with height in `[n, n + R)`.
* `window Y n R` is `count Y n R` divided by the size `R * |T|` of the window. It is the note's
  `Y(n, R)`.
-/

namespace Erdos336.Density

open Finset

variable {T : Type*} [Fintype T]

open Classical in
/-- The number of elements of `Y` at height `k`. -/
noncomputable def fiber (Y : Set (ℤ × T)) (k : ℤ) : ℕ :=
  (univ.filter fun t => (k, t) ∈ Y).card

/-- The number of elements of `Y` with height in `[n, n + R)`, counting whole fibers. -/
noncomputable def count (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : ℕ :=
  ∑ i ∈ range R, fiber Y (n + i)

/-- The note's `Y(n, R)`: the proportion of the window `[n, n + R) × T` that lies in `Y`. -/
noncomputable def window (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : ℝ :=
  count Y n R / ((R : ℝ) * Fintype.card T)

theorem fiber_le (Y : Set (ℤ × T)) (k : ℤ) : fiber Y k ≤ Fintype.card T := by
  classical
  unfold fiber
  exact (card_filter_le _ _).trans_eq card_univ

theorem fiber_mono {Y Y' : Set (ℤ × T)} (h : Y ⊆ Y') (k : ℤ) : fiber Y k ≤ fiber Y' k := by
  classical
  unfold fiber
  refine card_le_card fun t ht => ?_
  simp only [mem_filter] at ht ⊢
  exact ⟨ht.1, h ht.2⟩

theorem count_le (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : count Y n R ≤ R * Fintype.card T := by
  unfold count
  calc ∑ i ∈ range R, fiber Y (n + i) ≤ ∑ _i ∈ range R, Fintype.card T :=
        sum_le_sum fun i _ => fiber_le Y _
    _ = R * Fintype.card T := by simp

theorem count_mono {Y Y' : Set (ℤ × T)} (h : Y ⊆ Y') (n : ℤ) (R : ℕ) :
    count Y n R ≤ count Y' n R :=
  sum_le_sum fun _ _ => fiber_mono h _

@[simp] theorem count_zero (Y : Set (ℤ × T)) (n : ℤ) : count Y n 0 = 0 := by
  simp [count]

/-- Splitting a window: `[n, n + R₁ + R₂)` is `[n, n + R₁)` followed by `[n + R₁, n + R₁ + R₂)`. -/
theorem count_add (Y : Set (ℤ × T)) (n : ℤ) (R₁ R₂ : ℕ) :
    count Y n (R₁ + R₂) = count Y n R₁ + count Y (n + R₁) R₂ := by
  unfold count
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

theorem count_le_count_add (Y : Set (ℤ × T)) (n : ℤ) (R s : ℕ) :
    count Y n R ≤ count Y n (R + s) := by
  rw [count_add]
  exact Nat.le_add_right _ _

/-- A window made of `q` consecutive blocks of length `R` has the sum of their counts. -/
theorem count_mul (Y : Set (ℤ × T)) (n : ℤ) (q R : ℕ) :
    count Y n (q * R) = ∑ j ∈ range q, count Y (n + j * R) R := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, count_add, ih, sum_range_succ]
    push_cast
    rfl

/-- The count as the size of a finite set: the elements `(i, t)` of `[0, R) × T` with
`(n + i, t) ∈ Y`. -/
theorem count_eq_card (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) [DecidablePred (· ∈ Y)] :
    count Y n R = ((range R ×ˢ (univ : Finset T)).filter
      fun p : ℕ × T => ((n + p.1, p.2) : ℤ × T) ∈ Y).card := by
  classical
  rw [card_filter, sum_product, count]
  refine sum_congr rfl fun i _ => ?_
  rw [fiber, card_filter]
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  split_ifs <;> rfl

/-- A window contains every window inside it. -/
theorem count_le_of_subwindow (Y : Set (ℤ × T)) {n s : ℤ} {R R' : ℕ} (hns : n ≤ s)
    (hend : s + R' ≤ n + R) : count Y s R' ≤ count Y n R := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, s = n + a := ⟨(s - n).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, R = a + R' + b := ⟨R - a - R', by omega⟩
  calc count Y (n + a) R' ≤ count Y n a + count Y (n + a) R' := Nat.le_add_left _ _
    _ = count Y n (a + R') := (count_add Y n a R').symm
    _ ≤ count Y n (a + R' + b) := count_le_count_add Y n _ b

@[simp] theorem fiber_univ (k : ℤ) : fiber (Set.univ : Set (ℤ × T)) k = Fintype.card T := by
  classical
  simp [fiber]

@[simp] theorem count_univ (n : ℤ) (R : ℕ) :
    count (Set.univ : Set (ℤ × T)) n R = R * Fintype.card T := by
  simp [count]

/-- Counts add over a pairwise disjoint finite family of sets. -/
theorem count_iUnion {ι : Type*} [Fintype ι] (S : ι → Set (ℤ × T))
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) (n : ℤ) (R : ℕ) :
    count (⋃ i, S i) n R = ∑ i, count (S i) n R := by
  classical
  have hfiber : ∀ k, fiber (⋃ i, S i) k = ∑ i, fiber (S i) k := by
    intro k
    unfold fiber
    rw [← card_biUnion]
    · congr 1
      ext t
      simp
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [disjoint_left]
      intro t hti htj
      simp only [mem_filter, mem_univ, true_and] at hti htj
      exact Set.disjoint_left.mp (hS hij) hti htj
  unfold count
  simp_rw [hfiber]
  exact sum_comm

@[simp] theorem count_empty (n : ℤ) (R : ℕ) : count (∅ : Set (ℤ × T)) n R = 0 := by
  classical
  simp [count, fiber]

theorem count_union_le (A B : Set (ℤ × T)) (n : ℤ) (R : ℕ) :
    count (A ∪ B) n R ≤ count A n R + count B n R := by
  classical
  unfold count
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold fiber
  refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at ht ⊢
  exact ht

/-- `fiber` as a filter cardinality, for any decidability instance. -/
theorem fiber_eq_card (Y : Set (ℤ × T)) (k : ℤ) [DecidablePred fun t : T => (k, t) ∈ Y] :
    fiber Y k = (univ.filter fun t : T => (k, t) ∈ Y).card := by
  unfold fiber
  congr

/-- Splitting `A` along `B`: the part outside `B` plus the part inside `B`. -/
theorem count_diff_add_inter (A B : Set (ℤ × T)) (n : ℤ) (R : ℕ) :
    count (A \ B) n R + count (A ∩ B) n R = count A n R := by
  classical
  unfold count
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [fiber_eq_card, fiber_eq_card, fiber_eq_card, ← card_union_of_disjoint]
  · congr 1
    ext t
    simp only [mem_union, mem_filter, mem_univ, true_and, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  · rw [disjoint_filter]
    intro t _ h1 h2
    exact h1.2 h2.2

/-- Moving a window by `d` changes its count by at most `|d| · |T|`. -/
theorem abs_count_sub_count_le (Z : Set (ℤ × T)) (u v : ℤ) (S : ℕ) :
    |(count Z v S : ℤ) - count Z u S| ≤ |v - u| * Fintype.card T := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm v u]
    exact this v u (by omega)
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = u + d := ⟨(v - u).toNat, by omega⟩
  have h1 := count_add Z u S d
  have h2 := count_add Z u d S
  rw [Nat.add_comm d S] at h2
  have h3 := count_le Z (u + S) d
  have h4 := count_le Z u d
  have hd : |u + (d : ℤ) - u| = d := by simp
  rw [hd, abs_sub_le_iff]
  have e : (count Z (u + d) S : ℤ) - count Z u S = count Z (u + S) d - count Z u d := by
    have : (count Z u S : ℤ) + count Z (u + S) d = count Z u d + count Z (u + d) S := by
      exact_mod_cast h1.symm.trans h2
    linarith
  have h3' : (count Z (u + S) d : ℤ) ≤ d * Fintype.card T := by exact_mod_cast h3
  have h4' : (count Z u d : ℤ) ≤ d * Fintype.card T := by exact_mod_cast h4
  have h5 : (0 : ℤ) ≤ count Z u d := Nat.cast_nonneg _
  have h6 : (0 : ℤ) ≤ count Z (u + S) d := Nat.cast_nonneg _
  constructor <;> linarith

theorem window_nonneg (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : 0 ≤ window Y n R := by
  unfold window
  positivity

theorem window_le_one (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : window Y n R ≤ 1 := by
  unfold window
  rcases eq_or_ne ((R : ℝ) * Fintype.card T) 0 with h | h
  · simp [h]
  · rw [div_le_one₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))]
    exact_mod_cast count_le Y n R

theorem window_mono {Y Y' : Set (ℤ × T)} (h : Y ⊆ Y') (n : ℤ) (R : ℕ) :
    window Y n R ≤ window Y' n R := by
  unfold window
  gcongr
  exact count_mono h n R

theorem le_window_iff {Y : Set (ℤ × T)} {n : ℤ} {R : ℕ} [Nonempty T] (hR : 0 < R) (x : ℝ) :
    x ≤ window Y n R ↔ x * (R * Fintype.card T) ≤ count Y n R := by
  unfold window
  rw [le_div_iff₀ (by positivity)]

theorem window_le_iff {Y : Set (ℤ × T)} {n : ℤ} {R : ℕ} [Nonempty T] (hR : 0 < R) (x : ℝ) :
    window Y n R ≤ x ↔ (count Y n R : ℝ) ≤ x * (R * Fintype.card T) := by
  unfold window
  rw [div_le_iff₀ (by positivity)]

end Erdos336.Density
end

-- Erdos336Real.DensityTail
section

/-!
# Lower uniform tail density

This file formalizes Lemma 1 of `docs/density-growth.md`. The note defines the lower uniform
tail density as `d(Y) = lim_R liminf_n Y(n, R)`. Here `density Y` is the supremum of the levels
`x` that all far windows of one fixed length reach. The two properties of the note,

* (P) `density_sub_le_window`: for every `η > 0`, every long enough window far enough out has
  `Y(n, R) ≥ d(Y) - η`, and
* (Q) `frequently_window_le`: for every `R ≥ 1` and `η > 0`, `Y(n, R) ≤ d(Y) + η` for
  arbitrarily large `n`,

together say that `liminf_n Y(n, R)` is within `η` of `density Y` for all large `R`, so the two
definitions agree. The proof of (P) tiles a long window by blocks of one fixed length; this
replaces the appeal to Fekete's lemma.
-/

namespace Erdos336.Density

open Filter Finset

variable {T : Type*} [Fintype T]

/-- The levels `x` such that, for one fixed length `R ≥ 1`, every far window of length `R`
has `Y(n, R) ≥ x`. -/
def reached (Y : Set (ℤ × T)) : Set ℝ :=
  {x | ∃ R : ℕ, 0 < R ∧ ∀ᶠ n in atTop, x ≤ window Y n R}

/-- The lower uniform tail density `d(Y)`, counted over full fibers. -/
noncomputable def density (Y : Set (ℤ × T)) : ℝ :=
  sSup (reached Y)

theorem zero_mem_reached (Y : Set (ℤ × T)) : (0 : ℝ) ∈ reached Y :=
  ⟨1, one_pos, Eventually.of_forall fun n => window_nonneg Y n 1⟩

theorem reached_bddAbove (Y : Set (ℤ × T)) : BddAbove (reached Y) := by
  refine ⟨1, fun x ⟨R, _, h⟩ => ?_⟩
  obtain ⟨n, hn⟩ := h.exists
  exact hn.trans (window_le_one Y n R)

theorem le_density {Y : Set (ℤ × T)} {x : ℝ} (hx : x ∈ reached Y) : x ≤ density Y :=
  le_csSup (reached_bddAbove Y) hx

theorem density_nonneg (Y : Set (ℤ × T)) : 0 ≤ density Y :=
  le_density (zero_mem_reached Y)

theorem density_le_one (Y : Set (ℤ × T)) : density Y ≤ 1 :=
  csSup_le ⟨0, zero_mem_reached Y⟩ fun _ ⟨R, _, h⟩ =>
    let ⟨n, hn⟩ := h.exists
    hn.trans (window_le_one Y n R)

theorem density_mono {Y Y' : Set (ℤ × T)} (h : Y ⊆ Y') : density Y ≤ density Y' :=
  csSup_le_csSup (reached_bddAbove Y') ⟨0, zero_mem_reached Y⟩ fun _ ⟨R, hR, hx⟩ =>
    ⟨R, hR, hx.mono fun _ hn => hn.trans (window_mono h _ _)⟩

/-- (Q): every window length has windows, arbitrarily far out, of density at most
`d(Y) + η`. -/
theorem frequently_window_le (Y : Set (ℤ × T)) {R : ℕ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ n in atTop, window Y n R ≤ density Y + η := by
  intro h
  have hmem : density Y + η ∈ reached Y :=
    ⟨R, hR, h.mono fun _ hn => (not_le.mp hn).le⟩
  linarith [le_density hmem]

/-- (P): for every `η > 0` there are a length `R₀ ≥ 1` and a height `N₀` such that every window
of length at least `R₀` starting at height at least `N₀` has density at least `d(Y) - η`. -/
theorem density_sub_le_window [Nonempty T] (Y : Set (ℤ × T)) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∃ N₀ : ℤ, ∀ R, R₀ ≤ R → ∀ n, N₀ ≤ n → density Y - η ≤ window Y n R := by
  obtain ⟨x, ⟨R', hR', hx⟩, hdx⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero_mem_reached Y⟩ (show density Y - η / 2 < density Y by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  -- A nonpositive level needs no tiling.
  rcases le_or_gt x 0 with hx0 | hx0
  · exact ⟨1, one_pos, 0, fun R _ n _ => by linarith [window_nonneg Y n R]⟩
  have hx1 : x ≤ 1 := (hN N le_rfl).trans (window_le_one Y N R')
  have hm : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  refine ⟨R' * ⌈2 / η⌉₊ + R', by positivity, N, fun R hR n hn => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [le_window_iff hRpos]
  -- Tile `[n, n + R)` by `q` blocks of length `R'` and a remainder of length `s < R'`.
  set q := R / R'
  set s := R % R'
  have hdecomp : q * R' + s = R := by rw [mul_comm]; exact Nat.div_add_mod R R'
  have hs : s < R' := Nat.mod_lt R hR'
  have hblocks : (q : ℝ) * (x * (R' * Fintype.card T)) ≤ count Y n R := by
    calc (q : ℝ) * (x * (R' * Fintype.card T))
        = ∑ _j ∈ range q, x * (R' * Fintype.card T) := by simp
      _ ≤ ∑ j ∈ range q, (count Y (n + (j * R' : ℕ)) R' : ℝ) := by
        refine sum_le_sum fun j _ => (le_window_iff hR' x).mp (hN _ ?_)
        have : (0 : ℤ) ≤ ((j * R' : ℕ) : ℤ) := by positivity
        linarith
      _ = count Y n (q * R') := by
        rw [count_mul, Nat.cast_sum]
        simp only [Nat.cast_mul]
      _ ≤ count Y n R := by
        have := count_le_count_add Y n (q * R') s
        rw [hdecomp] at this
        exact_mod_cast this
  -- Compare with `(d - η) R`, using `x > d - η/2` and `R ≥ 2 R' / η`.
  have hRreal : (R : ℝ) = q * R' + s := by exact_mod_cast hdecomp.symm
  have hsreal : (s : ℝ) < R' := by exact_mod_cast hs
  have hceil : (R' : ℝ) * (2 / η) ≤ R := by
    have h1 : (2 / η : ℝ) ≤ ⌈2 / η⌉₊ := Nat.le_ceil _
    have h2 : ((R' * ⌈2 / η⌉₊ : ℕ) : ℝ) ≤ R := by exact_mod_cast (Nat.le_add_right _ _).trans hR
    push_cast at h2
    nlinarith [(Nat.cast_nonneg R' : (0 : ℝ) ≤ R')]
  have hR'le : 2 * (R' : ℝ) ≤ η * R := by
    have : (R' : ℝ) * (2 / η) * η = 2 * R' := by field_simp
    nlinarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hR'0 : (0 : ℝ) ≤ R' := Nat.cast_nonneg R'
  have e1 : (density Y - η / 2) * R ≤ x * R := mul_le_mul_of_nonneg_right hdx.le hR0
  have e2 : x * R' ≤ R' := by nlinarith
  have e3 : x * (R - R') ≤ x * (q * R') :=
    mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have hmain : (density Y - η) * R ≤ q * (x * R') := by nlinarith
  calc (density Y - η) * (R * Fintype.card T) = (density Y - η) * R * Fintype.card T := by ring
    _ ≤ q * (x * R') * Fintype.card T := mul_le_mul_of_nonneg_right hmain hm.le
    _ = q * (x * (R' * Fintype.card T)) := by ring
    _ ≤ count Y n R := hblocks

end Erdos336.Density
end

-- Erdos336Real.RegionQuotientCount
section

/-!
# Counting lifts in the quotient `ℤ × ZMod g`

This is the counting half of "Density in full fibers" in `docs/upper-bound.md`
§1, stated for the `count`, `window` and `density` of `DensityCount` and
`DensityTail` with `T = ZMod g`. Write `vert (n, j) = nβ + jd` for the vertical
coordinate of a point of `L`, `κ = s / (d g)` and `E = |t| Y / s`.

* `fiber_card_le`: points of `L` with `|vert| ≤ Y` that share an image in `Q`
  differ by multiples of `p`, whose vertical coordinates are spaced by `s`. So
  at most `⌊2Y/s⌋ + 1` share a point. This is the note's `1 + 2rw/s`.
* `height_mem`: a point with `n ∈ [N, N + R)` and `|vert| ≤ Y` has height in
  `[κ (N - E), κ (N + R + E)]`, because `height_eq` makes the height
  `κ (n - t · vert / s)`.
* `card_le_count`: so `F` such points, all mapping into `X`, give
  `|F| ≤ (⌊2Y/s⌋ + 1) · count X h₀ R'` for any height window `[h₀, h₀ + R')`
  containing `[κ (N - E), κ (N + R + E)]`.
The density bound itself, `d(X) ≥ ρ d / (s (⌊2Y/s⌋ + 1))` when every far integer
window `[N, N + R)` supplies `ρ R - K` such points, is not proved here. With
`ρ = 1/r` and `Y = r w` it would give the note's `d(X) ≥ (d/s) / (r (4r + 1))`.
-/

namespace Erdos336.Quotient

open Finset Filter Erdos336.Density

variable {t j₀ : ℤ} {β d s Y : ℝ}

/-- The vertical coordinate `nβ + jd` of the point of `L` with coordinates `(n, j)`. -/
def vert (β d : ℝ) (c : ℤ × ℤ) : ℝ := c.1 * β + c.2 * d

/-- Points of `L` that differ by `m p` differ vertically by `m s`. -/
theorem vert_sub_of_eq (ht : t ≠ 0) (step : s = t * β + j₀ * d) {c c' : ℤ × ℤ}
    (same : quotientHom t j₀ c = quotientHom t j₀ c') :
    ∃ m : ℤ, c - c' = (m * t, m * j₀) ∧ vert β d c - vert β d c' = m * s := by
  obtain ⟨m, hm⟩ := (quotientHom_eq_iff ht c c').mp same
  refine ⟨m, hm, ?_⟩
  have first : (c.1 : ℝ) - c'.1 = m * t := by exact_mod_cast congrArg Prod.fst hm
  have second : (c.2 : ℝ) - c'.2 = m * j₀ := by exact_mod_cast congrArg Prod.snd hm
  unfold vert
  rw [step]
  linear_combination β * first + d * second

/-- **Collisions.** At most `⌊2Y/s⌋ + 1` points with `|vert| ≤ Y` share an image in `Q`. -/
theorem fiber_card_le (ht : t ≠ 0) (spos : 0 < s) (step : s = t * β + j₀ * d)
    (F : Finset (ℤ × ℤ)) (bounded : ∀ c ∈ F, |vert β d c| ≤ Y) (P : ℤ × ZMod (torsion t j₀)) :
    (F.filter fun c => quotientHom t j₀ c = P).card ≤ ⌊2 * Y / s⌋₊ + 1 := by
  rw [← card_range (⌊2 * Y / s⌋₊ + 1)]
  refine card_le_card_of_injOn (fun c => ⌊(vert β d c + Y) / s⌋₊) (fun c hc => ?_)
    (fun c hc c' hc' same => ?_)
  · simp only [coe_filter, Set.mem_setOf_eq] at hc
    have := (abs_le.mp (bounded c hc.1)).2
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) spos.le))
  · simp only [coe_filter, Set.mem_setOf_eq] at hc hc'
    obtain ⟨m, hm, gap⟩ := vert_sub_of_eq ht step (hc.2.trans hc'.2.symm)
    have nonneg : ∀ c ∈ F, 0 ≤ (vert β d c + Y) / s := fun c hc =>
      div_nonneg (by linarith [(abs_le.mp (bounded c hc)).1]) spos.le
    have low := Nat.floor_le (nonneg c hc.1)
    have high := Nat.lt_floor_add_one ((vert β d c + Y) / s)
    have low' := Nat.floor_le (nonneg c' hc'.1)
    have high' := Nat.lt_floor_add_one ((vert β d c' + Y) / s)
    simp only at same
    rw [same] at low high
    -- Both quotients lie in one unit interval, so `|m| < 1`.
    have diff : (vert β d c + Y) / s - (vert β d c' + Y) / s = m := by
      field_simp
      linarith
    have mZero : m = 0 := by
      have lt : (m : ℝ) < 1 := by linarith
      have gt : (-1 : ℝ) < m := by linarith
      have : m < 1 := by exact_mod_cast lt
      have : -1 < m := by exact_mod_cast gt
      omega
    rw [mZero, zero_mul, zero_mul] at hm
    exact sub_eq_zero.mp hm

/-- **Height of a point.** With `κ = s / (d g)` and `E = |t| Y / s`, a point with
`n ∈ [N, N + R)` and `|vert| ≤ Y` has height in `[κ (N - E), κ (N + R + E)]`. -/
theorem height_mem (ht : t ≠ 0) (dpos : 0 < d) (spos : 0 < s) (step : s = t * β + j₀ * d)
    {N : ℤ} {R : ℕ} {c : ℤ × ℤ} (low : N ≤ c.1) (high : c.1 < N + R) (bounded : |vert β d c| ≤ Y) :
    s / (d * torsion t j₀) * (N - |(t : ℝ)| * Y / s) ≤ (quotientHom t j₀ c).1 ∧
      ((quotientHom t j₀ c).1 : ℝ) ≤ s / (d * torsion t j₀) * (N + R + |(t : ℝ)| * Y / s) := by
  have gpos : (0 : ℝ) < torsion t j₀ := by exact_mod_cast torsion_pos (j₀ := j₀) ht
  have scale : 0 < d * torsion t j₀ / s := by positivity
  have identity := height_eq (t := t) (j₀ := j₀) spos step c
  have shift : |(t : ℝ) * vert β d c / s| ≤ |(t : ℝ)| * Y / s := by
    rw [abs_div, abs_mul, abs_of_pos spos]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bounded (abs_nonneg _)) spos.le
  have lowR : (N : ℝ) ≤ c.1 := by exact_mod_cast low
  have highR : (c.1 : ℝ) ≤ N + R := by exact_mod_cast high.le
  unfold vert at shift
  have hκ : s / (d * torsion t j₀) = (d * torsion t j₀ / s)⁻¹ := by rw [inv_div]
  rw [hκ]
  have swap := mul_comm (d * torsion t j₀ / s) ((quotientHom t j₀ c).1 : ℝ)
  constructor
  · rw [← div_eq_inv_mul, div_le_iff₀ scale]
    linarith [le_abs_self ((t : ℝ) * (c.1 * β + c.2 * d) / s)]
  · rw [← div_eq_inv_mul, le_div_iff₀ scale]
    linarith [neg_abs_le ((t : ℝ) * (c.1 * β + c.2 * d) / s)]

/-- **Counting in a height window.** Points with `n ∈ [N, N + R)` and `|vert| ≤ Y`, all
mapping into `X`, number at most `(⌊2Y/s⌋ + 1) · count X h₀ R'` when the height window
`[h₀, h₀ + R')` contains `[κ (N - E), κ (N + R + E)]`. -/
theorem card_le_count (ht : t ≠ 0) (dpos : 0 < d) (spos : 0 < s) (step : s = t * β + j₀ * d)
    [NeZero (torsion t j₀)] (X : Set (ℤ × ZMod (torsion t j₀))) {N h₀ : ℤ} {R R' : ℕ}
    (start : (h₀ : ℝ) ≤ s / (d * torsion t j₀) * (N - |(t : ℝ)| * Y / s))
    (finish : s / (d * torsion t j₀) * (N + R + |(t : ℝ)| * Y / s) < h₀ + R')
    (F : Finset (ℤ × ℤ))
    (inside : ∀ c ∈ F, N ≤ c.1 ∧ c.1 < N + R ∧ |vert β d c| ≤ Y ∧ quotientHom t j₀ c ∈ X) :
    F.card ≤ (⌊2 * Y / s⌋₊ + 1) * count X h₀ R' := by
  classical
  refine (card_le_mul_card_image F _ fun P _ =>
    fiber_card_le ht spos step F (fun c hc => (inside c hc).2.2.1) P).trans
    (Nat.mul_le_mul_left _ ?_)
  -- Every image point lies in the height window.
  have window : ∀ P ∈ F.image (quotientHom t j₀),
      h₀ ≤ P.1 ∧ P.1 < h₀ + R' ∧ P ∈ X := by
    intro P hP
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hP
    obtain ⟨low, high, bounded, member⟩ := inside c hc
    obtain ⟨hLow, hHigh⟩ := height_mem ht dpos spos step low high bounded
    exact ⟨by exact_mod_cast start.trans hLow, by exact_mod_cast hHigh.trans_lt finish, member⟩
  rw [count_eq_card]
  refine card_le_card_of_injOn (fun P => ((P.1 - h₀).toNat, P.2)) (fun P hP => ?_)
    (fun P hP P' hP' same => ?_)
  · obtain ⟨low, high, member⟩ := window P (mem_coe.mp hP)
    simp only [coe_filter, mem_product, mem_range, mem_univ, and_true, Set.mem_setOf_eq]
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
    exact member
  · obtain ⟨low, -, -⟩ := window P (mem_coe.mp hP)
    obtain ⟨low', -, -⟩ := window P' (mem_coe.mp hP')
    simp only [Prod.mk.injEq] at same
    exact Prod.ext (by omega) same.2

end Erdos336.Quotient
end

-- Erdos336Real.RegionRepresentation
section

/-!
# From coset coverage to an exact-order bound

This is the final representation step of `docs/upper-bound.md` §1. Fix lifts `y` of a
basis `A` in an arc `[γ_A, γ_A + w]`, members `u, v` with step `s = y v - y u > 0`, and
`p = (v - u, s)`. The density-growth lemma, applied in the quotient `L / ℤp`, says that
every lattice point of large height is a sum of `m` lifts plus a multiple of `p`. That
coverage is a hypothesis here (`CosetCovers`), stated only for the window
`m w ≤ z < m w + d` that the note uses. Constructing the quotient belongs to another module.

* `CosetCovers.coversExactly`: for a large `n`, pick the lattice point `(n, z)` with `z` in
  the window. Its representation `(n, z) = Σ (x - u, y x - y u) + j p` has
  `0 ≤ j < (2 m w + d)/s`, because the lifted sum lies in `[-m w, m w]`. So
  `n + T u` is a sum of `xs`, `j` copies of `v`, and copies of `u` that pad the length to
  `T = m + ⌊(2 m w + d)/s⌋`. `A` therefore covers every large integer with exactly `T`
  summands.
* `exactOrder_le_of_cosetCovers`: `D ≤ m + (2 m w + d)/s`.
* `exactOrder_le_note`: with `m = k r`, `r ≥ 2` and `(r - 1) w ≤ r s` (the near-extremal
  step), `D ≤ d/s + 5 k r + 1`, as in the note.
-/

namespace Erdos336

variable {A : BasisSet} {y : ℕ → ℝ} {u v : ℕ}

/-- **Eventual coset coverage (hypothesis).** Every point `(n, z)` of the lift lattice with
`n ≥ N₀` and `lo ≤ z < lo + d` is the lift of a sum of `m` members of `A`, taken relative to
`u`, plus `j` times `p = (v - u, y v - y u)` for some integer `j`. -/
def CosetCovers (A : BasisSet) (y : ℕ → ℝ) (u v m : ℕ) (N₀ : ℤ) (lo d : ℝ) : Prop :=
  ∀ n : ℤ, N₀ ≤ n → ∀ z : ℝ, liftLattice A y u n z → lo ≤ z → z < lo + d →
    ∃ xs : List ℕ, xs.length = m ∧ (∀ x ∈ xs, A x) ∧ ∃ j : ℤ,
      n = (xs.sum : ℤ) - m * u + j * ((v : ℤ) - u) ∧
      z = (xs.map y).sum - m * y u + j * (y v - y u)

/-- Lifts of members, taken relative to `u`, sum into `[-ℓ w, ℓ w]` for a list of length `ℓ`. -/
theorem liftSum_bounds {γA w : ℝ} (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u)
    {xs : List ℕ} (members : ∀ x ∈ xs, A x) :
    -(xs.length * w) ≤ (xs.map y).sum - xs.length * y u ∧
      (xs.map y).sum - xs.length * y u ≤ xs.length * w := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨lo, hi⟩ := ih fun x hx => members x (List.mem_cons_of_mem a hx)
    obtain ⟨al, ah⟩ := arc a (members a List.mem_cons_self)
    obtain ⟨ul, uh⟩ := arc u hu
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> linarith

/-- **Representation.** Coset coverage in the window `[m w, m w + d)` makes `A` cover every
large integer with exactly `m + ⌊(2 m w + d)/s⌋` summands. -/
theorem CosetCovers.coversExactly {m : ℕ} {N₀ : ℤ} {β d s γA w : ℝ}
    (covers : CosetCovers A y u v m N₀ (m * w) d) (dpos : 0 < d)
    (contains : ∀ n i : ℤ, liftLattice A y u n (n * β + i * d))
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v)
    (step : y v - y u = s) (spos : 0 < s) :
    CoversExactly A (m + ⌊(2 * m * w + d) / s⌋₊) := by
  set J := ⌊(2 * m * w + d) / s⌋₊ with hJ
  refine ⟨(N₀ + ((m + J : ℕ) : ℤ) * u).toNat, fun N large => ?_⟩
  set n : ℤ := (N : ℤ) - ((m + J : ℕ) : ℤ) * u with hn
  have nLarge : N₀ ≤ n := by omega
  -- The lattice point `(n, z)` with `z` in the window.
  set i : ℤ := ⌈(m * w - n * β) / d⌉ with hi
  have zLow : (m : ℝ) * w ≤ n * β + i * d := by
    have := Int.le_ceil ((m * w - n * β) / d)
    rw [← hi, div_le_iff₀ dpos] at this
    linarith
  have zHigh : (n : ℝ) * β + i * d < m * w + d := by
    have h := Int.ceil_lt_add_one ((m * w - n * β) / d)
    rw [← hi] at h
    have h' : (i : ℝ) - 1 < (m * w - n * β) / d := by linarith
    rw [lt_div_iff₀ dpos] at h'
    linarith
  obtain ⟨xs, length, members, j, nEq, zEq⟩ :=
    covers n nLarge _ (contains n i) zLow zHigh
  obtain ⟨sumLow, sumHigh⟩ := liftSum_bounds arc hu members
  rw [length] at sumLow sumHigh
  rw [step] at zEq
  -- `0 ≤ j` and `j s < 2 m w + d`.
  have jNonneg : 0 ≤ j := by
    by_contra neg
    have : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    nlinarith
  have jCast : ((j.toNat : ℕ) : ℝ) = j := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg jNonneg]
  have jLe : j.toNat ≤ J := by
    rw [hJ]
    apply Nat.le_floor
    rw [jCast, le_div_iff₀ spos]
    linarith
  -- Pad with `j` copies of `v` and `J - j` copies of `u`.
  refine ⟨xs ++ List.replicate j.toNat v ++ List.replicate (J - j.toNat) u, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, length]
    omega
  · have total : ((xs ++ List.replicate j.toNat v ++ List.replicate (J - j.toNat) u).sum : ℤ)
        = N := by
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul]
      have jInt : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg jNonneg
      have sub : ((J - j.toNat : ℕ) : ℤ) = J - j := by omega
      push_cast [sub, jInt]
      push_cast at hn nEq
      linear_combination hn - nEq
    exact_mod_cast total
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (member | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact members x member
    · exact hv
    · exact hu

/-- An exact order is at most any length that covers exactly. -/
theorem ExactOrder.le_of_coversExactly {D T : ℕ} (exact : ExactOrder A D)
    (covers : CoversExactly A T) : D ≤ T := by
  by_contra more
  exact exact.2 T (by omega) covers

/-- **Exact-order bound.** `D ≤ m + (2 m w + d)/s`. -/
theorem exactOrder_le_of_cosetCovers {D m : ℕ} {N₀ : ℤ} {β d s γA w : ℝ}
    (exact : ExactOrder A D) (covers : CosetCovers A y u v m N₀ (m * w) d) (dpos : 0 < d)
    (contains : ∀ n i : ℤ, liftLattice A y u n (n * β + i * d))
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v)
    (step : y v - y u = s) (spos : 0 < s) :
    (D : ℝ) ≤ m + (2 * m * w + d) / s := by
  have le := exact.le_of_coversExactly (covers.coversExactly dpos contains arc hu hv step spos)
  have floorLe := Nat.floor_le (div_nonneg (by
    have : 0 ≤ w := by linarith [(arc u hu).1, (arc u hu).2]
    positivity) spos.le : (0 : ℝ) ≤ (2 * m * w + d) / s)
  calc (D : ℝ) ≤ ((m + ⌊(2 * m * w + d) / s⌋₊ : ℕ) : ℝ) := by exact_mod_cast le
    _ ≤ m + (2 * m * w + d) / s := by push_cast; linarith

/-- **The note's form.** With `m = k r`, `r ≥ 2` and `(r - 1) w ≤ r s`,
`D ≤ d/s + 5 k r + 1`. -/
theorem exactOrder_le_note {D k r : ℕ} {N₀ : ℤ} {β d s γA w : ℝ} (hr : 2 ≤ r)
    (exact : ExactOrder A D) (covers : CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d)
    (dpos : 0 < d) (contains : ∀ n i : ℤ, liftLattice A y u n (n * β + i * d))
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v)
    (step : y v - y u = s) (spos : 0 < s) (gap : ((r : ℝ) - 1) * w ≤ r * s) :
    (D : ℝ) ≤ d / s + 5 * k * r + 1 := by
  have bound := exactOrder_le_of_cosetCovers exact covers dpos contains arc hu hv step spos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  -- `w ≤ 2 s`, so `2 m w / s ≤ 4 m`.
  have wLe : w ≤ 2 * s := by
    have : ((r : ℝ) - 1) * w ≤ ((r : ℝ) - 1) * (2 * s) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have m0 : (0 : ℝ) ≤ ((k * r : ℕ) : ℝ) := Nat.cast_nonneg _
  have split : (2 * ((k * r : ℕ) : ℝ) * w + d) / s = 2 * ((k * r : ℕ) : ℝ) * w / s + d / s :=
    add_div _ _ _
  have small : 2 * ((k * r : ℕ) : ℝ) * w / s ≤ 4 * ((k * r : ℕ) : ℝ) := by
    rw [div_le_iff₀ spos]
    nlinarith
  push_cast at bound split small ⊢
  linarith

end Erdos336
end

-- Erdos336Real.RegionQuotientCover
section

/-!
# From coverage in the quotient to `CosetCovers`

This is the step "Representing large `n`" of `docs/upper-bound.md` §1, up to the
density-growth lemma. Let `L = {(n, nβ + jd)}` be the lift lattice, `t = v - u`,
and `s = y v - y u = tβ + j₀d`, so `p = (t, s)` has coordinates `(t, j₀)`.

`rSums A y u r β d` is the image in `Q = ℤ × ZMod g` of the lifts of sums of `r`
members of `A`, taken relative to `u`. This is the note's `X`.
`mem_nsmul_rSums` unfolds `k • X`, the sumset of `DensityWords` and `DensityLower`:
its points are images of sums of `k r` members.

`cosetCovers_of_eventually_mem` is the bridge. Suppose `k • X` contains every point of `Q`
of height at least `H`, which is what (G2) supplies. Take a lattice point
`(n, z)` with `z` in a window of length `d` above `k r w`. For large `n` its height
`κ (n - t z / s)` is at least `H`, so its image is the image of some lifted sum of
`k r` members. The two lattice points then differ by `m p` (`quotientHom_eq_iff`).
That is `CosetCovers A y u v (k r) N₀ (k r w) d` of `RegionRepresentation`.

`coverage_of_eventually_mem` restates this in the exact form of the `coverage`
hypothesis of `OrderAtMost.lattice_inequality_of_cosetCovers`. It reads `j₀` off
the lattice shape, because `(v - u, y v - y u)` is a generator. What remains is to
show that `k • X` eventually covers `Q` for some `k ≤ latticeRepeats`.
-/

namespace Erdos336.Quotient

open Pointwise

variable {A : BasisSet} {y : ℕ → ℝ} {u v : ℕ} {t j₀ : ℤ} {β d s : ℝ}

/-- The note's `X`: images in `Q` of lifted sums of `r` members of `A`, relative to `u`. -/
def rSums (A : BasisSet) (y : ℕ → ℝ) (u r : ℕ) (t j₀ : ℤ) (β d : ℝ) :
    Set (ℤ × ZMod (torsion t j₀)) :=
  {P | ∃ xs : List ℕ, xs.length = r ∧ (∀ x ∈ xs, A x) ∧ ∃ c : ℤ × ℤ,
    c.1 = (xs.sum : ℤ) - r * u ∧ vert β d c = (xs.map y).sum - r * y u ∧ quotientHom t j₀ c = P}

/-- **The sumset `k • X`.** Its points are images of lifted sums of `k r` members. -/
theorem mem_nsmul_rSums {r : ℕ} :
    ∀ {k : ℕ} {P : ℤ × ZMod (torsion t j₀)}, P ∈ k • rSums A y u r t j₀ β d →
      P ∈ rSums A y u (k * r) t j₀ β d
  | 0, P, member => by
    rw [zero_nsmul, Set.mem_zero] at member
    subst member
    exact ⟨[], by simp, by simp, 0, by simp, by simp [vert], map_zero _⟩
  | k + 1, P, member => by
    rw [succ_nsmul] at member
    obtain ⟨P₁, mem₁, P₂, mem₂, rfl⟩ := Set.mem_add.mp member
    obtain ⟨xs, length, members, c, first, second, image⟩ := mem_nsmul_rSums mem₁
    obtain ⟨xs', length', members', c', first', second', image'⟩ := mem₂
    refine ⟨xs ++ xs', by simp [length, length', Nat.succ_mul], fun x hx => ?_, c + c', ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact members x h
      · exact members' x h
    · simp only [Prod.fst_add, List.sum_append, first, first']
      push_cast
      ring
    · unfold vert at second second' ⊢
      simp only [Prod.fst_add, Prod.snd_add, List.map_append, List.sum_append]
      push_cast at second second' ⊢
      linear_combination second + second'
    · rw [map_add, image, image']

/-- **Bridge to `CosetCovers`.** If `k • X` contains every point of `Q` of height at least
`H`, then every lattice point `(n, z)` with `n` large and `k r w ≤ z < k r w + d` is a
lifted sum of `k r` members plus a multiple of `p`. -/
theorem cosetCovers_of_eventually_mem {r k : ℕ} {w : ℝ} {H : ℤ}
    (shape : ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d)
    (dpos : 0 < d) (spos : 0 < s) (ht : t ≠ 0) (tEq : t = (v : ℤ) - u)
    (sEq : s = y v - y u) (step : s = t * β + j₀ * d)
    (eventually : ∀ P : ℤ × ZMod (torsion t j₀), H ≤ P.1 → P ∈ k • rSums A y u r t j₀ β d) :
    ∃ N₀ : ℤ, CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d := by
  have gpos : (0 : ℝ) < torsion t j₀ := by exact_mod_cast torsion_pos (j₀ := j₀) ht
  set E : ℝ := |(t : ℝ)| * (|((k * r : ℕ) : ℝ) * w| + d) / s with hE
  refine ⟨⌈d * torsion t j₀ / s * H + E⌉, fun n large z member low high => ?_⟩
  obtain ⟨j, hz⟩ := (shape n z).mp member
  -- The height of `(n, j)` is at least `H`.
  have zBound : |z| ≤ |((k * r : ℕ) : ℝ) * w| + d :=
    abs_le.mpr ⟨by linarith [neg_abs_le (((k * r : ℕ) : ℝ) * w)],
      by linarith [le_abs_self (((k * r : ℕ) : ℝ) * w)]⟩
  have shift : |(t : ℝ) * z / s| ≤ E := by
    rw [hE, abs_div, abs_mul, abs_of_pos spos]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left zBound (abs_nonneg _)) spos.le
  have nLarge : d * torsion t j₀ / s * H + E ≤ n := Int.ceil_le.mp large
  have identity := height_eq (t := t) (j₀ := j₀) spos step (n, j)
  simp only at identity
  rw [← hz] at identity
  have scale : 0 < d * torsion t j₀ / s := by positivity
  have heightLarge : H ≤ (quotientHom t j₀ (n, j)).1 := by
    have : d * torsion t j₀ / s * H ≤ d * torsion t j₀ / s * (quotientHom t j₀ (n, j)).1 := by
      linarith [le_abs_self ((t : ℝ) * z / s)]
    exact_mod_cast le_of_mul_le_mul_left this scale
  -- Its image comes from a lifted sum of `k r` members; the difference is a multiple of `p`.
  obtain ⟨xs, length, members, c, first, second, image⟩ :=
    mem_nsmul_rSums (eventually _ heightLarge)
  obtain ⟨m, diff, gap⟩ := vert_sub_of_eq ht step image.symm
  have nDiff : n - c.1 = m * t := by
    have := congrArg Prod.fst diff
    simpa using this
  refine ⟨xs, length, members, m, ?_, ?_⟩
  · rw [← tEq]
    linear_combination nDiff + first
  · unfold vert at gap second
    simp only at gap
    rw [← sEq, hz]
    push_cast at second ⊢
    linear_combination gap + second

/-- **The `coverage` hypothesis of `RegionRepresentationBound`, from coverage in `Q`.** For
every lattice shape `{(n, nβ + jd)}` with `d` a positive integer and `s = (v - u)β + j₀ d`,
suppose some `k ≤ K` makes `k • X` contain every point of `Q` of large height. Then the lift
lattice has coset coverage with `m = k r`. -/
theorem coverage_of_eventually_mem {r K : ℕ} {w : ℝ} (hu : A u) (hv : A v)
    (differ : y u < y v)
    (growth : ∀ (β : ℝ) (d : ℕ) (j₀ : ℤ), 0 < d →
      (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
      y v - y u = ((v : ℤ) - u : ℤ) * β + j₀ * d →
      ∃ k ≤ K, ∃ H : ℤ, ∀ P : ℤ × ZMod (torsion ((v : ℤ) - u) j₀), H ≤ P.1 →
        P ∈ k • rSums A y u r ((v : ℤ) - u) j₀ β d) :
    ∀ (β : ℝ) (d : ℕ), 0 < d →
      (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
      ∃ k ≤ K, ∃ N₀ : ℤ, CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d := by
  intro β d dpos shape
  have dReal : (0 : ℝ) < d := by exact_mod_cast dpos
  obtain ⟨j₀, hj₀⟩ := (shape _ _).mp (Generated.of ⟨v, hv, rfl, rfl⟩)
  have ht : ((v : ℤ) - u) ≠ 0 := by
    intro zero
    have : v = u := by omega
    subst this
    exact lt_irrefl _ differ
  obtain ⟨k, kLe, H, eventually⟩ := growth β d j₀ dpos shape hj₀
  obtain ⟨N₀, covers⟩ := cosetCovers_of_eventually_mem (k := k) (w := w) shape dReal
    (by linarith) ht rfl rfl hj₀ eventually
  exact ⟨k, kLe, N₀, covers⟩

end Erdos336.Quotient
end

-- Erdos336Real.RegionQuotientGenerate
section

/-!
# The note's `X` contains zero and generates the quotient

The density-growth lemma (G2) needs `0 ∈ X` and that every point of `Q = ℤ × ZMod g` is a
word in `X - X`, written `∃ m, P ∈ m • (X - X)` as in `DensityWords`. Here `X = rSums`, the
image of lifted sums of `r` members of `A` relative to `u`.

* `zero_mem_rSums`: `r` copies of `u` lift to `0`.
* `rSums_generates`: `a` followed by `r - 1` copies of `u`, minus `r` copies of `u`, is the
  image of the generator `(a - u, y a - y u)` of the lift lattice. Induction over
  `Generated` gives every lattice point, and `quotientHom` is onto.

The note also asks that `X` be bounded below in height. The Lean statement of (G2) has no
such hypothesis, so it is not proved here.
-/

namespace Erdos336.Quotient

open Pointwise

variable {A : BasisSet} {y : ℕ → ℝ} {u : ℕ} {t j₀ : ℤ} {β : ℝ}

/-- `r` copies of `u` lift to zero. -/
theorem zero_mem_rSums (hu : A u) (r : ℕ) (d : ℝ) :
    (0 : ℤ × ZMod (torsion t j₀)) ∈ rSums A y u r t j₀ β d :=
  ⟨List.replicate r u, by simp, fun x hx => (List.eq_of_mem_replicate hx) ▸ hu, 0,
    by simp, by simp [vert], map_zero _⟩

/-- Words in a difference set are closed under negation. -/
theorem neg_mem_nsmul_sub {G : Type*} [AddCommGroup G] {X : Set G} :
    ∀ {m : ℕ} {P : G}, P ∈ m • (X - X) → -P ∈ m • (X - X)
  | 0, P, h => by
    rw [zero_nsmul, Set.mem_zero] at h ⊢
    rw [h, neg_zero]
  | m + 1, P, h => by
    rw [succ_nsmul] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp h
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.mp hb
    exact Set.mem_add.mpr ⟨-a, neg_mem_nsmul_sub ha, x' - x, Set.sub_mem_sub hx' hx, by abel⟩

/-- **`X` generates `Q`.** Every point of `ℤ × ZMod g` is a word in `X - X`. -/
theorem rSums_generates (hu : A u) {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (dpos : 0 < d)
    (shape : ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) (ht : t ≠ 0) :
    ∀ P : ℤ × ZMod (torsion t j₀), ∃ m : ℕ,
      P ∈ m • (rSums A y u r t j₀ β d - rSums A y u r t j₀ β d) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set X := rSums A y u (r' + 1) t j₀ β d
  -- The second coordinate is determined by the first two.
  have unique : ∀ {n : ℤ} {j j' : ℤ}, (n : ℝ) * β + j * d = n * β + j' * d → j = j' := by
    intro n j j' same
    have : (j : ℝ) = j' := mul_right_cancel₀ dpos.ne' (by linarith)
    exact_mod_cast this
  have claim : ∀ n z, liftLattice A y u n z → ∀ j : ℤ, z = n * β + j * d →
      ∃ m : ℕ, quotientHom t j₀ (n, j) ∈ m • (X - X) := by
    intro n z g
    induction g with
    | of generator =>
      obtain ⟨a, ha, rfl, rfl⟩ := generator
      intro j hj
      refine ⟨1, ?_⟩
      rw [one_nsmul]
      refine Set.mem_sub.mpr ⟨_, ⟨a :: List.replicate r' u, by simp, fun x hx => ?_,
        ((a : ℤ) - u, j), ?_, ?_, rfl⟩, 0, zero_mem_rSums hu _ _, sub_zero _⟩
      · rcases List.mem_cons.mp hx with rfl | h
        · exact ha
        · exact (List.eq_of_mem_replicate h) ▸ hu
      · simp only [List.sum_cons, List.sum_replicate, smul_eq_mul]
        push_cast
        ring
      · simp only [vert, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate,
          nsmul_eq_mul]
        push_cast at hj ⊢
        linarith
    | zero =>
      intro j hj
      have : j = 0 := unique (n := 0) (by simpa using hj.symm)
      subst this
      exact ⟨0, by rw [zero_nsmul, Set.mem_zero]; exact map_zero _⟩
    | @add n z n' z' g g' ih ih' =>
      intro j hj
      obtain ⟨j₁, h₁⟩ := (shape _ _).mp g
      obtain ⟨j₂, h₂⟩ := (shape _ _).mp g'
      have jEq : j = j₁ + j₂ := unique (n := n + n') (by push_cast at hj ⊢; linarith)
      obtain ⟨m₁, mem₁⟩ := ih j₁ h₁
      obtain ⟨m₂, mem₂⟩ := ih' j₂ h₂
      refine ⟨m₁ + m₂, ?_⟩
      have split : quotientHom t j₀ (n + n', j) =
          quotientHom t j₀ (n, j₁) + quotientHom t j₀ (n', j₂) := by
        rw [← map_add, jEq]
        rfl
      rw [split, add_nsmul]
      exact Set.add_mem_add mem₁ mem₂
    | @neg n z g ih =>
      intro j hj
      obtain ⟨j₁, h₁⟩ := (shape _ _).mp g
      have jEq : j = -j₁ := unique (n := -n) (by push_cast at hj ⊢; linarith)
      obtain ⟨m, mem⟩ := ih j₁ h₁
      refine ⟨m, ?_⟩
      have flip : quotientHom t j₀ (-n, j) = -quotientHom t j₀ (n, j₁) := by
        rw [← map_neg, jEq]
        rfl
      rw [flip]
      exact neg_mem_nsmul_sub mem
  intro P
  obtain ⟨c, rfl⟩ := quotientHom_surjective ht P
  exact claim c.1 _ ((shape _ _).mpr ⟨c.2, rfl⟩) c.2 rfl
end Erdos336.Quotient
end

-- Erdos336Real.RegionQuotientDensity
section

/-!
# The density of the note's `X` in the quotient

This is \"Density in full fibers\" of `docs/upper-bound.md` §1. Let `A` have order at most
`r ≥ 5`, with lifts in an arc of width `w ≤ C/r²`, near-extremal members `u, v`
(`(r - 1) w ≤ r s` for `s = y v - y u`), and lift lattice `{(n, nβ + jd)}` with `d ≥ 1`.
Then `X = rSums` has lower uniform density at least `1/(5C)` in `Q = ℤ × ZMod g`
(`density_rSums_ge`), measured with `DensityTail.density` over full fibers.

For every large `M`, the weak cover writes `M` as a sum of `k ≤ r` members. Padding with
`r - k` copies of `u` gives a lifted `r`-sum whose first coordinate is `M - k u` and
whose vertical coordinate lies in `[-r w, r w]`. Each such coordinate comes from at most
`r + 1` values of `M`, one for each `k`. `card_le_count` then compares an integer window
of length `R_n` with a height window of length `R`. The scale `κ = s/(dg)` cancels the
torsion `g`, and

  `(R d g / s - C₁) ≤ (r + 1)(⌊2 r w / s⌋ + 1) · count X h₀ R`

for a constant `C₁` that depends on `A` but not on `R`. With `d/s ≥ r²/C` and
`(r + 1)(⌊2 r w / s⌋ + 1) ≤ 4 r²`, the window density is at least `1/(4C)` minus an error
that one large `R` makes smaller than `1/(20C)`. This uses `1/r` sums per integer with
the factor `r + 1`, which is looser than the note's `1/r` but still clears `1/(5C)`.
-/

namespace Erdos336.Quotient

variable {A : BasisSet} {y : ℕ → ℝ} {u v : ℕ}

/-- At most `3 r` lifted `r`-sums share a point of `Q`, and `(r + 1)` times that is at most
`4 r²`. -/
theorem mult_bound {r : ℕ} {s w : ℝ} (hr : 5 ≤ r) (spos : 0 < s)
    (gap : ((r : ℝ) - 1) * w ≤ r * s) :
    ((r : ℝ) + 1) * (((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1) ≤ 4 * (r : ℝ) ^ 2 := by
  have rR : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have w2s : w ≤ 2 * s := by nlinarith
  have floorBound : ((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * r := by
    have key : 2 * ((r : ℝ) * w) / s ≤ 3 * r - 1 := by
      rw [div_le_iff₀ spos]
      nlinarith
    have := Nat.floor_le_of_le (n := 3 * r - 1) (by exact_mod_cast (show
      2 * ((r : ℝ) * w) / s ≤ ((3 * r - 1 : ℕ) : ℝ) by push_cast [show 1 ≤ 3 * r by omega]; exact key))
    have cast : ((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) ≤ ((3 * r - 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [show 1 ≤ 3 * r by omega] at cast
    linarith
  have : ((r : ℝ) + 1) * (((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1) ≤ ((r : ℝ) + 1) * (3 * r) :=
    mul_le_mul_of_nonneg_left floorBound (by positivity)
  nlinarith

/-- Padding a weak-cover representation of `M` with copies of `u` gives a lifted `r`-sum
with first coordinate `M - k u` for some `k ≤ r`, vertical coordinate in `[-r w, r w]`,
and image in `X`. -/
theorem exists_padded_sum {r N₁ : ℕ} {γA w β : ℝ} {d : ℕ} {t j₀ : ℤ} (hu : A u)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w)
    (shape : ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d)
    (cover : ∀ n ≥ N₁, ∃ k ≤ r, Represents A k n) :
    ∀ M : ℕ, ∃ (k : ℕ) (c : ℤ × ℤ), N₁ ≤ M →
      k ≤ r ∧ c.1 = (M : ℤ) - k * u ∧ |vert β d c| ≤ r * w ∧
        quotientHom t j₀ c ∈ rSums A y u r t j₀ β d := by
  intro M
  by_cases large : N₁ ≤ M
  · obtain ⟨k, kLe, xs₀, length₀, sum₀, members₀⟩ := cover M large
    set xs := xs₀ ++ List.replicate (r - k) u with hxs
    have members : ∀ x ∈ xs, A x := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact members₀ x h
      · exact (List.eq_of_mem_replicate h) ▸ hu
    have length : xs.length = r := by
      simp only [hxs, List.length_append, List.length_replicate, length₀]
      omega
    have sum : xs.sum = M + (r - k) * u := by
      simp only [hxs, List.sum_append, List.sum_replicate, smul_eq_mul, sum₀]
    obtain ⟨j, hj⟩ := (shape _ _).mp (liftLattice_listSum (y := y) (u := u) members)
    rw [length] at hj
    refine ⟨k, ((xs.sum : ℤ) - r * u, j), fun _ => ⟨kLe, ?_, ?_, ?_⟩⟩
    · simp only
      rw [sum]
      push_cast [Nat.cast_sub kLe]
      ring
    · have bounds := liftSum_bounds arc hu members
      rw [length] at bounds
      have vertEq : vert β d ((xs.sum : ℤ) - r * u, j) = (xs.map y).sum - r * y u := by
        unfold vert
        exact hj.symm
      rw [vertEq]
      exact abs_le.mpr ⟨bounds.1, bounds.2⟩
    · exact ⟨xs, length, members, _, rfl, by unfold vert; exact hj.symm, rfl⟩
  · exact ⟨0, 0, fun h => absurd h large⟩

/-- The final comparison: if `Z = R G r²/C` bounds `(r + 1) Fm cR` from below up to `C₁`,
with `(r + 1) Fm ≤ 4 r²` and `C₁ ≤ R/(20 C)`, then `cR ≥ R G/(5 C)`. -/
theorem window_arith {r C R G Fm cR Z C₁ : ℝ} (Cpos : 0 < C) (rR : 5 ≤ r) (gOne : 1 ≤ G)
    (Rpos : 0 < R) (cRnonneg : 0 ≤ cR) (hZ : Z = R * G * r ^ 2 / C)
    (hA : Z - C₁ ≤ (r + 1) * Fm * cR) (mult : (r + 1) * Fm ≤ 4 * r ^ 2)
    (Rbig : 20 * C * C₁ ≤ R) :
    1 / (5 * C) * (R * G) ≤ cR := by
  have Zpos : 0 < Z := by rw [hZ]; positivity
  have hB : (r + 1) * Fm * cR ≤ 4 * r ^ 2 * cR := mul_le_mul_of_nonneg_right mult cRnonneg
  have hC : C₁ ≤ Z / 20 := by
    have small : C₁ ≤ R / (20 * C) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have e : Z / 20 = R / (20 * C) * (G * r ^ 2) := by
      rw [hZ]
      field_simp
    have rSq : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    have big : (1 : ℝ) ≤ G * r ^ 2 := one_le_mul_of_one_le_of_one_le gOne rSq
    have nonneg : (0 : ℝ) ≤ R / (20 * C) := by positivity
    rw [e]
    calc C₁ ≤ R / (20 * C) := small
      _ = R / (20 * C) * 1 := (mul_one _).symm
      _ ≤ R / (20 * C) * (G * r ^ 2) := mul_le_mul_of_nonneg_left big nonneg
  have scale : 4 * r ^ 2 * (1 / (5 * C) * (R * G)) = 4 / 5 * Z := by
    rw [hZ]
    field_simp
  by_contra below
  have lt : cR < 1 / (5 * C) * (R * G) := not_le.mp below
  have := mul_lt_mul_of_pos_left lt (show (0 : ℝ) < 4 * r ^ 2 by positivity)
  linarith

/-- **Density of `X`.** Under §1's hypotheses with `r ≥ 5`, `d(X) ≥ 1/(5C)`. -/
theorem density_rSums_ge {r : ℕ} (hr : 5 ≤ r) (order : OrderAtMost A r)
    {γA w C : ℝ} (Cpos : 0 < C) (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w)
    (wLe : w ≤ C / r ^ 2) (hu : A u) (hv : A v) (differ : y u < y v)
    (gap : ((r : ℝ) - 1) * w ≤ r * (y v - y u))
    {β : ℝ} {d : ℕ} (dpos : 0 < d)
    (shape : ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d)
    {j₀ : ℤ} (step : y v - y u = ((v : ℤ) - u : ℤ) * β + j₀ * d)
    [NeZero (torsion ((v : ℤ) - u) j₀)] :
    1 / (5 * C) ≤ Density.density (rSums A y u r ((v : ℤ) - u) j₀ β d) := by
  classical
  set t : ℤ := (v : ℤ) - u with ht_def
  set s : ℝ := y v - y u with hs
  set X := rSums A y u r t j₀ β d with hX
  have spos : 0 < s := by rw [hs]; linarith
  have ht : t ≠ 0 := by
    intro zero
    have : v = u := by omega
    subst this
    exact lt_irrefl _ differ
  have dOne : (1 : ℝ) ≤ d := by exact_mod_cast dpos
  have dRpos : (0 : ℝ) < d := by linarith
  have gOne : (1 : ℝ) ≤ torsion t j₀ := by exact_mod_cast torsion_pos (j₀ := j₀) ht
  have rR : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have sLe : s ≤ w := by rw [hs]; linarith [(arc u hu).1, (arc v hv).2]
  have wpos : 0 < w := by linarith
  -- `s r² ≤ C`, so `d / s ≥ r² / C`.
  have srC : s * (r : ℝ) ^ 2 ≤ C := by
    have wr : w * (r : ℝ) ^ 2 ≤ C := (le_div_iff₀ (by positivity)).mp wLe
    nlinarith [mul_le_mul_of_nonneg_right sLe (sq_nonneg (r : ℝ))]
  have dsBound : (r : ℝ) ^ 2 / C ≤ d / s := by
    rw [div_le_div_iff₀ Cpos spos]
    nlinarith
  have multBound := mult_bound hr spos gap
  -- Lifted `r`-sums from the weak cover.
  obtain ⟨N₁, cover⟩ := order
  have pick := exists_padded_sum (β := β) (t := t) (j₀ := j₀) hu arc shape cover
  choose kOf cOf spec using pick
  -- Constants: the scale `κ`, the edge `E`, the loss `C₁`, and the window length `R`.
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = s / (d * torsion t j₀) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = |(t : ℝ)| * (r * w) / s := ⟨_, rfl⟩
  have κpos : 0 < κ := by rw [hκ]; positivity
  have Enonneg : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 * E + 2 + r * u := ⟨_, rfl⟩
  have C₁nonneg : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈20 * C * C₁ + κ * (2 * E + 1)⌉₊ + 1 := ⟨_, rfl⟩
  have Rbig : 20 * C * C₁ + κ * (2 * E + 1) < R := by
    rw [hR]
    push_cast
    linarith [Nat.le_ceil (20 * C * C₁ + κ * (2 * E + 1))]
  have Rpos : 0 < R := by omega
  apply Density.le_density
  refine ⟨R, Rpos, Filter.eventually_atTop.mpr ⟨⌈κ * N₁⌉, fun h₀ hh => ?_⟩⟩
  have h₀big : κ * N₁ ≤ h₀ := Int.ceil_le.mp hh
  -- The integer window `[N, N + R_n)` whose heights fit in `[h₀, h₀ + R)`.
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌈(h₀ : ℝ) / κ + E⌉ := ⟨_, rfl⟩
  have NLow : (h₀ : ℝ) / κ + E ≤ N := hN ▸ Int.le_ceil _
  have NHigh : (N : ℝ) < h₀ / κ + E + 1 := hN ▸ Int.ceil_lt_add_one _
  have h₀κ : (N₁ : ℝ) ≤ h₀ / κ := by
    rw [le_div_iff₀ κpos]
    linarith
  have NgeN₁ : (N₁ : ℤ) ≤ N := by
    have : (N₁ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((h₀ : ℝ) + R) / κ - E - N := ⟨_, rfl⟩
  have Rκ : 2 * E + 1 < (R : ℝ) / κ := by
    rw [lt_div_iff₀ κpos]
    nlinarith
  have xLow : (R : ℝ) / κ - 2 * E - 1 < x := by
    rw [hx, add_div]
    linarith
  have xpos : 0 < x := by linarith
  obtain ⟨Rn, hRn⟩ : ∃ Rn : ℕ, Rn = ⌈x⌉₊ - 1 := ⟨_, rfl⟩
  have ceilOne : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr xpos
  have RnCast : (Rn : ℝ) = ⌈x⌉₊ - 1 := by
    rw [hRn, Nat.cast_sub ceilOne]
    simp
  have RnLt : (Rn : ℝ) < x := by
    have := Nat.ceil_lt_add_one xpos.le
    linarith
  have RnGe : x - 1 ≤ Rn := by
    have := Nat.le_ceil x
    linarith
  have start : (h₀ : ℝ) ≤ s / (d * torsion t j₀) * (N - |(t : ℝ)| * (r * w) / s) := by
    rw [← hκ, ← hE]
    have h' : (h₀ : ℝ) / κ ≤ N - E := by linarith
    rw [div_le_iff₀ κpos] at h'
    linarith
  have finish : s / (d * torsion t j₀) * (N + Rn + |(t : ℝ)| * (r * w) / s) < h₀ + R := by
    rw [← hκ, ← hE]
    have h' : (N : ℝ) + Rn + E < ((h₀ : ℝ) + R) / κ := by linarith
    rw [lt_div_iff₀ κpos] at h'
    linarith
  -- The sums that land in that window.
  set Ms := Finset.Ico (N.toNat + r * u) (N.toNat + Rn) with hMs
  set F := Ms.image cOf with hF
  have inside : ∀ c ∈ F, N ≤ c.1 ∧ c.1 < N + Rn ∧ |vert β d c| ≤ r * w ∧
      quotientHom t j₀ c ∈ X := by
    intro c hc
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hc
    rw [hMs, Finset.mem_Ico] at hM
    have M1 : (N.toNat : ℤ) + r * u ≤ M := by exact_mod_cast hM.1
    have M2 : (M : ℤ) < N.toNat + Rn := by exact_mod_cast hM.2
    obtain ⟨kLe, first, bound, mem⟩ := spec M (by omega)
    have ku : (kOf M : ℤ) * u ≤ r * u := by exact_mod_cast Nat.mul_le_mul_right u kLe
    have kuNonneg : (0 : ℤ) ≤ (kOf M : ℤ) * u := by positivity
    refine ⟨?_, ?_, bound, mem⟩ <;> rw [first] <;> omega
  have countBound := card_le_count ht dRpos spos step X start finish F inside
  have fibers : Ms.card ≤ (r + 1) * F.card := by
    refine Finset.card_le_mul_card_image Ms (r + 1) fun c _ => ?_
    calc (Ms.filter fun M => cOf M = c).card ≤ (Finset.range (r + 1)).card := by
          refine Finset.card_le_card_of_injOn kOf (fun M hM => ?_) (fun M hM M' hM' same => ?_)
          · rw [Finset.mem_coe, Finset.mem_filter, hMs, Finset.mem_Ico] at hM
            have M1 : (N.toNat : ℤ) + r * u ≤ M := by exact_mod_cast hM.1.1
            have := (spec M (by omega)).1
            rw [Finset.mem_coe, Finset.mem_range]
            omega
          · rw [Finset.mem_coe, Finset.mem_filter, hMs, Finset.mem_Ico] at hM hM'
            have M1 : (N.toNat : ℤ) + r * u ≤ M := by exact_mod_cast hM.1.1
            have M1' : (N.toNat : ℤ) + r * u ≤ M' := by exact_mod_cast hM'.1.1
            have first := (spec M (by omega)).2.1
            have first' := (spec M' (by omega)).2.1
            rw [hM.2] at first
            rw [hM'.2, ← same] at first'
            have : (M : ℤ) = M' := by linarith
            exact_mod_cast this
      _ = r + 1 := Finset.card_range _
  have MsCard : Rn ≤ Ms.card + r * u := by
    rw [hMs, Nat.card_Ico]
    omega
  have natChain : Rn ≤ (r + 1) * ((⌊2 * ((r : ℝ) * w) / s⌋₊ + 1) *
      Density.count X h₀ R) + r * u :=
    MsCard.trans (Nat.add_le_add_right (fibers.trans (Nat.mul_le_mul_left _ countBound)) _)
  have realChain : (Rn : ℝ) ≤ ((r : ℝ) + 1) * ((((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1) *
      (Density.count X h₀ R : ℝ)) + r * u := by
    exact_mod_cast natChain
  -- The window density.
  rw [Density.le_window_iff Rpos, ZMod.card]
  set cR : ℝ := (Density.count X h₀ R : ℝ) with hcR
  set G : ℝ := (torsion t j₀ : ℝ) with hG
  set Fm : ℝ := ((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1 with hFm
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = R * G * (r : ℝ) ^ 2 / C := ⟨_, rfl⟩
  have cRnonneg : 0 ≤ cR := by rw [hcR]; positivity
  have RκZ : Z ≤ (R : ℝ) / κ := by
    have e1 : (R : ℝ) / κ = (R * G) * (d / s) := by
      rw [hκ, hG]
      field_simp
    have e2 : Z = (R * G) * ((r : ℝ) ^ 2 / C) := by
      rw [hZ]
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left dsBound (by positivity)
  have hA : Z - C₁ ≤ ((r : ℝ) + 1) * Fm * cR := by
    rw [hC₁]
    linarith [realChain, RnGe, xLow, RκZ]
  have edge : 0 ≤ κ * (2 * E + 1) := mul_nonneg κpos.le (by linarith)
  exact window_arith Cpos rR gOne (by exact_mod_cast Rpos) cRnonneg hZ hA multBound
    (by linarith)

end Erdos336.Quotient
end

-- Erdos336Real.DensityWords
section

/-!
# Short words fill a dense set of lags

This file formalizes Lemma 3 of `docs/density-growth.md`.

Word length is expressed through sumsets: with `D = X - X`, an element `g` has word length at
most `ℓ` exactly when `g ∈ ℓ • D`. Since `0 ∈ X`, the sets `ℓ • D` increase with `ℓ`, and `X`
generates the group exactly when every `g` lies in some `ℓ • D`.

The note takes the even-indexed points of a geodesic. Here it is enough to take points of
*exact* word length `0, 2, 4, …, 2M - 2`. They exist by stepping down one letter at a time from
any point of larger length, and two of them at lengths `2i < 2k` have disjoint translates of
`X`, because an overlap would put the second at length at most `2i + 1`.
-/

namespace Erdos336.Density

open Finset Pointwise

section Words

variable {G : Type*} [AddCommGroup G]

/-- `p` has word length exactly `k` for the generating set `D`. -/
def ExactLength (D : Set G) (k : ℕ) (p : G) : Prop :=
  p ∈ k • D ∧ ∀ j < k, p ∉ j • D

/-- Dropping the last letter of a word of exact length `k + 1` leaves exact length `k`. -/
theorem ExactLength.exists_pred {D : Set G} {k : ℕ} {q : G}
    (hq : ExactLength D (k + 1) q) : ∃ p, ExactLength D k p := by
  have hmem := hq.1
  rw [succ_nsmul] at hmem
  obtain ⟨p, hp, d, hd, rfl⟩ := Set.mem_add.mp hmem
  refine ⟨p, hp, fun j hj hpj => hq.2 (j + 1) (by omega) ?_⟩
  rw [succ_nsmul]
  exact Set.add_mem_add hpj hd

/-- Every length below an attained exact length is attained. -/
theorem ExactLength.exists_of_le {D : Set G} {m : ℕ} {q : G}
    (hq : ExactLength D m q) {k : ℕ} (hk : k ≤ m) : ∃ p, ExactLength D k p := by
  obtain ⟨i, rfl⟩ : ∃ i, m = k + i := ⟨m - k, by omega⟩
  clear hk
  induction i generalizing q with
  | zero => exact ⟨q, hq⟩
  | succ i ih =>
    obtain ⟨p, hp⟩ := hq.exists_pred
    exact ih hp

/-- If some element needs more than `n` letters, every length up to `n` is attained. -/
theorem exists_exactLength {D : Set G} (h0 : (0 : G) ∈ D) (hgen : ∀ g : G, ∃ m : ℕ, g ∈ m • D)
    {n : ℕ} {g : G} (hg : g ∉ n • D) {k : ℕ} (hk : k ≤ n) : ∃ p, ExactLength D k p := by
  classical
  have hex := hgen g
  have hm : ExactLength D (Nat.find hex) g :=
    ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hnm : n < Nat.find hex := by
    by_contra h
    exact hg (Set.nsmul_subset_nsmul_right h0 (not_lt.mp h) (Nat.find_spec hex))
  exact hm.exists_of_le (by omega)

theorem mem_vadd_iff {p a : G} {X : Set G} : a ∈ p +ᵥ X ↔ a - p ∈ X := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

variable {X : Set G}

theorem zero_mem_sub (hX0 : (0 : G) ∈ X) : (0 : G) ∈ X - X := by
  simpa using Set.sub_mem_sub hX0 hX0

/-- A translate of `X` by an element of length `ℓ` consists of elements of length `ℓ + 1`. -/
theorem vadd_subset_nsmul (hX0 : (0 : G) ∈ X) {ℓ : ℕ} {p : G} (hp : p ∈ ℓ • (X - X)) :
    p +ᵥ X ⊆ (ℓ + 1) • (X - X) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [succ_nsmul]
  exact Set.add_mem_add hp (by simpa using Set.sub_mem_sub hx hX0)

/-- Translates of `X` by elements of exact lengths `2i < 2k` are disjoint. -/
theorem disjoint_vadd_of_exactLength {i k : ℕ} {p q : G} (hik : i < k)
    (hp : ExactLength (X - X) (2 * i) p) (hq : ExactLength (X - X) (2 * k) q) :
    Disjoint (p +ᵥ X) (q +ᵥ X) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
  apply hq.2 (2 * i + 1) (by omega)
  have : q = p + (x - x') := by
    simp only [vadd_eq_add] at he
    rw [add_sub, ← he]
    abel
  rw [this, succ_nsmul]
  exact Set.add_mem_add hp.1 (Set.sub_mem_sub hx hx')

/-- **Lemma 3, word part.** Either every element has length at most `2M - 1`, or there are `M`
pairwise disjoint translates of `X` consisting of elements of length at most `2M - 1`. -/
theorem lemma3_words (hX0 : (0 : G) ∈ X) (hgen : ∀ g : G, ∃ m : ℕ, g ∈ m • (X - X)) (M : ℕ) :
    (∀ g : G, g ∈ (2 * M - 1) • (X - X)) ∨
      ∃ p : Fin M → G, (Pairwise fun i j => Disjoint (p i +ᵥ X) (p j +ᵥ X)) ∧
        ∀ i, p i +ᵥ X ⊆ (2 * M - 1) • (X - X) := by
  have h0 := zero_mem_sub hX0
  by_cases hall : ∀ g : G, g ∈ (2 * M - 2) • (X - X)
  · exact Or.inl fun g => Set.nsmul_subset_nsmul_right h0 (by omega) (hall g)
  · push Not at hall
    obtain ⟨g, hg⟩ := hall
    have hex : ∀ i : Fin M, ∃ p, ExactLength (X - X) (2 * (i : ℕ)) p := fun i =>
      exists_exactLength h0 hgen hg (by omega)
    choose p hp using hex
    refine Or.inr ⟨p, fun i j hij => ?_, fun i => ?_⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact disjoint_vadd_of_exactLength h (hp i) (hp j)
      · exact (disjoint_vadd_of_exactLength h (hp j) (hp i)).symm
    · exact (vadd_subset_nsmul hX0 (hp i).1).trans
        (Set.nsmul_subset_nsmul_right h0 (by omega))

end Words

section Counting

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- Translation moves fibers: the fiber of `p + X` at height `k` is that of `X` at `k - p.1`. -/
theorem fiber_vadd (p : ℤ × T) (X : Set (ℤ × T)) (k : ℤ) :
    fiber (p +ᵥ X) k = fiber X (k - p.1) := by
  classical
  obtain ⟨h, f⟩ := p
  unfold fiber
  refine card_nbij' (fun t => t - f) (fun u => u + f) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, mem_vadd_iff,
      Prod.mk_sub_mk] at ht ⊢
    exact ht
  · intro u hu
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, mem_vadd_iff,
      Prod.mk_sub_mk, add_sub_cancel_right] at hu ⊢
    exact hu
  · intro t _
    simp
  · intro u _
    simp

theorem count_vadd (p : ℤ × T) (X : Set (ℤ × T)) (n : ℤ) (R : ℕ) :
    count (p +ᵥ X) n R = count X (n - p.1) R := by
  unfold count
  refine sum_congr rfl fun i _ => ?_
  rw [fiber_vadd]
  congr 1
  ring

/-- **Lemma 3.** Let `0 ∈ X` and let `X` generate `ℤ × T`. For each `M` and `η > 0` there is a
set `U` of elements of word length at most `2M - 1` that fills the lag band `[0, R) × T` to
density at least `min(1, M d(X)) - η` once `R` is large. -/
theorem exists_short_lags [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ U : Set (ℤ × T), U ⊆ (2 * M - 1) • (X - X) ∧ ∃ R₁ : ℕ, ∀ R, R₁ ≤ R →
      (min 1 (M * density X) - η) * (R * Fintype.card T) ≤ count U 0 R := by
  have hm0 : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
  have hd0 := density_nonneg X
  have hd1 := density_le_one X
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨∅, Set.empty_subset _, 0, fun R _ => ?_⟩
    have : (min 1 ((0 : ℕ) * density X) - η) * (R * Fintype.card T) ≤ 0 := by
      simp only [Nat.cast_zero, zero_mul, min_eq_right zero_le_one, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact this.trans (Nat.cast_nonneg _)
  rcases lemma3_words hX0 hgen M with hall | ⟨p, hdisj, hsub⟩
  · -- Case B: every element is short, so the lags fill the band.
    refine ⟨Set.univ, fun g _ => hall g, 0, fun R _ => ?_⟩
    rw [count_univ]
    push_cast
    have : min 1 (M * density X) - η ≤ 1 := by linarith [min_le_left 1 (M * density X)]
    nlinarith [mul_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) hm0]
  -- Case A: `M` disjoint translates of `X`.
  refine ⟨⋃ i, p i +ᵥ X, Set.iUnion_subset hsub, ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hηM : 0 < η / (2 * M) := by positivity
  obtain ⟨R₀, hR₀, N₀, hP⟩ := density_sub_le_window X hηM
  set C₀ : ℕ := univ.sup fun i => (p i).1.natAbs
  have hC : ∀ i, -(C₀ : ℤ) ≤ (p i).1 ∧ (p i).1 ≤ C₀ := fun i => by
    have h1 : (p i).1.natAbs ≤ C₀ := le_sup (f := fun i => (p i).1.natAbs) (mem_univ i)
    have h2 : |(p i).1| ≤ C₀ := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact abs_le.mp h2
  set E : ℕ := 2 * C₀ + N₀.natAbs
  have hN : N₀ ≤ (N₀.natAbs : ℤ) := Int.le_natAbs
  refine ⟨R₀ + E + ⌈2 * M * E / η⌉₊, fun R hR => ?_⟩
  set R' := R - E with hR'def
  have hRR' : R' + E = R := Nat.sub_add_cancel (by omega)
  set s : ℤ := max N₀ C₀
  -- Each translate's count covers a tail window of `X` of length `R' = R - E`.
  have hcount : M * count X s R' ≤ count (⋃ i, p i +ᵥ X) 0 R := by
    rw [count_iUnion _ hdisj]
    calc M * count X s R' = ∑ _i : Fin M, count X s R' := by simp
      _ ≤ ∑ i, count (p i +ᵥ X) 0 R := sum_le_sum fun i _ => by
        rw [count_vadd]
        have := hC i
        apply count_le_of_subwindow <;> omega
  have hw := (le_window_iff (by omega : 0 < R') _).mp
    (hP R' (by omega) s (le_max_left _ _))
  -- Arithmetic: `(min 1 (M d) - η) R ≤ (M d - η/2) R'`.
  have hceil : 2 * M * E / η ≤ (R' : ℝ) := by
    have : (⌈2 * M * E / η⌉₊ : ℝ) ≤ R' := by exact_mod_cast (by omega : ⌈2 * M * E / η⌉₊ ≤ R')
    exact (Nat.le_ceil _).trans this
  have hME : 2 * M * E ≤ η * R' := by
    rw [div_le_iff₀ hη] at hceil
    linarith
  have hRreal : (R : ℝ) = R' + E := by exact_mod_cast hRR'.symm
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hdE : (M : ℝ) * density X * E ≤ M * E := by
    have := mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ M * E)
    nlinarith
  have key : (min 1 (M * density X) - η) * R ≤ (M * density X - η / 2) * R' := by
    have hmin : min 1 (M * density X) - η ≤ M * density X - η := by
      linarith [min_le_right 1 (M * density X)]
    calc (min 1 (M * density X) - η) * R ≤ (M * density X - η) * R :=
          mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg R)
      _ ≤ (M * density X - η / 2) * R' := by
        rw [hRreal]
        nlinarith [mul_nonneg hη.le hE0]
  have hhalf : (M : ℝ) * (η / (2 * M)) = η / 2 := by field_simp
  calc (min 1 (M * density X) - η) * (R * Fintype.card T)
      = ((min 1 (M * density X) - η) * R) * Fintype.card T := by ring
    _ ≤ ((M * density X - η / 2) * R') * Fintype.card T := mul_le_mul_of_nonneg_right key hm0
    _ = M * ((density X - η / (2 * M)) * (R' * Fintype.card T)) := by rw [← hhalf]; ring
    _ ≤ M * count X s R' := mul_le_mul_of_nonneg_left hw hMr.le
    _ ≤ count (⋃ i, p i +ᵥ X) 0 R := by exact_mod_cast hcount

end Counting

end Erdos336.Density
end

-- Erdos336Real.DensityLower
section

/-!
# The correlation lower bound

This file formalizes Lemma 4 of `docs/density-growth.md`.

Fix layers `Y ⊆ Y'` with `x + Y ⊆ Y'` for every `x ∈ X`, and a window `[u, u + S) × T`. The
correlation of `Y` at a lag `g` is the count of `Y ∩ (g + Y)` in the window. Lemma 4 bounds it
below by the count of `Y`, minus `ℓ` times the window's increment `count Y' - count Y`, minus an
edge term, when `g` is a word of length `ℓ` in letters `x - x'` with `x, x' ∈ X` of height at
most `C`.

The proof differs from the note in one respect: it bounds only the part of `Y` that `g + Y`
misses, one letter at a time, instead of a symmetric difference. Moving by one letter `x - x'`
loses at most `count (Y' \ (x + Y))`, which is the window increment up to edges, because
`x' + Y ⊆ Y'`. The main term is then `ℓ` times the increment, matching the note's `2MΔ` at
`ℓ ≤ 2M`, and the edge term is `5 ℓ² C |T|`.
-/

namespace Erdos336.Density

open Finset Pointwise

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- The elements of `X` of height at most `C`, used as letters of bounded height. -/
def letters (X : Set (ℤ × T)) (C : ℕ) : Set (ℤ × T) :=
  {x | x ∈ X ∧ |x.1| ≤ C}

omit [Fintype T] [AddCommGroup T] in
theorem letters_subset (X : Set (ℤ × T)) (C : ℕ) : letters X C ⊆ X := fun _ h => h.1

omit [Fintype T] [AddCommGroup T] in
theorem letters_mono (X : Set (ℤ × T)) {C C' : ℕ} (h : C ≤ C') : letters X C ⊆ letters X C' :=
  fun _ hx => ⟨hx.1, hx.2.trans (by exact_mod_cast h)⟩

omit [Fintype T] in
/-- Every word in `X - X` uses letters of some bounded height. -/
theorem exists_letters_bound (X : Set (ℤ × T)) :
    ∀ ℓ : ℕ, ∀ g ∈ ℓ • (X - X), ∃ C : ℕ, g ∈ ℓ • (letters X C - letters X C) := by
  intro ℓ
  induction ℓ with
  | zero => exact fun g hg => ⟨0, by simpa using hg⟩
  | succ ℓ ih =>
    intro g hg
    rw [succ_nsmul] at hg
    obtain ⟨h, hh, d, hd, rfl⟩ := Set.mem_add.mp hg
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.mp hd
    obtain ⟨C, hC⟩ := ih h hh
    refine ⟨max C (max x.1.natAbs x'.1.natAbs), ?_⟩
    rw [succ_nsmul]
    refine Set.add_mem_add (Set.nsmul_subset_nsmul_left
      (Set.sub_subset_sub (letters_mono X (le_max_left _ _))
        (letters_mono X (le_max_left _ _))) hC) (Set.sub_mem_sub ⟨hx, ?_⟩ ⟨hx', ?_⟩)
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)

omit [Fintype T] in
/-- Finitely many words share one bound on the height of their letters: the note's `C(R)`. -/
theorem exists_letters_bound_finset (X : Set (ℤ × T)) (ℓ : ℕ) (F : Finset (ℤ × T))
    (hF : ∀ g ∈ F, g ∈ ℓ • (X - X)) :
    ∃ C : ℕ, ∀ g ∈ F, g ∈ ℓ • (letters X C - letters X C) := by
  classical
  choose! C hC using fun g hg => exists_letters_bound X ℓ g (hF g hg)
  refine ⟨F.sup C, fun g hg => Set.nsmul_subset_nsmul_left
    (Set.sub_subset_sub (letters_mono X (le_sup hg)) (letters_mono X (le_sup hg))) (hC g hg)⟩

omit [Fintype T] in
/-- A word of length `ℓ` in letters of height at most `C` has height at most `2 ℓ C`. -/
theorem abs_fst_le_of_mem_letters {X : Set (ℤ × T)} {C : ℕ} :
    ∀ ℓ : ℕ, ∀ g ∈ ℓ • (letters X C - letters X C), |g.1| ≤ 2 * ℓ * C := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro g hg
    rw [zero_nsmul, Set.mem_zero] at hg
    simp [hg]
  | succ ℓ ih =>
    intro g hg
    rw [succ_nsmul] at hg
    obtain ⟨h, hh, d, hd, rfl⟩ := Set.mem_add.mp hg
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.mp hd
    have hh' := abs_le.mp (ih h hh)
    have h1 := abs_le.mp hx.2
    have h2 := abs_le.mp hx'.2
    simp only [Prod.fst_add, Prod.fst_sub]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One letter: moving `p + Y` by `x - x'` loses at most the count of `Y'` outside `x + Y`,
read in a shifted window. -/
theorem count_vadd_diff_step {Y Y' : Set (ℤ × T)} {x x' : ℤ × T} (hx : x +ᵥ Y ⊆ Y')
    (hx' : x' +ᵥ Y ⊆ Y') (p : ℤ × T) (w : ℤ) (S : ℕ) :
    (count ((p +ᵥ Y) \ ((p + (x - x')) +ᵥ Y)) w S : ℤ) ≤
      count Y' (w - p.1 + x'.1) S - count Y (w - p.1 + x'.1 - x.1) S := by
  have hset : (p +ᵥ Y) \ ((p + (x - x')) +ᵥ Y) = (p - x') +ᵥ ((x' +ᵥ Y) \ (x +ᵥ Y)) := by
    ext a
    simp only [Set.mem_sdiff, mem_vadd_iff]
    rw [show a - (p - x') - x' = a - p by abel,
      show a - (p - x') - x = a - (p + (x - x')) by abel]
  rw [hset, count_vadd, Prod.fst_sub, show w - (p.1 - x'.1) = w - p.1 + x'.1 by ring]
  set v := w - p.1 + x'.1
  have hsub : (x' +ᵥ Y) \ (x +ᵥ Y) ⊆ Y' \ (x +ᵥ Y) := Set.sdiff_subset_sdiff_left hx'
  have h1 := count_mono hsub v S
  have h2 := count_diff_add_inter Y' (x +ᵥ Y) v S
  rw [Set.inter_eq_right.mpr hx, count_vadd] at h2
  have : count ((x' +ᵥ Y) \ (x +ᵥ Y)) v S + count Y (v - x.1) S ≤ count Y' v S := by omega
  omega

/-- A chain of letters: the part of `Y` that `g + Y` misses is at most `ℓ` window increments
plus an edge term, for a word `g` of length `ℓ`. -/
theorem count_diff_vadd_le {X Y Y' : Set (ℤ × T)} (hXY : ∀ x ∈ X, x +ᵥ Y ⊆ Y') (C : ℕ)
    (u : ℤ) (S : ℕ) :
    ∀ ℓ : ℕ, ∀ g ∈ ℓ • (letters X C - letters X C),
      (count (Y \ (g +ᵥ Y)) u S : ℤ) ≤
        ℓ * ((count Y' u S : ℤ) - count Y u S) + 5 * ℓ ^ 2 * C * Fintype.card T := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro g hg
    rw [zero_nsmul, Set.mem_zero] at hg
    simp [hg]
  | succ ℓ ih =>
    intro g hg
    have hgen := hg
    rw [succ_nsmul] at hgen
    obtain ⟨h, hh, d, hd, rfl⟩ := Set.mem_add.mp hgen
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.mp hd
    -- Split at `h + Y`.
    have hsplit : Y \ ((h + (x - x')) +ᵥ Y) ⊆
        (Y \ (h +ᵥ Y)) ∪ ((h +ᵥ Y) \ ((h + (x - x')) +ᵥ Y)) := by
      intro a ha
      by_cases hb : a ∈ h +ᵥ Y
      · exact Or.inr ⟨hb, ha.2⟩
      · exact Or.inl ⟨ha.1, hb⟩
    have hcount := (count_mono hsplit u S).trans (count_union_le _ _ u S)
    have hIH := ih h hh
    have hstep := count_vadd_diff_step (hXY x (letters_subset X C hx))
      (hXY x' (letters_subset X C hx')) h u S
    -- Move the step's shifted windows back to `u`.
    set m : ℤ := (Fintype.card T : ℤ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hH := abs_fst_le_of_mem_letters ℓ h hh
    have hH' := abs_le.mp hH
    have hx1 := abs_le.mp hx.2
    have hx'1 := abs_le.mp hx'.2
    have s1 := abs_count_sub_count_le Y' u (u - h.1 + x'.1) S
    have s2 := abs_count_sub_count_le Y u (u - h.1 + x'.1 - x.1) S
    have d1 : |u - h.1 + x'.1 - u| ≤ (2 * ℓ + 1) * C := by
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have d2 : |u - h.1 + x'.1 - x.1 - u| ≤ (2 * ℓ + 2) * C := by
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have e1 := mul_le_mul_of_nonneg_right d1 hm
    have e2 := mul_le_mul_of_nonneg_right d2 hm
    rw [abs_le] at s1 s2
    have hC0 : (0 : ℤ) ≤ C * m := mul_nonneg (Nat.cast_nonneg _) hm
    have hℓ0 : (0 : ℤ) ≤ ℓ := Nat.cast_nonneg _
    have hcount' : (count (Y \ ((h + (x - x')) +ᵥ Y)) u S : ℤ) ≤
        count (Y \ (h +ᵥ Y)) u S + count ((h +ᵥ Y) \ ((h + (x - x')) +ᵥ Y)) u S := by
      exact_mod_cast hcount
    push_cast
    nlinarith [mul_nonneg hℓ0 hC0]

/-- **Lemma 4.** For a word `g` of length `ℓ` in letters of height at most `C`, the correlation
`count (Y ∩ (g + Y))` in the window `[u, u + S)` is at least `count Y` minus `ℓ` window
increments minus `5 ℓ² C |T|`. -/
theorem count_inter_vadd_ge {X Y Y' : Set (ℤ × T)} (hXY : ∀ x ∈ X, x +ᵥ Y ⊆ Y') {C ℓ : ℕ}
    {g : ℤ × T} (hg : g ∈ ℓ • (letters X C - letters X C)) (u : ℤ) (S : ℕ) :
    (count Y u S : ℤ) - ℓ * ((count Y' u S : ℤ) - count Y u S) -
        5 * ℓ ^ 2 * C * Fintype.card T ≤ count (Y ∩ (g +ᵥ Y)) u S := by
  have h1 := count_diff_vadd_le hXY C u S ℓ g hg
  have h2 := count_diff_add_inter Y (g +ᵥ Y) u S
  have h2' : (count (Y \ (g +ᵥ Y)) u S : ℤ) + count (Y ∩ (g +ᵥ Y)) u S = count Y u S := by
    exact_mod_cast h2
  linarith

end Erdos336.Density
end

-- Erdos336Real.DensityUpper
section

/-!
# The correlation upper bound

This file formalizes Lemma 5 of `docs/density-growth.md`: averaged over the band of lags
`[0, R) × T`, the correlation of `Y` in the window `[u, u + S)` is at most `a² + √V`, where `a`
is the density of `Y` in the window and `V` is the variance of its `R`-scale densities.

The proof has two steps.

* Double counting (`sum_count_inter_vadd`): each element of `Y` at height `n` is counted once
  for every lag `g` with `y - g ∈ Y`, and those `y - g` fill the window `[n + 1 - R, n + 1)`.
* Cauchy–Schwarz against the fiber densities, which lie in `[0, 1]`.

The variance here, `lagVariance`, averages over the window starts `u + k + 1 - R` for `k < S`,
which are exactly the windows the double counting produces. The note's `V` averages over the
starts in `[u, u + S - R]` and adds `R / S` for the `R - 1` starts that differ; this version
needs no such correction.
-/

namespace Erdos336.Density

open Finset Pointwise

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- Summing over the lags `(i, f)` with `f ∈ T` multiplies two fibers. -/
theorem sum_fiber_inter_vadd (Y : Set (ℤ × T)) (i n : ℤ) :
    ∑ f : T, fiber (Y ∩ ((i, f) +ᵥ Y)) n = fiber Y n * fiber Y (n - i) := by
  classical
  simp only [fiber_eq_card, card_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : (n, t) ∈ Y
  · simp only [Set.mem_inter_iff, mem_vadd_iff, Prod.mk_sub_mk, ht, true_and, if_true,
      one_mul]
    exact Fintype.sum_equiv (Equiv.subLeft t) _ _ fun f => rfl
  · simp [Set.mem_inter_iff, ht]

omit [AddCommGroup T] in
/-- The fibers at heights `n, n - 1, …, n - R + 1` fill the window `[n + 1 - R, n + 1)`. -/
theorem sum_fiber_sub (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) :
    ∑ i ∈ range R, fiber Y (n - i) = count Y (n + 1 - R) R := by
  rw [count]
  refine (sum_range_reflect (fun i => fiber Y (n - i)) R).symm.trans
    (sum_congr rfl fun j hj => ?_)
  rw [mem_range] at hj
  congr 1
  omega

/-- **Double counting.** The correlations over the band of lags `[0, R) × T` add up to the
fibers of `Y` in the window, each weighted by the count of `Y` in the `R` heights at or below
it. -/
theorem sum_count_inter_vadd (Y : Set (ℤ × T)) (u : ℤ) (S R : ℕ) :
    ∑ i ∈ range R, ∑ f : T, count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S =
      ∑ k ∈ range S, fiber Y (u + k) * count Y (u + k + 1 - R) R := by
  simp only [count]
  calc ∑ i ∈ range R, ∑ f : T, ∑ k ∈ range S, fiber (Y ∩ (((i : ℤ), f) +ᵥ Y)) (u + k)
      = ∑ i ∈ range R, ∑ k ∈ range S, ∑ f : T, fiber (Y ∩ (((i : ℤ), f) +ᵥ Y)) (u + k) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range S, ∑ i ∈ range R, ∑ f : T, fiber (Y ∩ (((i : ℤ), f) +ᵥ Y)) (u + k) :=
        sum_comm
    _ = ∑ k ∈ range S, fiber Y (u + k) * ∑ i ∈ range R, fiber Y (u + k - i) := by
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun i _ => sum_fiber_inter_vadd Y i (u + k)
    _ = ∑ k ∈ range S, fiber Y (u + k) * ∑ i ∈ range R, fiber Y (u + k + 1 - R + i) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← count, ← sum_fiber_sub]

/-- The variance of the `R`-scale densities of `Y` over the starts `u + k + 1 - R`, `k < S`,
around the density of `Y` in the window `[u, u + S)`. -/
noncomputable def lagVariance (Y : Set (ℤ × T)) (u : ℤ) (S R : ℕ) : ℝ :=
  (∑ k ∈ range S, (window Y (u + k + 1 - R) R - window Y u S) ^ 2) / S

omit [AddCommGroup T] in
theorem lagVariance_nonneg (Y : Set (ℤ × T)) (u : ℤ) (S R : ℕ) : 0 ≤ lagVariance Y u S R := by
  unfold lagVariance
  positivity

/-- **Lemma 5.** Averaged over the band of lags `[0, R) × T`, the correlation density of `Y` in
the window `[u, u + S)` is at most `a² + √V`. -/
theorem avg_corr_le [Nonempty T] (Y : Set (ℤ × T)) (u : ℤ) {S R : ℕ} (hS : 0 < S) (hR : 0 < R) :
    (∑ i ∈ range R, ∑ f : T, (count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S : ℝ)) /
        ((R * Fintype.card T) * (S * Fintype.card T)) ≤
      window Y u S ^ 2 + √(lagVariance Y u S R) := by
  set m : ℝ := (Fintype.card T : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set a := window Y u S
  set b : ℕ → ℝ := fun k => fiber Y (u + k)
  set β : ℕ → ℝ := fun k => window Y (u + k + 1 - R) R
  set V := lagVariance Y u S R
  have hb0 : ∀ k, 0 ≤ b k := fun k => Nat.cast_nonneg _
  have hbm : ∀ k, b k ≤ m := fun k => Nat.cast_le.mpr (fiber_le Y (u + k))
  -- The sum of fibers is the window count.
  have hsumb : ∑ k ∈ range S, b k = a * (S * m) := by
    have : (count Y u S : ℝ) = a * (S * m) := by
      simp only [a, m, window]
      field_simp
    rw [← this, count]
    push_cast
    rfl
  -- Rewrite the left side through the double counting.
  have hcount : ∀ k : ℕ, (count Y (u + k + 1 - R) R : ℝ) = β k * (R * m) := fun k => by
    simp only [β, m, window]
    field_simp
  have hLHS : (∑ i ∈ range R, ∑ f : T, (count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S : ℝ)) =
      (R * m) * ∑ k ∈ range S, b k * β k := by
    have := sum_count_inter_vadd Y u S R
    have h' : (∑ i ∈ range R, ∑ f : T, (count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S : ℝ)) =
        ∑ k ∈ range S, b k * (count Y (u + k + 1 - R) R : ℝ) := by
      have h'' := congrArg (Nat.cast : ℕ → ℝ) this
      push_cast at h''
      exact h''
    rw [h', mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hcount]
    ring
  -- Split off the mean and bound the rest by Cauchy–Schwarz.
  set Xs := ∑ k ∈ range S, b k * (β k - a)
  have hsplit : ∑ k ∈ range S, b k * β k = a * (a * (S * m)) + Xs := by
    simp only [Xs, mul_sub, sum_sub_distrib, ← sum_mul, hsumb]
    ring
  have hb2 : ∑ k ∈ range S, b k ^ 2 ≤ S * m ^ 2 := by
    calc ∑ k ∈ range S, b k ^ 2 ≤ ∑ _k ∈ range S, m ^ 2 :=
          sum_le_sum fun k _ => pow_le_pow_left₀ (hb0 k) (hbm k) 2
      _ = S * m ^ 2 := by simp
  have hV : ∑ k ∈ range S, (β k - a) ^ 2 = S * V := by
    simp only [V, lagVariance, β, a]
    field_simp
  have hCS : Xs ^ 2 ≤ (S * m) ^ 2 * V := by
    calc Xs ^ 2 ≤ (∑ k ∈ range S, b k ^ 2) * ∑ k ∈ range S, (β k - a) ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (S * m ^ 2) * (S * V) := by
          rw [hV]
          exact mul_le_mul_of_nonneg_right hb2 (by positivity [lagVariance_nonneg Y u S R])
      _ = (S * m) ^ 2 * V := by ring
  have hX : Xs ≤ S * m * √V := by
    have h1 := Real.abs_le_sqrt hCS
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h1
    exact (le_abs_self _).trans h1
  rw [hLHS, hsplit, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ R * m)]

end Erdos336.Density
end

-- Erdos336Real.DensityIncrement
section

/-!
# The increment inside one window

This file formalizes Lemma 6 of `docs/density-growth.md`. Inside a window where layer `Y` has
density `a`, the next layer gains `Δ ≥ δ₀/13 - ξ/(12 δ₀)`, provided the averaged correlation is
squeezed between the lower bound of Lemma 4, summed over a dense set of short lags, and the upper
bound `a² + ξ₃` of Lemma 5.

The algebra (`increment_ge`) follows the note's proof in three named steps.

* `increment_of_corr_neg`: the lower bound `q = a - 2MΔ - ξ₂` of Lemma 4 is negative. Then
  `Δ > δ₀/6 - ξ₂/6`, which is stronger than the claim.
* `mul_increment_ge`: `q ≥ 0`, so the bound applies to `q` itself. Then
  `(12 a²/δ₀) Δ ≥ (1 - δ₀/25) a² - ξ`, using the main-term bound `main_term_ge`.
* `increment_of_numerator`: dividing by `12 a²/δ₀`. The note treats a negative numerator
  `(1 - δ₀/25) a² - ξ` separately; here `Δ ≥ 0` absorbs that case in the previous step, where
  `2pM` is enlarged to `12 a²/δ₀` before any division.

`window_increment_ge` states Lemma 6 for the counts of a window `[u, u + S)` and a lag band
`[0, R) × T`. It applies Lemma 4 (`count_inter_vadd_ge`) at each lag of `U` in the band,
sums those lags with `count_mul_le_sum_corr`, and compares the sum with Lemma 5
(`avg_corr_le`). Its errors are `ξ₁` from the density of the lags, `ξ₂ = 20 M² C / S`, and
`ξ₃ = √V` for the lag variance `V`. The note's `ξ₂ = 7M(D + C)/S` changes form because the
formal Lemma 4 bounds its edge term by `5 ℓ² C |T|` with `ℓ ≤ 2M`. `exists_letters_bound_band`
supplies the letter height `C` for the lags of Lemma 3 (`exists_short_lags`).
-/

namespace Erdos336.Density

section Algebra

/-- The main term of Lemma 6: `min(1, 2a)·a - a² ≥ (1 - δ₀/25) a²` for `a ≤ 1/2 + δ₀/100`. -/
theorem main_term_ge {δ₀ a : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 / 2 + δ₀ / 100) :
    (1 - δ₀ / 25) * a ^ 2 ≤ min 1 (2 * a) * a - a ^ 2 := by
  rcases le_total (2 * a) 1 with h | h
  · -- For `a ≤ 1/2` the main term is `a²`.
    rw [min_eq_right h]
    nlinarith [sq_nonneg a]
  · -- For `a > 1/2` it is `a (1 - a)`, which is large enough once `(2 - δ₀/25) a ≤ 1`.
    rw [min_eq_left h]
    have hx : 0 ≤ 2 - δ₀ / 25 := by linarith
    have hlin : (2 - δ₀ / 25) * a ≤ 1 := by
      calc (2 - δ₀ / 25) * a ≤ (2 - δ₀ / 25) * (1 / 2 + δ₀ / 100) :=
            mul_le_mul_of_nonneg_left ha1 hx
        _ = 1 - (δ₀ / 25) ^ 2 / 4 := by ring
        _ ≤ 1 := by nlinarith [sq_nonneg (δ₀ / 25)]
    have : 0 ≤ a * (1 - (2 - δ₀ / 25) * a) := mul_nonneg ha0 (by linarith)
    nlinarith

/-- Lemma 6 when the correlation lower bound `a - 2MΔ - ξ₂` is negative: then
`Δ > δ₀/6 - ξ₂/6`, using `M ≤ 3a/δ₀`. -/
theorem increment_of_corr_neg {δ₀ a Δ ξ₂ : ℝ} {M : ℕ} (hδ₀ : 0 < δ₀) (ha : δ₀ ≤ a)
    (hΔ : 0 ≤ Δ) (hξ₂ : 0 ≤ ξ₂) (hM : δ₀ * M ≤ 3 * a)
    (hq : a - 2 * M * Δ - ξ₂ < 0) : δ₀ / 6 - ξ₂ / 6 < Δ := by
  have ha0 : 0 < a := hδ₀.trans_le ha
  -- `δ₀ (a - ξ₂) < 2 δ₀ M Δ ≤ 6 a Δ`.
  have h1 : δ₀ * (a - ξ₂) < δ₀ * (2 * M * Δ) := mul_lt_mul_of_pos_left (by linarith) hδ₀
  have h2 : δ₀ * (2 * M * Δ) ≤ 6 * a * Δ := by nlinarith [mul_le_mul_of_nonneg_right hM hΔ]
  -- `a (δ₀ - ξ₂) ≤ δ₀ (a - ξ₂)` because `a ≥ δ₀` and `ξ₂ ≥ 0`.
  have h3 : a * (δ₀ - ξ₂) ≤ δ₀ * (a - ξ₂) := by nlinarith [mul_le_mul_of_nonneg_right ha hξ₂]
  have h4 : a * (δ₀ - ξ₂) < a * (6 * Δ) := by linarith
  have := lt_of_mul_lt_mul_left h4 ha0.le
  linarith

/-- Lemma 6 when the correlation bound reads `(min(1, 2a) - ξ₁) q ≤ a² + ξ₃` for
`q = a - 2MΔ - ξ₂`, which is the case `q ≥ 0`: then `(12 a²/δ₀) Δ ≥ (1 - δ₀/25) a² - ξ`,
written without division. Only `q ≤ 1` is used, so no sign hypothesis on `q` is needed. -/
theorem mul_increment_ge {δ₀ a Δ ξ₁ ξ₂ ξ₃ : ℝ} {M : ℕ} (hδ₀ : 0 < δ₀)
    (hδ₀1 : δ₀ ≤ 1 / 2) (ha : δ₀ ≤ a) (ha1 : a ≤ 1 / 2 + δ₀ / 100) (hΔ : 0 ≤ Δ)
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hM : δ₀ * M ≤ 3 * a)
    (hcorr : (min 1 (2 * a) - ξ₁) * (a - 2 * M * Δ - ξ₂) ≤ a ^ 2 + ξ₃) :
    δ₀ * ((1 - δ₀ / 25) * a ^ 2 - (ξ₁ + ξ₂ + ξ₃)) ≤ 12 * a ^ 2 * Δ := by
  have ha0 : 0 < a := hδ₀.trans_le ha
  set p := min 1 (2 * a) with hp
  set q := a - 2 * M * Δ - ξ₂ with hqdef
  have hp1 : p ≤ 1 := min_le_left _ _
  have hp2 : p ≤ 2 * a := min_le_right _ _
  have hp0 : 0 ≤ p := le_min zero_le_one (by linarith)
  have hq1 : q ≤ 1 := by
    have : 0 ≤ (M : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg M) hΔ
    linarith
  -- `(p - ξ₁) q ≥ p a - 2pMΔ - ξ₁ - ξ₂`, since `0 ≤ q ≤ 1` and `p ≤ 1`.
  have hξ₁q : ξ₁ * q ≤ ξ₁ := by nlinarith
  have hpξ₂ : p * ξ₂ ≤ ξ₂ := by nlinarith
  have hstep : 2 * p * M * Δ ≥ p * a - a ^ 2 - (ξ₁ + ξ₂ + ξ₃) := by
    have : (p - ξ₁) * q = p * a - 2 * p * M * Δ - p * ξ₂ - ξ₁ * q := by
      simp only [hqdef]; ring
    linarith
  -- `2 p M ≤ 4 a M ≤ 12 a²/δ₀`, so `δ₀ · 2pMΔ ≤ 12 a² Δ`.
  have hpM : δ₀ * (2 * p * M) ≤ 12 * a ^ 2 := by
    have h1 : δ₀ * (2 * p * M) ≤ δ₀ * (2 * (2 * a) * M) := by
      have : 0 ≤ δ₀ * (M : ℝ) := mul_nonneg hδ₀.le (Nat.cast_nonneg M)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 4 * a)]
  have hmain := main_term_ge hδ₀ hδ₀1 ha0.le ha1
  calc δ₀ * ((1 - δ₀ / 25) * a ^ 2 - (ξ₁ + ξ₂ + ξ₃))
      ≤ δ₀ * (p * a - a ^ 2 - (ξ₁ + ξ₂ + ξ₃)) := by gcongr
    _ ≤ δ₀ * (2 * p * M * Δ) := by gcongr
    _ = δ₀ * (2 * p * M) * Δ := by ring
    _ ≤ 12 * a ^ 2 * Δ := mul_le_mul_of_nonneg_right hpM hΔ

/-- Dividing out `12 a²/δ₀`, then using `a ≥ δ₀` in the error term and `δ₀ ≤ 1/2` in the
constant.

The note splits off the case where the numerator `(1 - δ₀/25) a² - ξ` is negative, because it
divides `2pMΔ ≥ numerator` by `2pM` before enlarging `2pM` to `12 a²/δ₀`. Here the enlargement
comes first (`mul_increment_ge`), where `Δ ≥ 0` covers that case, so the division
below holds for a numerator of either sign. -/
theorem increment_of_numerator {δ₀ a Δ ξ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2)
    (ha : δ₀ ≤ a) (hξ : 0 ≤ ξ)
    (hmul : δ₀ * ((1 - δ₀ / 25) * a ^ 2 - ξ) ≤ 12 * a ^ 2 * Δ) :
    δ₀ / 13 - ξ / (12 * δ₀) ≤ Δ := by
  have ha0 : 0 < a := hδ₀.trans_le ha
  -- The note's constant: `(1 - δ₀/25)/12 ≥ 49/600 > 1/13`.
  have hconst : δ₀ / 13 ≤ (1 - δ₀ / 25) * δ₀ / 12 := by nlinarith
  -- `Δ ≥ δ₀ ((1 - δ₀/25) a² - ξ)/(12 a²)`.
  have hΔ' : (1 - δ₀ / 25) * δ₀ / 12 - ξ * δ₀ / (12 * a ^ 2) ≤ Δ := by
    have : (1 - δ₀ / 25) * δ₀ / 12 - ξ * δ₀ / (12 * a ^ 2) =
        δ₀ * ((1 - δ₀ / 25) * a ^ 2 - ξ) / (12 * a ^ 2) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  -- `ξ δ₀/(12 a²) ≤ ξ/(12 δ₀)` because `a² ≥ δ₀²`.
  have hδa : ξ * δ₀ / (12 * a ^ 2) ≤ ξ / (12 * δ₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : δ₀ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hδ₀.le ha 2
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 12 * ξ)]
  linarith

/-- **Lemma 6 (the increment, constant `δ₀/13`).** Suppose `0 < δ₀ ≤ 1/2`,
`δ₀ ≤ a ≤ 1/2 + δ₀/100`, `M ≤ 2a/δ₀ + 1`, and `Δ ≥ 0`. If the lags fill a proportion
`min(1, 2a) - ξ₁` of the band, each correlates to at least `a - 2MΔ - ξ₂`, and the average
correlation is at most `a² + ξ₃`, then `Δ ≥ δ₀/13 - ξ/(12 δ₀)` with `ξ = ξ₁ + ξ₂ + ξ₃`. -/
theorem increment_ge {δ₀ a Δ ξ₁ ξ₂ ξ₃ : ℝ} {M : ℕ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2)
    (ha : δ₀ ≤ a) (ha1 : a ≤ 1 / 2 + δ₀ / 100) (hM : (M : ℝ) ≤ 2 * a / δ₀ + 1)
    (hΔ : 0 ≤ Δ) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hξ₃ : 0 ≤ ξ₃)
    (hcorr : (min 1 (2 * a) - ξ₁) * max 0 (a - 2 * M * Δ - ξ₂) ≤ a ^ 2 + ξ₃) :
    δ₀ / 13 - (ξ₁ + ξ₂ + ξ₃) / (12 * δ₀) ≤ Δ := by
  -- `M ≤ 2a/δ₀ + 1 ≤ 3a/δ₀` because `a ≥ δ₀`.
  have hM3 : δ₀ * M ≤ 3 * a := by
    have := mul_le_mul_of_nonneg_left hM hδ₀.le
    rw [mul_add, mul_div_cancel₀ _ hδ₀.ne'] at this
    linarith
  rcases lt_or_ge (a - 2 * M * Δ - ξ₂) 0 with hq | hq
  · -- The lower bound is negative: `Δ > δ₀/6 - ξ₂/6`.
    have h := increment_of_corr_neg hδ₀ ha hΔ hξ₂ hM3 hq
    have hξ : ξ₂ / 6 ≤ (ξ₁ + ξ₂ + ξ₃) / (12 * δ₀) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  · rw [max_eq_right hq] at hcorr
    exact increment_of_numerator hδ₀ hδ₀1 ha (by positivity)
      (mul_increment_ge hδ₀ hδ₀1 ha ha1 hΔ hξ₁ hξ₂ hM3 hcorr)

/-- The note's choice `M = ⌈2a/δ₀⌉` satisfies `M ≤ 2a/δ₀ + 1`. -/
theorem ceil_le_add_one {δ₀ a : ℝ} (hδ₀ : 0 < δ₀) (ha : 0 ≤ a) :
    (⌈2 * a / δ₀⌉₊ : ℝ) ≤ 2 * a / δ₀ + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

end Algebra

section Window

open Finset Pointwise

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- Lags of `U` in the band `[0, R) × T` whose correlation is each at least `q` contribute at
least `count U 0 R · q` to the correlation summed over the band. -/
theorem count_mul_le_sum_corr {Y U : Set (ℤ × T)} (u : ℤ) (S R : ℕ) {q : ℝ}
    (hU : ∀ g ∈ U, 0 ≤ g.1 → g.1 < R → q ≤ count (Y ∩ (g +ᵥ Y)) u S) :
    (count U 0 R : ℝ) * q ≤
      ∑ i ∈ range R, ∑ f : T, (count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S : ℝ) := by
  classical
  -- `count U 0 R` counts the lags `(i, f)` of the band that lie in `U`.
  have hcount : (count U 0 R : ℝ) =
      ∑ i ∈ range R, ∑ f : T, if ((i : ℤ), f) ∈ U then (1 : ℝ) else 0 := by
    rw [count]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [fiber_eq_card, card_filter]
    push_cast
    simp only [zero_add]
  rw [hcount, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  refine sum_le_sum fun f _ => ?_
  split_ifs with h
  · rw [one_mul]
    exact hU _ h (by simp) (by simpa using hi)
  · rw [zero_mul]
    exact Nat.cast_nonneg _

/-- The lags of `U ⊆ ℓ • (X - X)` in the band `[0, R) × T` share one bound `C` on the height of
their letters: the note's `C(R)`. With `ℓ = 2M - 1` this turns the lags of Lemma 3
(`exists_short_lags`) into the hypothesis `hU` of `window_increment_ge`. -/
theorem exists_letters_bound_band {X U : Set (ℤ × T)} {ℓ : ℕ}
    (hU : U ⊆ ℓ • (X - X)) (R : ℕ) :
    ∃ C : ℕ, ∀ g ∈ U, 0 ≤ g.1 → g.1 < R → g ∈ ℓ • (letters X C - letters X C) := by
  classical
  set band : Finset (ℤ × T) := (range R ×ˢ (univ : Finset T)).image fun p => ((p.1 : ℤ), p.2)
  obtain ⟨C, hC⟩ := exists_letters_bound_finset X ℓ (band.filter (· ∈ U))
    fun g hg => hU (mem_filter.mp hg).2
  refine ⟨C, fun g hg h0 hgR =>
    hC g (mem_filter.mpr ⟨mem_image.mpr ⟨(g.1.toNat, g.2), ?_, ?_⟩, hg⟩)⟩
  · simp only [mem_product, mem_range, mem_univ, and_true]
    omega
  · ext <;> simp [Int.toNat_of_nonneg h0]

/-- **Lemma 6 in a window.** Let `Y ⊆ Y'` with `x + Y ⊆ Y'` for `x ∈ X`, and let `a` and `a'`
be the densities of `Y` and `Y'` in the window `[u, u + S)`. Suppose every lag of `U` in the band
`[0, R) × T` is a word of length at most `2M` in letters of `X` of height at most `C`, and that
these lags fill a proportion `min(1, 2a) - ξ₁` of the band. If `0 < δ₀ ≤ 1/2`,
`δ₀ ≤ a ≤ 1/2 + δ₀/100`, and `M ≤ 2a/δ₀ + 1`, then
`a' - a ≥ δ₀/13 - (ξ₁ + 20 M² C/S + √V)/(12 δ₀)`, where `V` is the lag variance of Lemma 5. -/
theorem window_increment_ge [Nonempty T] {X Y Y' U : Set (ℤ × T)} (hYY' : Y ⊆ Y')
    (hXY : ∀ x ∈ X, x +ᵥ Y ⊆ Y') {C M : ℕ} {u : ℤ} {S R : ℕ} (hS : 0 < S) (hR : 0 < R)
    (hU : ∀ g ∈ U, 0 ≤ g.1 → g.1 < R → ∃ ℓ ≤ 2 * M, g ∈ ℓ • (letters X C - letters X C))
    {δ₀ ξ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (ha : δ₀ ≤ window Y u S)
    (ha1 : window Y u S ≤ 1 / 2 + δ₀ / 100) (hM : (M : ℝ) ≤ 2 * window Y u S / δ₀ + 1)
    (hξ₁ : 0 ≤ ξ₁)
    (hlags : (min 1 (2 * window Y u S) - ξ₁) * (R * Fintype.card T) ≤ count U 0 R) :
    δ₀ / 13 - (ξ₁ + 20 * M ^ 2 * C / S + √(lagVariance Y u S R)) / (12 * δ₀) ≤
      window Y' u S - window Y u S := by
  set m : ℝ := (Fintype.card T : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set a := window Y u S
  set a' := window Y' u S
  set ξ₂ : ℝ := 20 * M ^ 2 * C / S
  set V := lagVariance Y u S R
  have hΔ : 0 ≤ a' - a := sub_nonneg.mpr (window_mono hYY' u S)
  have hcY : (count Y u S : ℝ) = a * (S * m) := by
    simp only [a, m, window]
    field_simp
  have hcY' : (count Y' u S : ℝ) = a' * (S * m) := by
    simp only [a', m, window]
    field_simp
  set q := a - 2 * M * (a' - a) - ξ₂
  -- Lemma 4 at each lag of `U` in the band, in densities: the correlation is at least `q`.
  have hlag : ∀ g ∈ U, 0 ≤ g.1 → g.1 < R →
      max 0 q * (S * m) ≤ count (Y ∩ (g +ᵥ Y)) u S := by
    intro g hg h0 hgR
    rcases le_total q 0 with hq | hq
    · rw [max_eq_left hq, zero_mul]
      exact Nat.cast_nonneg _
    rw [max_eq_right hq]
    obtain ⟨ℓ, hℓ, hgℓ⟩ := hU g hg h0 hgR
    have h4 : (count Y u S : ℝ) - ℓ * ((count Y' u S : ℝ) - count Y u S) -
        5 * ℓ ^ 2 * C * m ≤ count (Y ∩ (g +ᵥ Y)) u S := by
      have := (Int.cast_le (R := ℝ)).mpr (count_inter_vadd_ge hXY hgℓ u S)
      push_cast at this
      exact this
    have hℓr : (ℓ : ℝ) ≤ 2 * M := by exact_mod_cast hℓ
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    -- At most `2M` window increments, since each is `a' - a ≥ 0`.
    have hinc : (ℓ : ℝ) * ((count Y' u S : ℝ) - count Y u S) ≤ 2 * M * (a' - a) * (S * m) := by
      rw [hcY, hcY']
      calc (ℓ : ℝ) * (a' * (S * m) - a * (S * m)) = ℓ * ((a' - a) * (S * m)) := by ring
        _ ≤ 2 * M * ((a' - a) * (S * m)) := by gcongr
        _ = 2 * M * (a' - a) * (S * m) := by ring
    -- The edge term `5 ℓ² C |T|` is at most `ξ₂ S |T|`.
    have hedge : 5 * (ℓ : ℝ) ^ 2 * C * m ≤ ξ₂ * (S * m) := by
      have hξ₂ : ξ₂ * (S * m) = 5 * (2 * M) ^ 2 * C * m := by
        simp only [ξ₂]
        field_simp
        ring
      rw [hξ₂]
      gcongr
    calc q * (S * m) = a * (S * m) - 2 * M * (a' - a) * (S * m) - ξ₂ * (S * m) := by ring
      _ ≤ count (Y ∩ (g +ᵥ Y)) u S := by linarith
  -- The lags of `U` against Lemma 5: `(min(1, 2a) - ξ₁) · max 0 q ≤ a² + √V`.
  have hcorr : (min 1 (2 * a) - ξ₁) * max 0 q ≤ a ^ 2 + √V := by
    have hsum := count_mul_le_sum_corr u S R hlag
    have h5 := avg_corr_le Y u hS hR
    rw [div_le_iff₀ (by positivity)] at h5
    have hscale : (min 1 (2 * a) - ξ₁) * max 0 q * ((R * m) * (S * m)) ≤
        (a ^ 2 + √V) * ((R * m) * (S * m)) :=
      calc (min 1 (2 * a) - ξ₁) * max 0 q * ((R * m) * (S * m))
          = (min 1 (2 * a) - ξ₁) * (R * m) * (max 0 q * (S * m)) := by ring
        _ ≤ count U 0 R * (max 0 q * (S * m)) :=
          mul_le_mul_of_nonneg_right hlags (by positivity)
        _ ≤ _ := hsum
        _ ≤ (a ^ 2 + √V) * ((R * m) * (S * m)) := h5
    exact le_of_mul_le_mul_right hscale (by positivity)
  exact increment_ge hδ₀ hδ₀1 ha ha1 hM hΔ hξ₁ (by positivity) (Real.sqrt_nonneg V) hcorr

end Window

end Erdos336.Density
end

-- Erdos336Real.DensityWindowEnergy
section

/-!
# Variance is bounded by an energy drop

This file proves the single-layer estimate behind Lemma 7 of `docs/density-growth.md`.

Fix a start `u₀` and `N` window starts `u₀, …, u₀ + N - 1`. The *energy* of `Y` at scale `R`
is `∑_{u < N} Y(u₀ + u, R)²`. All scales use the same `N` starts, so energies telescope over a
chain of scales.

`sum_lagVariance_le` bounds the total `lagVariance` (Lemma 5's variance, at lag `R` in windows of
length `S`) over the `N` starts by the energy drop from scale `R` to scale `S`, plus
`2 N R / S + (S + R)`.

The shifted starts are accounted for explicitly. `lagVariance Y u S R` averages over the starts
`u + k + 1 - R` for `k < S`, so its sum over `u` reads the scale-`R` energy at starts shifted
by `k + 1 - R`, where `|k + 1 - R| ≤ S + R`. Each shift costs at most `S + R` in total
(`abs_sum_shift_le`). The mean of the shifted windows differs from the window's own density by
at most `R / S` (`abs_sum_window_shift_sub_le`), which gives the `2 N R / S` term.
-/

namespace Erdos336.Density

open Finset

variable {T : Type*} [Fintype T]

/-- The energy of `Y` at scale `R` over the starts `u₀, …, u₀ + N - 1`. -/
noncomputable def energy (Y : Set (ℤ × T)) (u₀ : ℤ) (N R : ℕ) : ℝ :=
  ∑ u ∈ range N, window Y (u₀ + u) R ^ 2

theorem energy_nonneg (Y : Set (ℤ × T)) (u₀ : ℤ) (N R : ℕ) : 0 ≤ energy Y u₀ N R := by
  unfold energy
  positivity

theorem energy_le (Y : Set (ℤ × T)) (u₀ : ℤ) (N R : ℕ) : energy Y u₀ N R ≤ N := by
  unfold energy
  calc ∑ u ∈ range N, window Y (u₀ + u) R ^ 2 ≤ ∑ _u ∈ range N, (1 : ℝ) :=
        sum_le_sum fun u _ => pow_le_one₀ (window_nonneg _ _ _) (window_le_one _ _ _)
    _ = N := by simp

omit [Fintype T] in
/-- Shifting a sum of `N` values in `[0, 1]` by `d` changes it by at most `|d|`. -/
theorem abs_sum_shift_le (f : ℤ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1) (a d : ℤ)
    (N : ℕ) : |∑ u ∈ range N, f (a + d + u) - ∑ u ∈ range N, f (a + u)| ≤ |d| := by
  wlog hd : 0 ≤ d generalizing a d
  · have := this (a + d) (-d) (by omega)
    rw [abs_sub_comm, abs_neg] at this
    simpa using this
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e := ⟨d.toNat, by omega⟩
  have hsum : ∀ (b : ℤ) (n : ℕ), 0 ≤ ∑ u ∈ range n, f (b + u) ∧ ∑ u ∈ range n, f (b + u) ≤ n :=
    fun b n => ⟨sum_nonneg fun u _ => hf0 _,
      (sum_le_sum fun (u : ℕ) _ => hf1 (b + (u : ℤ))).trans_eq (by simp : ∑ _u ∈ range n, (1 : ℝ) = n)⟩
  -- Both sums are pieces of the sum over `e + N = N + e` consecutive starts.
  have h1 := sum_range_add (fun u : ℕ => f (a + u)) e N
  have h2 := sum_range_add (fun u : ℕ => f (a + u)) N e
  rw [Nat.add_comm N e] at h2
  have s1 : ∑ x ∈ range N, f (a + ((e + x : ℕ) : ℤ)) = ∑ u ∈ range N, f (a + e + u) :=
    sum_congr rfl fun x _ => by push_cast; ring_nf
  have s2 : ∑ x ∈ range e, f (a + ((N + x : ℕ) : ℤ)) = ∑ u ∈ range e, f (a + N + u) :=
    sum_congr rfl fun x _ => by push_cast; ring_nf
  rw [s1] at h1
  rw [s2] at h2
  obtain ⟨p1, q1⟩ := hsum a e
  obtain ⟨p2, q2⟩ := hsum (a + N) e
  have he : ((|(e : ℤ)| : ℤ) : ℝ) = e := by simp
  rw [he, abs_sub_le_iff]
  constructor <;> linarith

/-- Sums of window counts can be read by rows or by columns. -/
theorem sum_count_comm (Y : Set (ℤ × T)) (b : ℤ) (S R : ℕ) :
    ∑ k ∈ range S, count Y (b + k) R = ∑ j ∈ range R, count Y (b + j) S := by
  simp only [count]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  congr 1
  ring

/-- The `S` shifted windows of length `R` used by `lagVariance` have, together, the count of
`R` copies of the window `[u, u + S)`, up to `R² |T|`. -/
theorem abs_sum_count_shift_sub_le (Y : Set (ℤ × T)) (u : ℤ) (S R : ℕ) :
    |(∑ k ∈ range S, (count Y (u + k + 1 - R) R : ℤ)) - R * count Y u S| ≤
      R * (R * Fintype.card T) := by
  have hcomm : ∑ k ∈ range S, (count Y (u + k + 1 - R) R : ℤ) =
      ∑ j ∈ range R, (count Y (u + 1 - R + j) S : ℤ) := by
    have := sum_count_comm Y (u + 1 - R) S R
    have h' : ∑ k ∈ range S, count Y (u + k + 1 - R) R =
        ∑ k ∈ range S, count Y (u + 1 - R + k) R :=
      sum_congr rfl fun k _ => by congr 1; ring
    rw [← h'] at this
    exact_mod_cast this
  rw [hcomm, show (R : ℤ) * count Y u S = ∑ _j ∈ range R, (count Y u S : ℤ) by simp,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ range R, |(count Y (u + 1 - R + j) S : ℤ) - count Y u S|
      ≤ ∑ _j ∈ range R, (R : ℤ) * Fintype.card T := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_range] at hj
        refine (abs_count_sub_count_le Y u _ S).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [abs_le]
        constructor <;> omega
    _ = R * (R * Fintype.card T) := by simp

/-- The mean of the shifted windows is within `R / S` of the window's density. -/
theorem abs_sum_window_shift_sub_le [Nonempty T] (Y : Set (ℤ × T)) (u : ℤ) {S R : ℕ}
    (hS : 0 < S) (hR : 0 < R) :
    |(∑ k ∈ range S, window Y (u + k + 1 - R) R) - S * window Y u S| ≤ R := by
  have hm : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have key := abs_sum_count_shift_sub_le Y u S R
  have key' : |(∑ k ∈ range S, (count Y (u + k + 1 - R) R : ℝ)) - R * count Y u S| ≤
      R * (R * Fintype.card T) := by exact_mod_cast key
  have e : (∑ k ∈ range S, window Y (u + k + 1 - R) R) - S * window Y u S =
      ((∑ k ∈ range S, (count Y (u + k + 1 - R) R : ℝ)) - R * count Y u S) /
        (R * Fintype.card T) := by
    simp only [window]
    rw [← sum_div]
    field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < R * Fintype.card T by positivity),
    div_le_iff₀ (by positivity)]
  exact key'

/-- Pointwise: the variance is the mean square of the shifted windows minus the square of the
window's density, up to `2R / S`. -/
theorem lagVariance_le [Nonempty T] (Y : Set (ℤ × T)) (u : ℤ) {S R : ℕ} (hS : 0 < S)
    (hR : 0 < R) :
    lagVariance Y u S R ≤
      (∑ k ∈ range S, window Y (u + k + 1 - R) R ^ 2) / S - window Y u S ^ 2 + 2 * R / S := by
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  set a := window Y u S
  set w : ℕ → ℝ := fun k => window Y (u + k + 1 - R) R
  have ha0 : 0 ≤ a := window_nonneg _ _ _
  have ha1 : a ≤ 1 := window_le_one _ _ _
  set D := ∑ k ∈ range S, w k - S * a
  have hD := abs_le.mp (abs_sum_window_shift_sub_le Y u hS hR)
  have hexp : ∑ k ∈ range S, (w k - a) ^ 2 = ∑ k ∈ range S, w k ^ 2 - S * a ^ 2 - 2 * a * D := by
    have : ∀ k, (w k - a) ^ 2 = w k ^ 2 - 2 * a * w k + a ^ 2 := fun k => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, D]
    ring
  have hlin : -(2 * a * D) ≤ 2 * R := by nlinarith
  unfold lagVariance
  rw [show (∑ k ∈ range S, (window Y (u + k + 1 - R) R - a) ^ 2) =
      ∑ k ∈ range S, (w k - a) ^ 2 from rfl, hexp]
  rw [div_le_iff₀ hSr]
  have : ((∑ k ∈ range S, w k ^ 2) / S - a ^ 2 + 2 * R / S) * S =
      ∑ k ∈ range S, w k ^ 2 - S * a ^ 2 + 2 * R := by
    field_simp
  rw [this]
  linarith

/-- **Variance from energy.** Over the starts `u₀, …, u₀ + N - 1`, the total variance at lag `R`
in windows of length `S` is at most the energy drop from scale `R` to scale `S`, plus
`2 N R / S + (S + R)`. -/
theorem sum_lagVariance_le [Nonempty T] (Y : Set (ℤ × T)) (u₀ : ℤ) (N : ℕ) {S R : ℕ}
    (hS : 0 < S) (hR : 0 < R) :
    ∑ u ∈ range N, lagVariance Y (u₀ + u) S R ≤
      energy Y u₀ N R - energy Y u₀ N S + 2 * N * R / S + (S + R) := by
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  set f : ℤ → ℝ := fun t => window Y t R ^ 2
  have hf0 : ∀ t, 0 ≤ f t := fun t => by positivity
  have hf1 : ∀ t, f t ≤ 1 := fun t => pow_le_one₀ (window_nonneg _ _ _) (window_le_one _ _ _)
  -- Each shifted copy of the scale-`R` energy is within `S + R` of the energy itself.
  have hshift : ∀ k ∈ range S,
      ∑ u ∈ range N, f (u₀ + u + k + 1 - R) ≤ energy Y u₀ N R + (S + R) := by
    intro k hk
    rw [mem_range] at hk
    have h := abs_le.mp (abs_sum_shift_le f hf0 hf1 u₀ (k + 1 - R) N)
    have hd : |((k : ℤ) + 1 - R)| ≤ (S + R : ℤ) := by rw [abs_le]; constructor <;> omega
    have hd' : (|((k : ℤ) + 1 - R)| : ℝ) ≤ S + R := by exact_mod_cast hd
    have e : ∑ u ∈ range N, f (u₀ + u + k + 1 - R) = ∑ u ∈ range N, f (u₀ + (k + 1 - R) + u) :=
      sum_congr rfl fun u _ => by congr 1; ring
    rw [e]
    have : (|((k : ℤ) + 1 - R)| : ℝ) = ((|((k : ℤ) + 1 - R)| : ℤ) : ℝ) := by push_cast; rfl
    unfold energy
    linarith
  calc ∑ u ∈ range N, lagVariance Y (u₀ + u) S R
      ≤ ∑ u ∈ range N, ((∑ k ∈ range S, f (u₀ + u + k + 1 - R)) / S
          - window Y (u₀ + u) S ^ 2 + 2 * R / S) :=
        sum_le_sum fun u _ => lagVariance_le Y (u₀ + u) hS hR
    _ = (∑ k ∈ range S, ∑ u ∈ range N, f (u₀ + u + k + 1 - R)) / S
          - energy Y u₀ N S + 2 * N * R / S := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_comm]
        simp only [energy, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ (∑ _k ∈ range S, (energy Y u₀ N R + (S + R))) / S
          - energy Y u₀ N S + 2 * N * R / S := by
        gcongr with k hk
        exact hshift k hk
    _ = energy Y u₀ N R - energy Y u₀ N S + 2 * N * R / S + (S + R) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        field_simp
        ring

end Erdos336.Density
end

-- Erdos336Real.DensityWindowSelect
section

/-!
# One window homogeneous in every layer

This file formalizes Lemma 7 of `docs/density-growth.md`: there is one scale `i` and one window
start `u` at which every layer has small `lagVariance` and the top layer is close to its
density.

The statement differs from the note in how the long window enters.

* The note takes the windows of length `S` inside a long window `V₀ = [u₀, u₀ + Λ)`. Here the
  starts are `u₀, …, u₀ + N - 1` for every scale, and the long window is `[u₀, u₀ + N + R_P)`,
  where `R_P` is the largest scale.
* The note derives the lower bound on every window from (P) and the upper bound on the long
  window from (Q). Here both are explicit hypotheses, `hlow` and `hhigh`, which a caller gets
  from `density_sub_le_window` and `frequently_window_le`.
* The note uses Markov's inequality twice, with fractions `1/4` and `3/8`. Here one weighted
  pigeonhole (`exists_both_le_of_sum_le`) gives both bounds at twice their averages.

The bounds are explicit: with `E = scaleError Rs N P`, the window has total variance at most
`2 L (N + E) / (P N)` over `L` layers, and the top layer has window density at most
`d + 3η + 2 R_P (d + η) / N`. Both error terms are small when `P` is large, consecutive scales
are far apart, and `N` is large compared with `R_P`.
-/

namespace Erdos336.Density

open Finset

variable {T : Type*} [Fintype T]

/-- If two nonnegative sequences have sums at most `A > 0` and `B > 0` over `N` terms, some term
has both values at most twice their averages. -/
theorem exists_both_le_of_sum_le {N : ℕ} (hN : 0 < N) {f g : ℕ → ℝ} (hf : ∀ u < N, 0 ≤ f u)
    (hg : ∀ u < N, 0 ≤ g u) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hfA : ∑ u ∈ range N, f u ≤ A) (hgB : ∑ u ∈ range N, g u ≤ B) :
    ∃ u < N, f u ≤ 2 * A / N ∧ g u ≤ 2 * B / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : ∑ u ∈ range N, (f u / A + g u / B) ≤ ∑ _u ∈ range N, (2 / N : ℝ) := by
    rw [sum_add_distrib, ← sum_div, ← sum_div]
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [show (N : ℝ) * (2 / N) = 2 by field_simp]
    have h1 : (∑ u ∈ range N, f u) / A ≤ 1 := (div_le_one₀ hA).mpr hfA
    have h2 : (∑ u ∈ range N, g u) / B ≤ 1 := (div_le_one₀ hB).mpr hgB
    linarith
  obtain ⟨u, hu, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hN.ne') hsum
  rw [mem_range] at hu
  have hfa : 0 ≤ f u / A := div_nonneg (hf u hu) hA.le
  have hgb : 0 ≤ g u / B := div_nonneg (hg u hu) hB.le
  refine ⟨u, hu, ?_, ?_⟩
  · have h : f u / A ≤ 2 / N := by linarith
    rw [div_le_iff₀ hA] at h
    linarith [show 2 / (N : ℝ) * A = 2 * A / N by ring]
  · have h : g u / B ≤ 2 / N := by linarith
    rw [div_le_iff₀ hB] at h
    linarith [show 2 / (N : ℝ) * B = 2 * B / N by ring]

/-- The windows of length `S` starting at `u₀, …, u₀ + N - 1` have, together, at most the count
of the window `[u₀, u₀ + N + L)` for any `L ≥ S`. -/
theorem sum_window_le [Nonempty T] (Y : Set (ℤ × T)) (u₀ : ℤ) (N : ℕ) {S L : ℕ} (hS : 0 < S)
    (hSL : S ≤ L) :
    ∑ u ∈ range N, window Y (u₀ + u) S ≤ (N + L) * window Y u₀ (N + L) := by
  have hm : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hle : ∑ j ∈ range S, count Y (u₀ + j) N ≤ S * count Y u₀ (N + L) := by
    calc ∑ j ∈ range S, count Y (u₀ + j) N ≤ ∑ _j ∈ range S, count Y u₀ (N + L) :=
          sum_le_sum fun j hj => by
            rw [mem_range] at hj
            exact count_le_of_subwindow Y (by omega) (by push_cast; omega)
      _ = S * count Y u₀ (N + L) := by simp
  have hc : (∑ u ∈ range N, (count Y (u₀ + u) S : ℝ)) ≤ S * count Y u₀ (N + L) := by
    have h := (sum_count_comm Y u₀ N S).trans_le hle
    exact_mod_cast h
  have hsum : ∑ u ∈ range N, window Y (u₀ + u) S =
      (∑ u ∈ range N, (count Y (u₀ + u) S : ℝ)) / (S * Fintype.card T) := by
    simp only [window]
    rw [sum_div]
  have hNL : (0 : ℝ) < ((N + L : ℕ) : ℝ) := by
    have : 0 < N + L := by omega
    exact_mod_cast this
  have hw : (N + L : ℝ) * window Y u₀ (N + L) = count Y u₀ (N + L) / Fintype.card T := by
    simp only [window]
    have e : ((N + L : ℕ) : ℝ) = N + L := by push_cast; rfl
    rw [← e]
    field_simp
  rw [hsum, hw, div_le_iff₀ (by positivity)]
  calc (∑ u ∈ range N, (count Y (u₀ + u) S : ℝ)) ≤ S * count Y u₀ (N + L) := hc
    _ = count Y u₀ (N + L) / Fintype.card T * (S * Fintype.card T) := by field_simp

/-- The error from a chain of scales `Rs 0, …, Rs P` over `N` starts. -/
noncomputable def scaleError (Rs : ℕ → ℕ) (N P : ℕ) : ℝ :=
  ∑ i ∈ range P, (2 * N * Rs i / Rs (i + 1) + (Rs (i + 1) + Rs i))

theorem scaleError_nonneg (Rs : ℕ → ℕ) (N P : ℕ) : 0 ≤ scaleError Rs N P := by
  unfold scaleError
  exact sum_nonneg fun i _ => by positivity

/-- **Energies telescope.** Over the chain of scales, one layer's variances add up to at most
`N + scaleError`. -/
theorem sum_scales_lagVariance_le [Nonempty T] (Y : Set (ℤ × T)) (u₀ : ℤ) (N P : ℕ)
    (Rs : ℕ → ℕ) (hRs : ∀ i, 0 < Rs i) :
    ∑ i ∈ range P, ∑ u ∈ range N, lagVariance Y (u₀ + u) (Rs (i + 1)) (Rs i) ≤
      N + scaleError Rs N P := by
  have ht := sum_range_sub' (fun i => energy Y u₀ N (Rs i)) P
  beta_reduce at ht
  calc ∑ i ∈ range P, ∑ u ∈ range N, lagVariance Y (u₀ + u) (Rs (i + 1)) (Rs i)
      ≤ ∑ i ∈ range P, (energy Y u₀ N (Rs i) - energy Y u₀ N (Rs (i + 1))
          + 2 * N * Rs i / Rs (i + 1) + (Rs (i + 1) + Rs i)) :=
        sum_le_sum fun i _ => sum_lagVariance_le Y u₀ N (hRs _) (hRs _)
    _ = (energy Y u₀ N (Rs 0) - energy Y u₀ N (Rs P)) + scaleError Rs N P := by
        rw [scaleError, ← ht, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ N + scaleError Rs N P := by
        linarith [energy_le Y u₀ N (Rs 0), energy_nonneg Y u₀ N (Rs P)]

/-- **Lemma 7.** Let `Y 0, …, Y (L - 1)` be layers and `top` a set whose windows of every scale
at the starts `u₀, …, u₀ + N - 1` have density at least `d - η`, while the long window
`[u₀, u₀ + N + R_P)` has density at most `d + η`. Then one scale `i < P` and one start `u < N`
give a window `[u₀ + u, u₀ + u + Rs (i + 1))` in which, at lag scale `Rs i`,

* the layers' variances total at most `2 L (N + scaleError Rs N P) / (P N)`, and
* `top` has density at most `d + 3η + 2 R_P (d + η) / N`. -/
theorem exists_homogeneous_window [Nonempty T] (Y : ℕ → Set (ℤ × T)) {L : ℕ} (hL : 0 < L)
    (top : Set (ℤ × T)) {d η : ℝ} (hη : 0 < η) (u₀ : ℤ) {N P : ℕ} (hN : 0 < N) (hP : 0 < P)
    (Rs : ℕ → ℕ) (hRs : ∀ i, 0 < Rs i) (hmono : ∀ i < P, Rs (i + 1) ≤ Rs P)
    (hlow : ∀ i < P, ∀ u < N, d - η ≤ window top (u₀ + u) (Rs (i + 1)))
    (hhigh : window top u₀ (N + Rs P) ≤ d + η) :
    ∃ i < P, ∃ u < N,
      ∑ j ∈ range L, lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i) ≤
          2 * L * (N + scaleError Rs N P) / (P * N) ∧
        window top (u₀ + u) (Rs (i + 1)) ≤ d + 3 * η + 2 * Rs P * (d + η) / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hE := scaleError_nonneg Rs N P
  set E := scaleError Rs N P
  set F : ℕ → ℕ → ℝ := fun i u => ∑ j ∈ range L, lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i)
  -- Choose the scale: summed over all layers, the variances total at most `L (N + E)`.
  have hall : ∑ i ∈ range P, ∑ u ∈ range N, F i u ≤ ∑ _i ∈ range P, L * (N + E) / P := by
    calc ∑ i ∈ range P, ∑ u ∈ range N, F i u
        = ∑ j ∈ range L, ∑ i ∈ range P, ∑ u ∈ range N,
            lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i) := by
          simp only [F]
          calc ∑ i ∈ range P, ∑ u ∈ range N, ∑ j ∈ range L,
                lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i)
              = ∑ i ∈ range P, ∑ j ∈ range L, ∑ u ∈ range N,
                  lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i) :=
                sum_congr rfl fun i _ => sum_comm
            _ = _ := sum_comm
      _ ≤ ∑ _j ∈ range L, (N + E) :=
          sum_le_sum fun j _ => sum_scales_lagVariance_le (Y j) u₀ N P Rs hRs
      _ = ∑ _i ∈ range P, L * (N + E) / P := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨i, hi, hFi⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hP.ne') hall
  rw [mem_range] at hi
  -- Choose the start: both the variance and the excess density of `top` are small on average.
  set S := Rs (i + 1)
  set g : ℕ → ℝ := fun u => window top (u₀ + u) S - (d - η)
  have hd : 0 ≤ d + η := (window_nonneg top u₀ _).trans hhigh
  have hg0 : ∀ u < N, 0 ≤ g u := fun u hu => by
    simp only [g]
    linarith [hlow i hi u hu]
  have hF0 : ∀ u < N, 0 ≤ F i u := fun u _ =>
    sum_nonneg fun j _ => lagVariance_nonneg _ _ _ _
  -- The excess density totals at most `2 N η + R_P (d + η)`.
  have hgsum : ∑ u ∈ range N, g u ≤ 2 * N * η + Rs P * (d + η) := by
    have hw := sum_window_le top u₀ N (hRs (i + 1)) (hmono i hi)
    have hNP : (0 : ℝ) ≤ N + Rs P := by positivity
    have h2 := mul_le_mul_of_nonneg_left hhigh hNP
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    nlinarith
  have hA : 0 < L * (N + E) / P := by positivity
  have hB : 0 < 2 * N * η + Rs P * (d + η) := by positivity
  obtain ⟨u, hu, hFu, hgu⟩ := exists_both_le_of_sum_le hN hF0 hg0 hA hB hFi hgsum
  refine ⟨i, hi, u, hu, ?_, ?_⟩
  · calc F i u ≤ 2 * (L * (N + E) / P) / N := hFu
      _ = 2 * L * (N + E) / (P * N) := by field_simp
  · have e : 2 * (2 * N * η + Rs P * (d + η)) / N = 4 * η + 2 * Rs P * (d + η) / N := by
      field_simp
      ring
    simp only [g] at hgu
    linarith

end Erdos336.Density
end

-- Erdos336Real.DensityGrowthChain
section

/-!
# The chain of increments inside one window

This file runs Lemma 6 of `docs/density-growth.md` through every layer `X, 2X, …, KX` inside
one window `[u, u + S)` with one lag scale `R`, as in §7 of the note.

The layers are `(j + 1) • X`. Since `0 ∈ X` they increase, and `x + jX ⊆ (j + 1)X` for `x ∈ X`
(`layer_subset`, `vadd_layer_subset`).

`chain_ge` takes the window's properties as hypotheses:

* lags: for every `M ≤ ⌈2/δ₀⌉₊` a set `U M` of lags that are words of length at most `2M` in
  letters of height at most `C`, filling the band `[0, R) × T` to `min(1, M d(X)) - β`;
* the edge term `20 ⌈2/δ₀⌉₊² C / S ≤ β`;
* every layer's lag variance is at most `β²`;
* `X` has density at least `δ₀` in the window, and `KX` at most `1/2 + δ₀/100`.

With `β ≤ δ₀ ε` each of the `K - 1` steps gains at least `δ₀/13 - ε`, because the step's error
`(ξ₁ + ξ₂ + ξ₃)/(12 δ₀)` is at most `3β/(12δ₀) ≤ ε/4`.
-/

namespace Erdos336.Density

open Finset Pointwise

section Layers

variable {G : Type*} [AddCommGroup G] {X : Set G}

theorem layer_subset (hX0 : (0 : G) ∈ X) {j k : ℕ} (h : j ≤ k) : j • X ⊆ k • X :=
  Set.nsmul_subset_nsmul_right hX0 h

theorem vadd_layer_subset {x : G} (hx : x ∈ X) (j : ℕ) : x +ᵥ j • X ⊆ (j + 1) • X := by
  rintro _ ⟨y, hy, rfl⟩
  rw [succ_nsmul]
  show x + y ∈ _
  exact add_comm y x ▸ Set.add_mem_add hy hx

theorem mem_letters_mono {X : Set (ℤ × G)} {C C' ℓ : ℕ} (h : C ≤ C') {g : ℤ × G}
    (hg : g ∈ ℓ • (letters X C - letters X C)) : g ∈ ℓ • (letters X C' - letters X C') :=
  Set.nsmul_subset_nsmul_left (Set.sub_subset_sub (letters_mono X h) (letters_mono X h)) hg

end Layers

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- **The chain.** Inside one window satisfying the hypotheses above, layer `j + 1` has density
at least `δ₀ + j (δ₀/13 - ε)` for every `j < K`. -/
theorem chain_ge [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X) {K : ℕ}
    {δ₀ ε β : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (hδX : δ₀ ≤ density X) (hβ : 0 ≤ β)
    (hβε : β ≤ δ₀ * ε) {u : ℤ} {S R C : ℕ} (hS : 0 < S) (hR : 0 < R) (U : ℕ → Set (ℤ × T))
    (hU : ∀ M ≤ ⌈2 / δ₀⌉₊, ∀ g ∈ U M, 0 ≤ g.1 → g.1 < R →
      ∃ ℓ ≤ 2 * M, g ∈ ℓ • (letters X C - letters X C))
    (hlags : ∀ M ≤ ⌈2 / δ₀⌉₊,
      (min 1 (M * density X) - β) * (R * Fintype.card T) ≤ count (U M) 0 R)
    (hedge : 20 * (⌈2 / δ₀⌉₊ : ℝ) ^ 2 * C / S ≤ β)
    (hvar : ∀ j < K, lagVariance ((j + 1) • X) u S R ≤ β ^ 2)
    (hX : δ₀ ≤ window X u S) (htop : window (K • X) u S ≤ 1 / 2 + δ₀ / 100) :
    ∀ j < K, δ₀ + j * (δ₀ / 13 - ε) ≤ window ((j + 1) • X) u S := by
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  intro j
  induction j with
  | zero =>
    intro _
    simpa using hX
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    set a := window ((j + 1) • X) u S with ha_def
    have ha : δ₀ ≤ a := hX.trans (window_mono (by simpa using layer_subset hX0 (j := 1) (k := j + 1) (by omega)) u S)
    have ha1 : a ≤ 1 / 2 + δ₀ / 100 :=
      (window_mono (layer_subset hX0 (by omega)) u S).trans htop
    have ha0 : 0 ≤ a := window_nonneg _ _ _
    have ha1' : a ≤ 1 := window_le_one _ _ _
    set M := ⌈2 * a / δ₀⌉₊ with hM_def
    have hMle : M ≤ ⌈2 / δ₀⌉₊ := Nat.ceil_mono (by gcongr; linarith)
    have hMge : 2 * a / δ₀ ≤ M := Nat.le_ceil _
    -- The lags of `U M` fill the band to `min(1, 2a) - β`, since `M d(X) ≥ M δ₀ ≥ 2a`.
    have hlagsM : (min 1 (2 * a) - β) * (R * Fintype.card T) ≤ count (U M) 0 R := by
      refine le_trans ?_ (hlags M hMle)
      have h2a : 2 * a ≤ M * density X := by
        have : 2 * a ≤ M * δ₀ := by
          rw [div_le_iff₀ hδ₀] at hMge
          linarith
        exact this.trans (mul_le_mul_of_nonneg_left hδX (Nat.cast_nonneg _))
      gcongr
    have hstep := window_increment_ge (X := X) (Y := (j + 1) • X) (Y' := (j + 1 + 1) • X)
      (U := U M) (layer_subset hX0 (by omega)) (fun x hx => vadd_layer_subset hx (j + 1))
      hS hR (hU M hMle) hδ₀ hδ₀1 ha ha1 (ceil_le_add_one hδ₀ ha0) hβ hlagsM
    -- The step's error is at most `ε`.
    have hξ₂ : 20 * (M : ℝ) ^ 2 * C / S ≤ β := by
      refine le_trans ?_ hedge
      gcongr
    have hξ₃ : √(lagVariance ((j + 1) • X) u S R) ≤ β := by
      calc √(lagVariance ((j + 1) • X) u S R) ≤ √(β ^ 2) := Real.sqrt_le_sqrt (hvar j (by omega))
        _ = β := Real.sqrt_sq hβ
    have herr : (β + 20 * (M : ℝ) ^ 2 * C / S + √(lagVariance ((j + 1) • X) u S R)) /
        (12 * δ₀) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
    rw [this]
    linarith

/-- The error of a chain of scales is at most `4N` once consecutive scales grow by a factor `P`
and `N ≥ P · Rs P`. -/
theorem scaleError_le {Rs : ℕ → ℕ} {N P : ℕ} (hP : 0 < P) (hRs : ∀ i, 0 < Rs i)
    (hstep : ∀ i, P * Rs i ≤ Rs (i + 1)) (hmono : ∀ i < P, Rs (i + 1) ≤ Rs P)
    (hN : P * Rs P ≤ N) : scaleError Rs N P ≤ 4 * N := by
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  unfold scaleError
  calc ∑ i ∈ range P, (2 * N * Rs i / Rs (i + 1) + (Rs (i + 1) + Rs i : ℝ))
      ≤ ∑ _i ∈ range P, (4 * N / P : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        have hRi : (0 : ℝ) < Rs i := Nat.cast_pos.mpr (hRs i)
        have hRi1 : (0 : ℝ) < Rs (i + 1) := Nat.cast_pos.mpr (hRs (i + 1))
        have hs : (P : ℝ) * Rs i ≤ Rs (i + 1) := by exact_mod_cast hstep i
        have hm : (Rs (i + 1) : ℝ) ≤ Rs P := by exact_mod_cast hmono i hi
        have hNr : (P : ℝ) * Rs P ≤ N := by exact_mod_cast hN
        have hle : (Rs i : ℝ) ≤ Rs (i + 1) := by nlinarith [show (1 : ℝ) ≤ P by exact_mod_cast hP]
        have h1 : 2 * N * Rs i / Rs (i + 1) ≤ (2 * N / P : ℝ) := by
          rw [div_le_div_iff₀ hRi1 hPr]
          have : (0 : ℝ) ≤ 2 * N := by positivity
          nlinarith
        have h2 : (Rs (i + 1) + Rs i : ℝ) ≤ 2 * N / P := by
          rw [le_div_iff₀ hPr]
          nlinarith
        calc 2 * N * Rs i / Rs (i + 1) + (Rs (i + 1) + Rs i : ℝ) ≤ 2 * N / P + 2 * N / P :=
              add_le_add h1 h2
          _ = 4 * N / P := by ring
    _ = 4 * N := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        field_simp

/-- A chain of scales starting at `base`, each at least `P` times the last and at least
`B · C(previous)`. -/
noncomputable def scaleChain (base P : ℕ) (C : ℕ → ℕ) (B : ℝ) : ℕ → ℕ
  | 0 => base
  | i + 1 => max (P * scaleChain base P C B i) ⌈B * C (scaleChain base P C B i)⌉₊

theorem scaleChain_succ (base P : ℕ) (C : ℕ → ℕ) (B : ℝ) (i : ℕ) :
    scaleChain base P C B (i + 1) =
      max (P * scaleChain base P C B i) ⌈B * C (scaleChain base P C B i)⌉₊ := rfl

theorem scaleChain_mono {base P : ℕ} (hP : 0 < P) (C : ℕ → ℕ) (B : ℝ) :
    Monotone (scaleChain base P C B) :=
  monotone_nat_of_le_succ fun i => by
    rw [scaleChain_succ]
    exact (Nat.le_mul_of_pos_left _ hP).trans (le_max_left _ _)

theorem base_le_scaleChain {base P : ℕ} (hP : 0 < P) (C : ℕ → ℕ) (B : ℝ) (i : ℕ) :
    base ≤ scaleChain base P C B i :=
  scaleChain_mono hP C B (Nat.zero_le i)

end Erdos336.Density
end

-- Erdos336Real.DensityDoubling
section

/-!
# Doubling covers the tail

This file formalizes Lemma 2 of `docs/density-growth.md`: if `d(Y) > 1/2` then `Y + Y` contains
every element of `ℤ × T` of large enough height.

For `g = (n, f)`, take the heights `I = [N₀, n - N₀]`. Both `Y ∩ (I × T)` and its reflection
`g - (Y ∩ (I × T))` are subsets of `I × T` with more than half of its elements, so they meet.
The proof indexes `I × T` by `[0, L) × T` with `L = n - 2 N₀ + 1`, and reflects by
`(i, t) ↦ (L - 1 - i, f - t)`.
-/

namespace Erdos336.Density

open Finset

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- **Lemma 2.** If `d(Y) > 1/2`, then every element of large enough height is a sum of two
elements of `Y`. -/
theorem exists_add_eq_of_half_lt_density {Y : Set (ℤ × T)} (h : 1 / 2 < density Y) :
    ∃ H : ℤ, ∀ g : ℤ × T, H ≤ g.1 → ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ + y₂ = g := by
  classical
  obtain ⟨R₀, hR₀, N₀, hP⟩ := density_sub_le_window Y (show 0 < (density Y - 1 / 2) / 2 by linarith)
  refine ⟨2 * N₀ + R₀, fun ⟨n, f⟩ hn => ?_⟩
  simp only at hn
  set L : ℕ := (n - 2 * N₀ + 1).toNat with hL
  have hLR : R₀ ≤ L := by omega
  have hLpos : 0 < L := lt_of_lt_of_le hR₀ hLR
  -- The part of `Y` in the window, and its reflection through `g`.
  set S := (range L ×ˢ (univ : Finset T)).filter fun p : ℕ × T => ((N₀ + p.1, p.2) : ℤ × T) ∈ Y
  set S' := (range L ×ˢ (univ : Finset T)).filter
    fun p : ℕ × T => ((N₀ + ((L - 1 - p.1 : ℕ) : ℤ), f - p.2) : ℤ × T) ∈ Y
  have hS : S.card = count Y N₀ L := (count_eq_card Y N₀ L).symm
  have hS' : S'.card = S.card := by
    refine card_nbij' (fun p => (L - 1 - p.1, f - p.2)) (fun p => (L - 1 - p.1, f - p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, S', coe_filter, Set.mem_setOf_eq, mem_product, mem_range, mem_univ,
        and_true] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p hp
      simp only [S, S', coe_filter, Set.mem_setOf_eq, mem_product, mem_range, mem_univ,
        and_true] at hp ⊢
      refine ⟨by omega, ?_⟩
      rw [show L - 1 - (L - 1 - p.1) = p.1 by omega, sub_sub_cancel]
      exact hp.2
    · intro p hp
      simp only [S', coe_filter, Set.mem_setOf_eq, mem_product, mem_range, mem_univ,
        and_true] at hp
      ext
      · simp only
        omega
      · simp
    · intro p hp
      simp only [S, coe_filter, Set.mem_setOf_eq, mem_product, mem_range, mem_univ,
        and_true] at hp
      ext
      · simp only
        omega
      · simp
  -- More than half of the window lies in `Y`.
  have hhalf : L * Fintype.card T < S.card + S'.card := by
    have hw := (le_window_iff hLpos _).mp (hP L hLR N₀ le_rfl)
    have hm : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
    have hLm : (0 : ℝ) < L * Fintype.card T := by positivity
    have : ((L * Fintype.card T : ℕ) : ℝ) < (S.card + S'.card : ℕ) := by
      push_cast
      rw [hS', hS]
      nlinarith
    exact_mod_cast this
  obtain ⟨p, hp⟩ := inter_nonempty_of_card_lt_card_add_card (s := range L ×ˢ (univ : Finset T))
    (t := S) (u := S') (filter_subset _ _) (filter_subset _ _)
    (by rwa [card_product, card_range, card_univ])
  simp only [S, S', mem_inter, mem_filter, mem_product, mem_range, mem_univ, and_true] at hp
  refine ⟨_, hp.1.2, _, hp.2.2, ?_⟩
  ext
  · simp only [Prod.fst_add]
    omega
  · simp
end Erdos336.Density
end

-- Erdos336Real.DensityGrowth
section

/-!
# Density growth: (G1) and (G2)

This file assembles §7 of `docs/density-growth.md` from Lemmas 1–7.

`growth_core` is the one-window argument. Given `0 < δ₀ < d(X)`, `δ₀ ≤ 1/2`, a number of layers
`K ≥ 1`, a per-step loss `ε > 0` and a slack `τ > 0` with `d(KX) + τ ≤ 1/2 + δ₀/100`, it shows
`δ₀ + (K - 1)(δ₀/13 - ε) ≤ d(KX) + τ`. The parameters are chosen in the note's order:

1. `β = δ₀ ε`, the error budget of each step (so each step loses at most `ε`, see `chain_ge`).
2. For every `M ≤ ⌈2/δ₀⌉₊`, the lags `U M` of Lemma 3 at `β`, with threshold `R₁ M`, and for
   every lag scale `R` a common letter height `Cmax R` (the note's `C(R)`).
3. Thresholds of (P): `RX, NX` for `X` at `d(X) - δ₀`, and `Rt, Nt` for `KX` at
   `η = min(τ/6, 1)`.
4. `P ≥ max(10K/β², 8/τ)`, the number of scales.
5. The scales `Rs = scaleChain base P Cmax B`: `Rs 0 = base` is above every threshold, and
   `Rs (i+1) ≥ max(P · Rs i, B · Cmax (Rs i))` with `B = 20 ⌈2/δ₀⌉₊² / β`.
6. `N = P · Rs P` starts, and by (Q) a start `u₀ ≥ max(Nt, NX)` whose long window
   `[u₀, u₀ + N + Rs P)` has `KX`-density at most `d(KX) + η`.

The budget then closes: the total variance is at most `2K(N + 4N)/(PN) = 10K/P ≤ β²`, the edge
term is at most `β`, and the top layer's window density is at most
`d(KX) + 3η + 4/P ≤ d(KX) + τ`.

(G1) `density_nsmul_ge` and (G2) `half_lt_density_nsmul`, `exists_nsmul_cover` follow by
choosing `δ₀, ε, τ`.
-/

namespace Erdos336.Density

open Finset Pointwise Filter

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- **One window, all layers.** The core of §7: inside one well-chosen window the chain of
Lemma 6 reaches `δ₀ + (K - 1)(δ₀/13 - ε)`, while the window's `KX`-density is at most
`d(KX) + τ`. -/
theorem growth_core [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {K : ℕ} (hK : 0 < K)
    {δ₀ ε τ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (hδX : δ₀ < density X)
    (hε : 0 < ε) (hτ : 0 < τ) (htopd : density (K • X) + τ ≤ 1 / 2 + δ₀ / 100) :
    δ₀ + ((K - 1 : ℕ) : ℝ) * (δ₀ / 13 - ε) ≤ density (K • X) + τ := by
  set β := δ₀ * ε with hβdef
  have hβ : 0 < β := mul_pos hδ₀ hε
  -- Step 2: the lags of Lemma 3 and their letter heights.
  have hlagsex := fun M => exists_short_lags hX0 hgen M hβ
  choose U hUsub R₁ hR₁ using hlagsex
  have hletex := fun M R => exists_letters_bound_band (hUsub M) R
  choose Cf hCf using hletex
  obtain ⟨Rlag, hRlag⟩ : ∃ R : ℕ, ∀ M ≤ ⌈2 / δ₀⌉₊, R₁ M ≤ R :=
    ⟨(range (⌈2 / δ₀⌉₊ + 1)).sup R₁, fun M hM => le_sup (mem_range.mpr (by omega))⟩
  obtain ⟨Cmax, hCmax⟩ : ∃ C : ℕ → ℕ, ∀ R, ∀ M ≤ ⌈2 / δ₀⌉₊, Cf M R ≤ C R :=
    ⟨fun R => (range (⌈2 / δ₀⌉₊ + 1)).sup fun M => Cf M R,
      fun R M hM => le_sup (f := fun M => Cf M R) (mem_range.mpr (by omega))⟩
  -- Step 3: uniform density of `X` and of the top layer.
  obtain ⟨RX, -, NX, hPX⟩ := density_sub_le_window X (sub_pos.mpr hδX)
  set η := min (τ / 6) 1 with hηdef
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη6 : η ≤ τ / 6 := min_le_left _ _
  obtain ⟨Rt, -, Nt, hPt⟩ := density_sub_le_window (K • X) hη
  -- Step 4: the number of scales.
  obtain ⟨P, hP, hP1, hP2⟩ : ∃ P : ℕ, 0 < P ∧ 10 * K / β ^ 2 ≤ P ∧ 8 / τ ≤ P := by
    refine ⟨⌈max (10 * K / β ^ 2) (8 / τ)⌉₊ + 1, Nat.succ_pos _, ?_, ?_⟩ <;>
    · have h1 := Nat.le_ceil (max (10 * K / β ^ 2) (8 / τ))
      have h2 := le_max_left (10 * K / β ^ 2) (8 / τ)
      have h3 := le_max_right (10 * K / β ^ 2) (8 / τ)
      push_cast
      linarith
  -- Step 5: the scales.
  obtain ⟨base, hb1, hbl, hbX, hbt⟩ : ∃ b : ℕ, 1 ≤ b ∧ Rlag ≤ b ∧ RX ≤ b ∧ Rt ≤ b :=
    ⟨max 1 (max Rlag (max RX Rt)), by omega, by omega, by omega, by omega⟩
  set B : ℝ := 20 * (⌈2 / δ₀⌉₊ : ℝ) ^ 2 / β with hBdef
  obtain ⟨Rs, hRsdef⟩ : ∃ Rs : ℕ → ℕ, Rs = scaleChain base P Cmax B := ⟨_, rfl⟩
  have hbase : ∀ i, base ≤ Rs i := fun i => by
    rw [hRsdef]
    exact base_le_scaleChain hP Cmax B i
  have hRs : ∀ i, 0 < Rs i := fun i => lt_of_lt_of_le hb1 (hbase i)
  have hstep : ∀ i, P * Rs i ≤ Rs (i + 1) := fun i => by
    rw [hRsdef, scaleChain_succ]
    exact le_max_left _ _
  have hBstep : ∀ i, B * Cmax (Rs i) ≤ Rs (i + 1) := fun i => by
    have h : ⌈B * Cmax (Rs i)⌉₊ ≤ Rs (i + 1) := by
      rw [hRsdef, scaleChain_succ]
      exact le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hmono : ∀ i < P, Rs (i + 1) ≤ Rs P := fun i hi => by
    rw [hRsdef]
    exact scaleChain_mono hP Cmax B (by omega : i + 1 ≤ P)
  -- Step 6: the starts and the long window.
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = P * Rs P := ⟨_, rfl⟩
  have hN : 0 < N := hNdef ▸ Nat.mul_pos hP (hRs P)
  have hNr : (N : ℝ) = P * Rs P := by rw [hNdef]; push_cast; ring
  obtain ⟨u₀, hhigh, hu₀⟩ := ((frequently_window_le (K • X) (R := N + Rs P) (by omega) hη).and_eventually
    (eventually_ge_atTop (max Nt NX))).exists
  have hNt : Nt ≤ u₀ := (le_max_left _ _).trans hu₀
  have hNX : NX ≤ u₀ := (le_max_right _ _).trans hu₀
  have hlow : ∀ i < P, ∀ u < N, density (K • X) - η ≤ window (K • X) (u₀ + u) (Rs (i + 1)) :=
    fun i _ u _ => hPt _ (hbt.trans (hbase _)) _ (by omega)
  -- Lemma 7.
  obtain ⟨i, hi, u, hu, hvar, htopw⟩ := exists_homogeneous_window (fun j => (j + 1) • X) hK
    (K • X) hη u₀ hN hP Rs hRs hmono hlow hhigh
  -- The budget: variances.
  have hbound : 2 * K * (N + scaleError Rs N P) / (P * N) ≤ β ^ 2 := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
    rw [div_le_iff₀ (by positivity)]
    have hE := scaleError_le hP hRs hstep hmono hNdef.ge
    have h10 : 10 * K ≤ β ^ 2 * P := by
      have := (div_le_iff₀ (by positivity)).mp hP1
      linarith
    have hK0 : (0 : ℝ) ≤ 2 * K := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hE hK0, mul_le_mul_of_nonneg_right h10 hNpos.le]
  have hvarj : ∀ j < K, lagVariance ((j + 1) • X) (u₀ + u) (Rs (i + 1)) (Rs i) ≤ β ^ 2 :=
    fun j hj => (single_le_sum
      (f := fun j => lagVariance ((j + 1) • X) (u₀ + u) (Rs (i + 1)) (Rs i))
      (fun j _ => lagVariance_nonneg _ _ _ _) (mem_range.mpr hj)).trans (hvar.trans hbound)
  -- The budget: the top layer's window density.
  have htop : window (K • X) (u₀ + u) (Rs (i + 1)) ≤ density (K • X) + τ := by
    have hd0 := density_nonneg (K • X)
    have hd1 := density_le_one (K • X)
    have hτP : 8 ≤ τ * P := by
      have := (div_le_iff₀ hτ).mp hP2
      linarith
    have hRP : (0 : ℝ) < Rs P := Nat.cast_pos.mpr (hRs P)
    have hfrac : 2 * Rs P * (density (K • X) + η) / N ≤ τ / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hN), hNr]
      nlinarith [mul_le_mul_of_nonneg_right hτP hRP.le,
        mul_le_mul_of_nonneg_left (show density (K • X) + η ≤ 2 by linarith) hRP.le]
    linarith
  -- The budget: the edge term of Lemma 4.
  have hedge : 20 * (⌈2 / δ₀⌉₊ : ℝ) ^ 2 * Cmax (Rs i) / Rs (i + 1) ≤ β := by
    have hSpos : (0 : ℝ) < Rs (i + 1) := Nat.cast_pos.mpr (hRs _)
    rw [div_le_iff₀ hSpos]
    have hBβ : B * β = 20 * (⌈2 / δ₀⌉₊ : ℝ) ^ 2 := by
      rw [hBdef]
      field_simp
    rw [← hBβ]
    nlinarith [mul_le_mul_of_nonneg_left (hBstep i) hβ.le]
  -- The chain inside the window.
  have hU : ∀ M ≤ ⌈2 / δ₀⌉₊, ∀ g ∈ U M, 0 ≤ g.1 → g.1 < Rs i →
      ∃ ℓ ≤ 2 * M, g ∈ ℓ • (letters X (Cmax (Rs i)) - letters X (Cmax (Rs i))) :=
    fun M hM g hg h0 hlt =>
      ⟨2 * M - 1, by omega, mem_letters_mono (hCmax (Rs i) M hM) (hCf M (Rs i) g hg h0 hlt)⟩
  have hlags : ∀ M ≤ ⌈2 / δ₀⌉₊,
      (min 1 (M * density X) - β) * (Rs i * Fintype.card T) ≤ count (U M) 0 (Rs i) :=
    fun M hM => hR₁ M (Rs i) ((hRlag M hM).trans (hbl.trans (hbase i)))
  have hXw : δ₀ ≤ window X (u₀ + u) (Rs (i + 1)) := by
    have := hPX (Rs (i + 1)) (hbX.trans (hbase _)) (u₀ + u) (by omega)
    linarith
  have hchain := chain_ge (K := K) (u := u₀ + u) (S := Rs (i + 1)) (R := Rs i)
    (C := Cmax (Rs i)) hX0 hδ₀ hδ₀1 hδX.le hβ.le hβdef.le (hRs _) (hRs _) U hU hlags hedge
    hvarj hXw (htop.trans htopd) (K - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hchain
  linarith

/-- **(G1).** If `0 ∈ X`, `X` generates `ℤ × T`, and `d(X) ≥ δ` with `0 < δ ≤ 1/2`, then
`d(kX) ≥ min(1/2, δ + (k - 1) δ/13)` for every `k ≥ 1`. -/
theorem density_nsmul_ge [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδX : δ ≤ density X) {k : ℕ} (hk : 0 < k) :
    min (1 / 2) (δ + ((k - 1 : ℕ) : ℝ) * (δ / 13)) ≤ density (k • X) := by
  refine le_of_forall_sub_le fun e he => ?_
  have hmin := min_le_right (1 / 2 : ℝ) (δ + ((k - 1 : ℕ) : ℝ) * (δ / 13))
  rcases le_or_gt (1 / 2) (density (k • X)) with hd | hd
  · linarith [min_le_left (1 / 2 : ℝ) (δ + ((k - 1 : ℕ) : ℝ) * (δ / 13))]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  -- `ε` is the loss per step, `s = δ - δ₀`, and `τ` the slack.
  set ε := e / (3 * k) with hεdef
  have hε : 0 < ε := by positivity
  have hkε : (k : ℝ) * ε = e / 3 := by
    rw [hεdef]
    field_simp
  set s := min (δ / 2) ε with hsdef
  have hs0 : 0 < s := lt_min (by positivity) hε
  have hsδ : s ≤ δ / 2 := min_le_left _ _
  have hsε : s ≤ ε := min_le_right _ _
  set τ := min (e / 3) (1 / 2 - density (k • X)) with hτdef
  have hτ : 0 < τ := lt_min (by positivity) (by linarith)
  have hτe : τ ≤ e / 3 := min_le_left _ _
  have hτd : τ ≤ 1 / 2 - density (k • X) := min_le_right _ _
  have hcore := growth_core hX0 hgen hk (δ₀ := δ - s) (ε := ε) (τ := τ) (by linarith)
    (by linarith) (by linarith) hε hτ (by linarith)
  rw [hj] at hcore hmin ⊢
  have ha : 0 ≤ ((k : ℝ) - 1) * s := mul_nonneg (by linarith) hs0.le
  have hb : (k : ℝ) * s ≤ k * ε := mul_le_mul_of_nonneg_left hsε (by linarith)
  have heq : δ + ((k : ℝ) - 1) * (δ / 13) =
      (δ - s + ((k : ℝ) - 1) * ((δ - s) / 13 - ε)) + s + ((k : ℝ) - 1) * s / 13 +
        ((k : ℝ) - 1) * ε := by ring
  nlinarith

/-- **(G1)** with the real cast `(k - 1 : ℝ)`, in the form used by the prefix modules. -/
theorem density_nsmul_ge_real [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδX : δ ≤ density X) {k : ℕ} (hk : 1 ≤ k) :
    min (1 / 2) (δ + ((k : ℝ) - 1) * δ / 13) ≤ density (k • X) := by
  have h := density_nsmul_ge hX0 hgen hδ hδ1 hδX hk
  rwa [Nat.cast_sub hk, Nat.cast_one, ← mul_div_assoc] at h

/-- **(G2), density form.** With `K = ⌈7/δ⌉₊`, the layer `KX` has density above `1/2`. -/
theorem half_lt_density_nsmul [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδX : δ ≤ density X) : 1 / 2 < density (⌈7 / δ⌉₊ • X) := by
  set K := ⌈7 / δ⌉₊ with hKdef
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKδ : 7 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hj : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (by omega)]; simp
  by_contra hle
  rw [not_lt] at hle
  set q : ℝ := 1 / (50 * K) with hqdef
  have hq : 0 < q := by positivity
  have hKq : (K : ℝ) * q = 1 / 50 := by
    rw [hqdef]
    field_simp
  have hcore := growth_core hX0 hgen hK (δ₀ := 99 / 100 * δ) (ε := q) (τ := 99 / 100 * δ / 100)
    (by positivity) (by linarith) (by linarith) hq (by positivity) (by linarith)
  rw [hj] at hcore
  nlinarith

/-- **(G2).** With `K = ⌈7/δ⌉₊`, every element of large enough height lies in `2K · X`. -/
theorem exists_nsmul_cover [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδX : δ ≤ density X) :
    ∃ H : ℤ, ∀ g : ℤ × T, H ≤ g.1 → g ∈ (2 * ⌈7 / δ⌉₊) • X := by
  obtain ⟨H, hH⟩ := exists_add_eq_of_half_lt_density (half_lt_density_nsmul hX0 hgen hδ hδ1 hδX)
  refine ⟨H, fun g hg => ?_⟩
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := hH g hg
  rw [two_mul, add_nsmul]
  exact Set.add_mem_add h₁ h₂

omit [Fintype T] [AddCommGroup T] in
/-- The number of summands in (G2) is at most `14/δ + 2`. -/
theorem two_mul_ceil_le {δ : ℝ} (hδ : 0 < δ) : ((2 * ⌈7 / δ⌉₊ : ℕ) : ℝ) ≤ 14 / δ + 2 := by
  have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 7 / δ by positivity)
  have e : (14 : ℝ) / δ = 2 * (7 / δ) := by ring
  push_cast
  linarith

end Erdos336.Density
end

-- Erdos336Real.FourierBasic
section

/-!
# Convolution and Parseval on `ZMod N`

Mathlib's `ZMod.dft` is the unnormalized transform
`𝓕 φ k = ∑ j, e(-j k / N) φ j`, where `e` is `ZMod.stdAddChar`.
This file adds the two identities the Fourier extraction needs:

* `dft_conv`: the transform turns convolution into pointwise product;
* `sum_norm_sq_dft`: Parseval, `∑ k, ‖𝓕 φ k‖² = N ∑ x, ‖φ x‖²`.

Convolution uses counting measure, `conv φ ψ x = ∑ y, φ y * ψ (x - y)`.
-/

open Finset ZMod ComplexConjugate
open scoped ZMod

namespace Erdos336Real

variable {N : ℕ} [NeZero N]

/-- Additive convolution on `ZMod N` with counting measure. -/
def conv {R : Type*} [CommRing R] (φ ψ : ZMod N → R) (x : ZMod N) : R :=
  ∑ y, φ y * ψ (x - y)

theorem ofReal_conv (φ ψ : ZMod N → ℝ) (x : ZMod N) :
    ((conv φ ψ x : ℝ) : ℂ) = conv (fun y ↦ (φ y : ℂ)) (fun y ↦ (ψ y : ℂ)) x := by
  simp [conv]

/-- The transform of a convolution is the product of the transforms. -/
theorem dft_conv (φ ψ : ZMod N → ℂ) : 𝓕 (conv φ ψ) = 𝓕 φ * 𝓕 ψ := by
  ext k
  rw [Pi.mul_apply, dft_apply, dft_apply, dft_apply, sum_mul_sum]
  simp only [conv, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  have split : -(x * k) = -(y * k) + -((x - y) * k) := by ring
  simp only [Equiv.subRight_apply, split, AddChar.map_add_eq_mul]
  ring

/-- Orthogonality of the characters `k ↦ e(-x k / N)`. -/
theorem sum_stdAddChar_mul_conj (x y : ZMod N) :
    ∑ k : ZMod N, stdAddChar (-(x * k)) * conj (stdAddChar (-(y * k))) =
      if x = y then (N : ℂ) else 0 := by
  have shift : ∀ k : ZMod N,
      stdAddChar (-(x * k)) * conj (stdAddChar (-(y * k))) = stdAddChar (k * (y - x)) := by
    intro k
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [shift]
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar N)]
  simp [sub_eq_zero, eq_comm]

/-- Parseval's identity for the unnormalized transform. -/
theorem sum_norm_sq_dft (φ : ZMod N → ℂ) :
    ∑ k, ‖𝓕 φ k‖ ^ 2 = N * ∑ x, ‖φ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  calc ∑ k, 𝓕 φ k * conj (𝓕 φ k)
      = ∑ k, ∑ x, ∑ y, φ x * conj (φ y) *
          (stdAddChar (-(x * k)) * conj (stdAddChar (-(y * k)))) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [dft_apply, map_sum, sum_mul_sum]
        simp only [smul_eq_mul, map_mul]
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
        ring
    _ = ∑ x, ∑ y, φ x * conj (φ y) *
          ∑ k, stdAddChar (-(x * k)) * conj (stdAddChar (-(y * k))) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_comm]
        simp only [mul_sum]
    _ = N * ∑ x, φ x * conj (φ x) := by
        simp only [sum_stdAddChar_mul_conj, mul_ite, mul_zero, sum_ite_eq, mem_univ,
          if_true, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        ring

end Erdos336Real
end

-- Erdos336Real.FourierSmoothing
section

/-!
# Smoothing over a window of length `L`

`boxKernel L` is the uniform average over the residues of `0, 1, …, L - 1`.
Convolving with it replaces `f x` by `(1/L) ∑_{j<L} f (x - j)` (`conv_boxKernel`).
Its transform is the multiplier `m k = (1/L) ∑_{j<L} e(-j k / N)` (`dft_boxKernel`).

The extraction uses two facts about `m`:

* `norm_boxMultiplier_le_one`: `‖m k‖ ≤ 1`;
* `norm_one_sub_boxMultiplier_le`: `‖1 - m k‖ ≤ π L ‖k/N‖`, where `circDist k` is the
  distance from `k/N` to the nearest integer.

So `m` is close to `1` at frequencies near zero, at a scale set by `L` alone.
-/

open Finset ZMod ComplexConjugate Real
open scoped ZMod

namespace Erdos336Real

variable {N : ℕ} [NeZero N]

/-- The uniform probability kernel on the residues of `0, 1, …, L - 1`. -/
noncomputable def boxKernel (L : ℕ) (x : ZMod N) : ℝ :=
  (L : ℝ)⁻¹ * ∑ j ∈ range L, if (j : ZMod N) = x then 1 else 0

/-- The transform of `boxKernel L`. -/
noncomputable def boxMultiplier (L : ℕ) (k : ZMod N) : ℂ :=
  (L : ℂ)⁻¹ * ∑ j ∈ range L, stdAddChar (-((j : ZMod N) * k))

/-- The distance from `k / N` to the nearest integer. -/
noncomputable def circDist (k : ZMod N) : ℝ :=
  min (k.val : ℝ) ((N : ℝ) - k.val) / N

theorem conv_boxKernel (L : ℕ) (f : ZMod N → ℝ) (x : ZMod N) :
    conv f (boxKernel L) x = (L : ℝ)⁻¹ * ∑ j ∈ range L, f (x - j) := by
  simp only [conv, boxKernel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have point : ∀ y : ZMod N, f y * ((L : ℝ)⁻¹ * if (j : ZMod N) = x - y then 1 else 0) =
      if y = x - j then (L : ℝ)⁻¹ * f (x - j) else 0 := by
    intro y
    by_cases h : y = x - j
    · subst h; simp [mul_comm]
    · have : (j : ZMod N) ≠ x - y := fun e ↦ h (by rw [e]; ring)
      simp [h, this]
  simp only [point, sum_ite_eq', mem_univ, if_true]

theorem dft_boxKernel (L : ℕ) :
    𝓕 (fun x ↦ (boxKernel L x : ℂ)) = boxMultiplier (N := N) L := by
  ext k
  rw [dft_apply, boxMultiplier, mul_sum]
  have term : ∀ x : ZMod N, stdAddChar (-(x * k)) • ((boxKernel L x : ℝ) : ℂ) =
      ∑ j ∈ range L, if (j : ZMod N) = x then
        (L : ℂ)⁻¹ * stdAddChar (-((j : ZMod N) * k)) else 0 := by
    intro x
    simp only [boxKernel, smul_eq_mul]
    push_cast
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · subst h; simp [mul_comm]
    · simp
  simp only [term]
  rw [sum_comm]
  simp

theorem norm_stdAddChar (k : ZMod N) : ‖(stdAddChar k : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]; exact Circle.norm_coe _

theorem norm_boxMultiplier_le_one {L : ℕ} (hL : 0 < L) (k : ZMod N) :
    ‖boxMultiplier L k‖ ≤ 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [boxMultiplier, norm_mul, norm_inv, Complex.norm_natCast]
  calc (L : ℝ)⁻¹ * ‖∑ j ∈ range L, stdAddChar (-((j : ZMod N) * k))‖
      ≤ (L : ℝ)⁻¹ * ∑ j ∈ range L, ‖(stdAddChar (-((j : ZMod N) * k)) : ℂ)‖ := by
        gcongr; exact norm_sum_le _ _
    _ = 1 := by simp [hL'.ne']

/-- A character value at `k` lies within `2π ‖k/N‖` of `1`. -/
theorem norm_stdAddChar_sub_one_le (k : ZMod N) :
    ‖(stdAddChar k : ℂ) - 1‖ ≤ 2 * π * circDist k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have bound : ∀ j : ℤ, (j : ZMod N) = k →
      ‖(stdAddChar k : ℂ) - 1‖ ≤ 2 * π * |(j : ℝ)| / N := by
    intro j hj
    rw [← hj, stdAddChar_coe]
    have : 2 * π * Complex.I * (j : ℂ) / N = Complex.I * ((2 * π * j / N : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
      abs_of_pos hN]
  have up := bound k.val (by simp)
  have down := bound ((k.val : ℤ) - N) (by simp)
  have hval : (k.val : ℝ) < N := by exact_mod_cast k.val_lt
  rw [circDist, mul_div_assoc']
  push_cast at up down
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at up
  rw [abs_of_nonpos (by linarith), neg_sub] at down
  rcases min_choice (k.val : ℝ) ((N : ℝ) - k.val) with h | h <;> rw [h] <;>
    [exact up; exact down]

/-- Multiples move a character value away from `1` at most linearly. -/
theorem norm_stdAddChar_neg_nsmul_sub_one_le (j : ℕ) (k : ZMod N) :
    ‖(stdAddChar (-((j : ZMod N) * k)) : ℂ) - 1‖ ≤ j * ‖(stdAddChar k : ℂ) - 1‖ := by
  have step : ‖(stdAddChar (-k) : ℂ) - 1‖ = ‖(stdAddChar k : ℂ) - 1‖ := by
    have := Complex.norm_conj ((stdAddChar k : ℂ) - 1)
    simpa [AddChar.map_neg_eq_conj] using this
  induction j with
  | zero => simp
  | succ j ih =>
    have split : -(((j + 1 : ℕ) : ZMod N) * k) = -((j : ZMod N) * k) + -k := by
      push_cast; ring
    rw [split, AddChar.map_add_eq_mul]
    have : (stdAddChar (-((j : ZMod N) * k)) : ℂ) * stdAddChar (-k) - 1 =
        stdAddChar (-((j : ZMod N) * k)) * (stdAddChar (-k) - 1) +
          (stdAddChar (-((j : ZMod N) * k)) - 1) := by ring
    rw [this]
    calc _ ≤ ‖(stdAddChar (-((j : ZMod N) * k)) : ℂ) * (stdAddChar (-k) - 1)‖ +
          ‖(stdAddChar (-((j : ZMod N) * k)) : ℂ) - 1‖ := norm_add_le _ _
      _ ≤ ‖(stdAddChar k : ℂ) - 1‖ + j * ‖(stdAddChar k : ℂ) - 1‖ := by
          rw [norm_mul, norm_stdAddChar, one_mul, step]
          linarith
      _ = ((j + 1 : ℕ) : ℝ) * ‖(stdAddChar k : ℂ) - 1‖ := by push_cast; ring

theorem sum_range_cast_mul_two_le (L : ℕ) : (∑ j ∈ range L, (j : ℝ)) * 2 ≤ L * L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith

/-- The multiplier is within `π L ‖k/N‖` of `1`. -/
theorem norm_one_sub_boxMultiplier_le {L : ℕ} (hL : 0 < L) (k : ZMod N) :
    ‖1 - boxMultiplier L k‖ ≤ π * L * circDist k := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : 0 ≤ circDist k := by
    unfold circDist
    have : (k.val : ℝ) < N := by exact_mod_cast k.val_lt
    positivity
  have rewrite : 1 - boxMultiplier L k =
      (L : ℂ)⁻¹ * ∑ j ∈ range L, (1 - stdAddChar (-((j : ZMod N) * k))) := by
    rw [boxMultiplier, sum_sub_distrib, mul_sub, sum_const, card_range, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ (by exact_mod_cast hL.ne')]
  rw [rewrite, norm_mul, norm_inv, Complex.norm_natCast]
  calc (L : ℝ)⁻¹ * ‖∑ j ∈ range L, (1 - (stdAddChar (-((j : ZMod N) * k)) : ℂ))‖
      ≤ (L : ℝ)⁻¹ * ∑ j ∈ range L, (j : ℝ) * (2 * π * circDist k) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
        rw [norm_sub_rev]
        exact (norm_stdAddChar_neg_nsmul_sub_one_le j k).trans
          (by gcongr; exact norm_stdAddChar_sub_one_le k)
    _ = (L : ℝ)⁻¹ * ((∑ j ∈ range L, (j : ℝ)) * 2) * (π * circDist k) := by
        rw [← sum_mul]; ring
    _ ≤ (L : ℝ)⁻¹ * (L * L) * (π * circDist k) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_range_cast_mul_two_le L) (by positivity))
          (by positivity)
    _ = π * L * circDist k := by field_simp

end Erdos336Real
end

-- Erdos336Real.FourierSplit
section

/-!
# Splitting a spectral sum into low and high frequencies

This is the finite-sum core of the Fourier extraction, with no Fourier analysis.
Think of `a i` as a squared coefficient `‖f̂ i‖²` and `w i` as a squared multiplier
defect `‖1 - m i ²‖²`. The two hypotheses `∑ a² ≤ 1` and `∑ a ≤ 1` come from Parseval.

If the weighted sum `∑ a² w` is at least `β` and low frequencies, where `w ≤ ε²`,
contribute at most `ε²`, then some high frequency carries `a ≥ (β - ε²)/4`.
-/

open Finset

namespace Erdos336Real

/-- Some index with a large weight `w > ε²` has `a ≥ (β - ε²)/4`. -/
theorem exists_high_large {ι : Type*} [Fintype ι] (a w : ι → ℝ) (ε2 β : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw4 : ∀ i, w i ≤ 4)
    (hsq : ∑ i, a i ^ 2 ≤ 1) (hsum : ∑ i, a i ≤ 1) (hε : 0 ≤ ε2)
    (hβ : β ≤ ∑ i, a i ^ 2 * w i) (hgap : ε2 < β) :
    ∃ i, ε2 < w i ∧ (β - ε2) / 4 ≤ a i := by
  classical
  set high := univ.filter fun i ↦ ε2 < w i
  rcases high.eq_empty_or_nonempty with empty | nonempty
  · -- Every frequency is low, so the sum is at most `ε²`.
    have low : ∀ i, w i ≤ ε2 := fun i ↦ by
      by_contra h
      have : i ∈ high := mem_filter.2 ⟨mem_univ _, lt_of_not_ge h⟩
      simp [empty] at this
    have : ∑ i, a i ^ 2 * w i ≤ ε2 := calc
      ∑ i, a i ^ 2 * w i ≤ ∑ i, a i ^ 2 * ε2 :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (low i) (sq_nonneg _)
      _ = ε2 * ∑ i, a i ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ε2 * 1 := mul_le_mul_of_nonneg_left hsq hε
      _ = ε2 := mul_one _
    linarith
  · obtain ⟨i, hi, largest⟩ := high.exists_max_image a nonempty
    have hwi : ε2 < w i := (mem_filter.1 hi).2
    refine ⟨i, hwi, ?_⟩
    -- Each term is at most `ε² a_j² + 4 a_i a_j`.
    have term : ∀ j, a j ^ 2 * w j ≤ ε2 * a j ^ 2 + 4 * a i * a j := by
      intro j
      by_cases hj : ε2 < w j
      · have hle : a j ≤ a i := largest j (mem_filter.2 ⟨mem_univ _, hj⟩)
        have : a j ^ 2 * w j ≤ a j ^ 2 * 4 := mul_le_mul_of_nonneg_left (hw4 j) (sq_nonneg _)
        have : a j ^ 2 ≤ a i * a j := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hle (ha j)
        nlinarith [sq_nonneg (a j), hε]
      · have : a j ^ 2 * w j ≤ a j ^ 2 * ε2 :=
          mul_le_mul_of_nonneg_left (le_of_not_gt hj) (sq_nonneg _)
        nlinarith [ha i, ha j]
    have total : ∑ j, a j ^ 2 * w j ≤ ε2 + 4 * a i := calc
      ∑ j, a j ^ 2 * w j ≤ ∑ j, (ε2 * a j ^ 2 + 4 * a i * a j) := sum_le_sum fun j _ ↦ term j
      _ = ε2 * ∑ j, a j ^ 2 + 4 * a i * ∑ j, a j := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ ε2 * 1 + 4 * a i * 1 := by
        gcongr
        · exact mul_nonneg (by norm_num) (ha i)
      _ = ε2 + 4 * a i := by ring
    linarith

end Erdos336Real
end

-- Erdos336Real.FourierExtraction
section

/-!
# A large Fourier coefficient away from frequency zero

This is Steps 1–2 of §4 in `docs/upper-bound.md`, stated for an arbitrary function
`f : ZMod N → [0, 1]`; in the application `f` is the indicator of a cyclic prefix.

Write `F = f ∗ f`, `f_L = f ∗ boxKernel L` and `G = f_L ∗ f_L` (counting measure), and
`A = ∑ f`. The hypotheses are explicit:

* `F` vanishes on a set `Z`;
* `G ≥ g₀ ≥ 0` on `Z` (in the application, uniform density of the prefix gives this);
* `ε² < β`, where `β = |Z| g₀² / (N A²)`.

Parseval for `F - G`, whose transform is `f̂² (1 - m²)`, gives
`∑ ‖f̂‖⁴ ‖1 - m²‖² ≥ N |Z| g₀²`. Normalizing `a_k = ‖f̂ k‖² / (N A)`, Parseval for `f` and
`F` gives `∑ a ≤ 1` and `∑ a² ≤ 1`, so `exists_high_large` finds a frequency `k` with

* `‖1 - m k ²‖ > ε`, hence `2 π L ‖k/N‖ > ε` (`exists_large_coeff_far`), and
* `‖f̂ k‖² ≥ N A (β - ε²) / 4`.

The separation `ε / (2 π L)` depends on `L` but not on `N`, which is what rules out
low-frequency escape.
-/

open Finset ZMod Real
open scoped ZMod

namespace Erdos336Real

variable {N : ℕ} [NeZero N]

theorem conv_nonneg {f g : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod N) :
    0 ≤ conv f g x :=
  sum_nonneg fun y _ ↦ mul_nonneg (hf y) (hg _)

theorem conv_le_sum {f : ZMod N → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : ZMod N) :
    conv f f x ≤ ∑ y, f y :=
  sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hf0 y) (hf1 _)

theorem sum_conv (f g : ZMod N → ℝ) : ∑ x, conv f g x = (∑ y, f y) * ∑ y, g y := by
  simp only [conv]
  rw [sum_comm, sum_mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sum, ← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl

theorem sum_conv_sq_le {f : ZMod N → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∑ x, conv f f x ^ 2 ≤ (∑ y, f y) ^ 3 := by
  calc ∑ x, conv f f x ^ 2 ≤ ∑ x, (∑ y, f y) * conv f f x :=
        sum_le_sum fun x _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (conv_le_sum hf0 hf1 x) (conv_nonneg hf0 hf0 x)
    _ = (∑ y, f y) ^ 3 := by rw [← mul_sum, sum_conv]; ring

/-- The multiplier of the twice-smoothed function is close to `1` near frequency zero. -/
theorem norm_one_sub_boxMultiplier_sq_le {L : ℕ} (hL : 0 < L) (k : ZMod N) :
    ‖1 - boxMultiplier L k ^ 2‖ ≤ 2 * π * L * circDist k := by
  have factor : 1 - boxMultiplier L k ^ 2 =
      (1 - boxMultiplier L k) * (1 + boxMultiplier L k) := by ring
  have h1 := norm_one_sub_boxMultiplier_le hL k
  have h2 : ‖1 + boxMultiplier L k‖ ≤ 2 := (norm_add_le _ _).trans (by
    rw [norm_one]; linarith [norm_boxMultiplier_le_one hL k])
  rw [factor, norm_mul]
  calc _ ≤ (π * L * circDist k) * 2 :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = 2 * π * L * circDist k := by ring

/-- **Smoothing and Parseval.** Some frequency `k` has a large multiplier defect
`‖1 - m k ²‖ > ε` and a coefficient `‖f̂ k‖² ≥ N A (β - ε²) / 4`. -/
theorem exists_large_coeff_of_smoothed (f : ZMod N → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) {L : ℕ} (hL : 0 < L) (Z : Finset (ZMod N))
    (hZ : ∀ x ∈ Z, conv f f x = 0) {g₀ : ℝ} (hg₀ : 0 ≤ g₀)
    (hG : ∀ x ∈ Z, g₀ ≤ conv (conv f (boxKernel L)) (conv f (boxKernel L)) x)
    {ε : ℝ} (hgap : ε ^ 2 < Z.card * g₀ ^ 2 / (N * (∑ x, f x) ^ 2)) :
    ∃ k : ZMod N, ε ^ 2 < ‖1 - boxMultiplier L k ^ 2‖ ^ 2 ∧
      N * (∑ x, f x) * (Z.card * g₀ ^ 2 / (N * (∑ x, f x) ^ 2) - ε ^ 2) / 4 ≤
        ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by
  set A := ∑ x, f x with hA
  set β := (Z.card : ℝ) * g₀ ^ 2 / (N * A ^ 2) with hβ
  set φ : ZMod N → ℂ := fun x ↦ (f x : ℂ) with hφ
  set m := boxMultiplier (N := N) L with hm
  set fL := conv f (boxKernel L) with hfL
  set F := conv f f with hF
  set G := conv fL fL with hG'
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hA0 : 0 < A := by
    rcases (sum_nonneg fun x _ ↦ hf0 x : 0 ≤ A).lt_or_eq with h | h
    · exact h
    · exfalso
      have : β = 0 := by rw [hβ, show A = 0 from h.symm]; simp
      nlinarith [sq_nonneg ε]
  have hAN : A ≤ N := by
    calc A ≤ ∑ _x : ZMod N, (1 : ℝ) := sum_le_sum fun x _ ↦ hf1 x
      _ = N := by simp
  have hNA : 0 < (N : ℝ) * A := mul_pos hN hA0
  -- Transforms of `F`, `f_L` and `G`.
  have dF : 𝓕 (fun x ↦ ((F x : ℝ) : ℂ)) = 𝓕 φ * 𝓕 φ := by
    rw [show (fun x ↦ ((F x : ℝ) : ℂ)) = conv φ φ from funext fun x ↦ ofReal_conv f f x,
      dft_conv]
  have dfL : 𝓕 (fun x ↦ ((fL x : ℝ) : ℂ)) = 𝓕 φ * m := by
    rw [show (fun x ↦ ((fL x : ℝ) : ℂ)) = conv φ (fun x ↦ (boxKernel L x : ℂ)) from
      funext fun x ↦ ofReal_conv _ _ x, dft_conv, dft_boxKernel]
  have dG : 𝓕 (fun x ↦ ((G x : ℝ) : ℂ)) = (𝓕 φ * m) * (𝓕 φ * m) := by
    rw [show (fun x ↦ ((G x : ℝ) : ℂ)) =
        conv (fun x ↦ ((fL x : ℝ) : ℂ)) (fun x ↦ ((fL x : ℝ) : ℂ)) from
      funext fun x ↦ ofReal_conv _ _ x, dft_conv, dfL]
  have dDiff : ∀ k, 𝓕 (fun x ↦ ((F x - G x : ℝ) : ℂ)) k = 𝓕 φ k ^ 2 * (1 - m k ^ 2) := by
    intro k
    have split : (fun x ↦ ((F x - G x : ℝ) : ℂ)) =
        (fun x ↦ ((F x : ℝ) : ℂ)) - (fun x ↦ ((G x : ℝ) : ℂ)) := by ext x; simp
    rw [split, map_sub, Pi.sub_apply, dF, dG]
    simp only [Pi.mul_apply]
    ring
  -- Parseval for `f`: `∑ ‖f̂‖² ≤ N A`.
  have p1 : ∑ k, ‖𝓕 φ k‖ ^ 2 ≤ N * A := by
    rw [sum_norm_sq_dft]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) hN.le
    simp only [hφ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hf0 x, hf1 x]
  -- Parseval for `F`: `∑ ‖f̂‖⁴ ≤ N A³`.
  have p2 : ∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2 ≤ N * A ^ 3 := by
    have par := sum_norm_sq_dft (fun x ↦ ((F x : ℝ) : ℂ))
    rw [dF] at par
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at par
    calc ∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2 = ∑ k, (‖𝓕 φ k‖ * ‖𝓕 φ k‖) ^ 2 :=
          sum_congr rfl fun k _ ↦ by ring
      _ = N * ∑ x, F x ^ 2 := par
      _ ≤ N * A ^ 3 := mul_le_mul_of_nonneg_left (sum_conv_sq_le hf0 hf1) hN.le
  -- Parseval for `F - G`, which is at least `g₀` in size on `Z`.
  have p3 : N * (Z.card * g₀ ^ 2) ≤ ∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2 * ‖1 - m k ^ 2‖ ^ 2 := by
    have par := sum_norm_sq_dft (fun x ↦ ((F x - G x : ℝ) : ℂ))
    simp only [dDiff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at par
    have low : (Z.card : ℝ) * g₀ ^ 2 ≤ ∑ x, (F x - G x) ^ 2 := by
      calc (Z.card : ℝ) * g₀ ^ 2 = ∑ _x ∈ Z, g₀ ^ 2 := by simp
        _ ≤ ∑ x ∈ Z, (F x - G x) ^ 2 := sum_le_sum fun x hx ↦ by
            rw [show F x = 0 from hZ x hx]
            nlinarith [hG x hx]
        _ ≤ ∑ x, (F x - G x) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
    calc (N : ℝ) * (Z.card * g₀ ^ 2) ≤ N * ∑ x, (F x - G x) ^ 2 :=
          mul_le_mul_of_nonneg_left low hN.le
      _ = _ := by rw [← par]; exact sum_congr rfl fun k _ ↦ by ring
  -- Normalize and split.
  obtain ⟨k, hk, big⟩ := exists_high_large (fun k ↦ ‖𝓕 φ k‖ ^ 2 / (N * A))
    (fun k ↦ ‖1 - m k ^ 2‖ ^ 2) (ε ^ 2) β (fun k ↦ by positivity)
    (fun k ↦ by
      have h1 : ‖1 - m k ^ 2‖ ≤ 2 := by
        calc ‖1 - m k ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖m k ^ 2‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              rw [norm_one, norm_pow]
              gcongr
              exact pow_le_one₀ (norm_nonneg _) (norm_boxMultiplier_le_one hL k)
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (1 - m k ^ 2)])
    (by
      calc ∑ k, (‖𝓕 φ k‖ ^ 2 / (N * A)) ^ 2 = (∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2) / (N * A) ^ 2 := by
            rw [sum_div]; exact sum_congr rfl fun k _ ↦ by ring
        _ ≤ N * A ^ 3 / (N * A) ^ 2 := by gcongr
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have := mul_le_mul_of_nonneg_left hAN (by positivity : (0 : ℝ) ≤ N * A ^ 2)
            nlinarith [this])
    (by rw [← sum_div, div_le_one hNA]; exact p1)
    (sq_nonneg ε)
    (by
      calc β = N * (Z.card * g₀ ^ 2) / (N * A) ^ 2 := by
            rw [hβ]; field_simp
        _ ≤ (∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2 * ‖1 - m k ^ 2‖ ^ 2) / (N * A) ^ 2 := by gcongr
        _ = _ := by rw [sum_div]; exact sum_congr rfl fun k _ ↦ by ring)
    hgap
  refine ⟨k, hk, ?_⟩
  rw [le_div_iff₀ hNA] at big
  linarith

/-- **High-frequency coefficient bound.** Under the hypotheses of
`exists_large_coeff_of_smoothed` with `ε ≥ 0`, the large coefficient sits at a frequency
`k` with `2 π L ‖k/N‖ > ε`, a separation that does not depend on `N`. -/
theorem exists_large_coeff_far (f : ZMod N → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) {L : ℕ} (hL : 0 < L) (Z : Finset (ZMod N))
    (hZ : ∀ x ∈ Z, conv f f x = 0) {g₀ : ℝ} (hg₀ : 0 ≤ g₀)
    (hG : ∀ x ∈ Z, g₀ ≤ conv (conv f (boxKernel L)) (conv f (boxKernel L)) x)
    {ε : ℝ} (hε : 0 ≤ ε) (hgap : ε ^ 2 < Z.card * g₀ ^ 2 / (N * (∑ x, f x) ^ 2)) :
    ∃ k : ZMod N, ε < 2 * π * L * circDist k ∧
      N * (∑ x, f x) * (Z.card * g₀ ^ 2 / (N * (∑ x, f x) ^ 2) - ε ^ 2) / 4 ≤
        ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by
  obtain ⟨k, hk, big⟩ := exists_large_coeff_of_smoothed f hf0 hf1 hL Z hZ hg₀ hG hgap
  refine ⟨k, ?_, big⟩
  have far : ε < ‖1 - boxMultiplier L k ^ 2‖ := by
    by_contra h
    nlinarith [not_lt.1 h, norm_nonneg (1 - boxMultiplier (N := N) L k ^ 2)]
  exact far.trans_le (norm_one_sub_boxMultiplier_sq_le hL k)

end Erdos336Real
end

-- Erdos336Real.FourierUniform
section

/-!
# The extraction with the constants of `docs/upper-bound.md`

§4 of the note feeds `exists_large_coeff_far` from uniform density: the smoothed
prefix `f_L = f ∗ boxKernel L` is at least `c` outside a short exceptional set `E`
(the residues `[0, 2L)` there). This file turns that hypothesis into the note's
constants. If

* `0 ≤ f ≤ 1` and `f ∗ f` vanishes on a set `Z` with `N ≤ 2 |Z|`,
* `c ≤ f_L` outside `E`, where `c > 0` and `7 |E| ≤ N`,

then some frequency `k` has `2 π L ‖k/N‖ > c²/3` and `‖f̂ k‖ ≥ N c² / 6`
(`exists_large_coeff_far_of_uniform`). In normalized measure the coefficient is at
least `c²/6` and the frequency is at least `c²/(6 π L)` from zero, matching
`M ≥ c²/6` and `δ = c²/(6 π L)` in the note.
-/

open Finset ZMod Real
open scoped ZMod

namespace Erdos336Real

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem boxKernel_nonneg (L : ℕ) (x : ZMod N) : 0 ≤ boxKernel L x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- A function that is at least `c` outside `E` has self-convolution at least
`c² (N - 2 |E|)` everywhere. -/
theorem sq_mul_le_conv {g : ZMod N → ℝ} (hg : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 ≤ c)
    (E : Finset (ZMod N)) (hgE : ∀ x ∉ E, c ≤ g x) (x : ZMod N) :
    c ^ 2 * (N - 2 * E.card) ≤ conv g g x := by
  classical
  have term : ∀ y, c ^ 2 * (1 - (if y ∈ E then 1 else 0) - (if x - y ∈ E then 1 else 0)) ≤
      g y * g (x - y) := by
    intro y
    have h0 : 0 ≤ g y * g (x - y) := mul_nonneg (hg y) (hg _)
    by_cases hy : y ∈ E
    · simp only [hy, if_true]
      split_ifs <;> nlinarith [sq_nonneg c]
    · by_cases hxy : x - y ∈ E
      · simp only [hy, hxy, if_true, if_false]
        nlinarith [sq_nonneg c]
      · simp only [hy, hxy, if_false]
        have := mul_le_mul (hgE y hy) (hgE _ hxy) hc (hg y)
        nlinarith
  have s1 : ∑ y : ZMod N, (if y ∈ E then (1 : ℝ) else 0) = E.card := by simp
  have s2 : ∑ y : ZMod N, (if x - y ∈ E then (1 : ℝ) else 0) = E.card := by
    rw [← s1]
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  calc c ^ 2 * (N - 2 * E.card)
      = ∑ y, c ^ 2 * (1 - (if y ∈ E then 1 else 0) - (if x - y ∈ E then 1 else 0)) := by
        rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, s1, s2]
        simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        ring
    _ ≤ conv g g x := sum_le_sum fun y _ ↦ term y

/-- **High-frequency coefficient bound from uniform density**, with the note's constants. -/
theorem exists_large_coeff_far_of_uniform (f : ZMod N → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) {L : ℕ} (hL : 0 < L) (Z : Finset (ZMod N))
    (hZ : ∀ x ∈ Z, conv f f x = 0) (hZcard : N ≤ 2 * Z.card)
    {c : ℝ} (hc : 0 < c) (E : Finset (ZMod N)) (hE : 7 * E.card ≤ N)
    (hfL : ∀ x ∉ E, c ≤ conv f (boxKernel L) x) :
    ∃ k : ZMod N, c ^ 2 / 3 < 2 * π * L * circDist k ∧
      (N * (c ^ 2 / 6)) ^ 2 ≤ ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hE' : 7 * (E.card : ℝ) ≤ N := by exact_mod_cast hE
  have hZ' : (N : ℝ) ≤ 2 * Z.card := by exact_mod_cast hZcard
  set n : ℝ := (N : ℝ) with hn
  set A := ∑ x, f x with hA
  set z : ℝ := (Z.card : ℝ) with hz
  set g₀ := c ^ 2 * (n - 2 * E.card) with hg₀
  have hfL0 : ∀ x, 0 ≤ conv f (boxKernel L) x := conv_nonneg hf0 (boxKernel_nonneg L)
  -- Some residue lies outside `E`, so `f` is not identically zero.
  have hA0 : 0 < A := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ E := by
      by_contra! all
      have : (univ : Finset (ZMod N)) ⊆ E := fun x _ ↦ all x
      have := card_le_card this
      rw [card_univ, ZMod.card] at this
      have := Nat.pos_of_ne_zero (NeZero.ne N)
      omega
    rcases (sum_nonneg fun x _ ↦ hf0 x : 0 ≤ A).lt_or_eq with h | h
    · exact h
    · have zero : ∀ y, f y = 0 := fun y ↦
        (sum_eq_zero_iff_of_nonneg fun y _ ↦ hf0 y).1 h.symm y (mem_univ _)
      have : conv f (boxKernel L) x = 0 := by simp [conv, zero]
      linarith [hfL x hx]
  have hAN : A ≤ n := by
    calc A ≤ ∑ _x : ZMod N, (1 : ℝ) := sum_le_sum fun x _ ↦ hf1 x
      _ = n := by simp [hn]
  have hg₀0 : 0 ≤ g₀ := mul_nonneg (sq_nonneg c) (by linarith)
  have hG : ∀ x ∈ Z, g₀ ≤ conv (conv f (boxKernel L)) (conv f (boxKernel L)) x :=
    fun x _ ↦ sq_mul_le_conv hfL0 hc.le E hfL x
  -- `z g₀² ≥ (25/98) c⁴ n³`.
  have hg₀low : 5 * c ^ 2 * n / 7 ≤ g₀ := by
    rw [hg₀]; nlinarith [sq_nonneg c]
  have hzg : 25 * c ^ 4 * n ^ 3 / 98 ≤ z * g₀ ^ 2 := by
    have sq : (5 * c ^ 2 * n / 7) ^ 2 ≤ g₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hg₀low 2
    have := mul_le_mul hZ' sq (by positivity) (by positivity)
    nlinarith [this]
  have hA2 : A ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hA0.le hAN 2
  have hc4 : 0 < c ^ 4 * n ^ 3 := by positivity
  have hnA2 : 0 < n * A ^ 2 := by positivity
  have hgap : (c ^ 2 / 3) ^ 2 < z * g₀ ^ 2 / (n * A ^ 2) := by
    rw [lt_div_iff₀ hnA2]
    have : (c ^ 2 / 3) ^ 2 * (n * A ^ 2) ≤ (c ^ 2 / 3) ^ 2 * (n * n ^ 2) := by gcongr
    nlinarith [this]
  obtain ⟨k, far, big⟩ := exists_large_coeff_far f hf0 hf1 hL Z hZ hg₀0 hG
    (by positivity : (0 : ℝ) ≤ c ^ 2 / 3) hgap
  refine ⟨k, far, ?_⟩
  refine le_trans ?_ big
  -- Multiply through by `A > 0`.
  set β := z * g₀ ^ 2 / (n * A ^ 2) with hβ
  have hβA : β * (n * A ^ 2) = z * g₀ ^ 2 := by rw [hβ]; field_simp
  refine le_of_mul_le_mul_left ?_ hA0
  have expand : A * (n * A * (β - (c ^ 2 / 3) ^ 2) / 4) =
      (z * g₀ ^ 2 - n * A ^ 2 * (c ^ 2 / 3) ^ 2) / 4 := by
    rw [← hβA]; ring
  rw [expand]
  have l1 : A * (n * (c ^ 2 / 6)) ^ 2 ≤ n * (n * (c ^ 2 / 6)) ^ 2 :=
    mul_le_mul_of_nonneg_right hAN (sq_nonneg _)
  have l2 : n * A ^ 2 * (c ^ 2 / 3) ^ 2 ≤ n * n ^ 2 * (c ^ 2 / 3) ^ 2 := by gcongr
  nlinarith [l1, l2, hzg, hc4]

end Erdos336Real
end

-- Erdos336Real.Prefix
section

/-!
# Prefix sets modulo `h`

§4 of `docs/upper-bound.md` reduces the sumsets `tB ⊆ ℕ` modulo a large `h`, keeping only
their elements below `h`: `S_t = (tB ∩ [0, h)) mod h`. Since every residue has exactly one
representative in `[0, h)`, namely `x.val`, a residue `x` lies in the prefix set of `T` exactly
when `x.val ∈ T` (`mem_prefixSet`).

* `prefixSet T h`: the prefix set, as a `Finset (ZMod h)`.
* `ind S`: the real indicator `1_S`, the function the Fourier extraction applies to.
* `windowCount T m L = |T ∩ [m, m + L)|`, the count in the note's uniform density (U).
* `nsmul_subset_nsmul`: with `0 ∈ B`, the sumsets `t • B` grow with `t`, so the prefix sets
  `S_t` and the counts in (U) do too.
-/

open Finset
open scoped Pointwise Classical

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- The prefix set `(T ∩ [0, h)) mod h`. -/
noncomputable def prefixSet (T : Set ℕ) (h : ℕ) [NeZero h] : Finset (ZMod h) :=
  univ.filter fun x ↦ x.val ∈ T

/-- The real indicator `1_S` of a set of residues. -/
noncomputable def ind (S : Finset (ZMod h)) (x : ZMod h) : ℝ :=
  if x ∈ S then 1 else 0

/-- The number of elements of `T` in the window `[m, m + L)`. -/
noncomputable def windowCount (T : Set ℕ) (m L : ℕ) : ℕ :=
  ((Ico m (m + L)).filter (· ∈ T)).card

@[simp] theorem mem_prefixSet {T : Set ℕ} {x : ZMod h} : x ∈ prefixSet T h ↔ x.val ∈ T := by
  simp [prefixSet]

theorem prefixSet_mono {T T' : Set ℕ} (hT : T ⊆ T') : prefixSet T h ⊆ prefixSet T' h :=
  fun _ hx ↦ mem_prefixSet.2 (hT (mem_prefixSet.1 hx))

omit [NeZero h] in
theorem ind_nonneg (S : Finset (ZMod h)) (x : ZMod h) : 0 ≤ ind S x := by
  unfold ind; split_ifs <;> norm_num

omit [NeZero h] in
theorem ind_le_one (S : Finset (ZMod h)) (x : ZMod h) : ind S x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem windowCount_eq_sum (T : Set ℕ) (m L : ℕ) :
    windowCount T m L = ∑ i ∈ range L, if m + i ∈ T then 1 else 0 := by
  rw [windowCount, card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem windowCount_mono {T T' : Set ℕ} (hT : T ⊆ T') (m L : ℕ) :
    windowCount T m L ≤ windowCount T' m L :=
  card_le_card fun i hi ↦ by
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hT hi.2⟩

/-- With `0 ∈ B`, padding by zeros gives `s • B ⊆ t • B` for `s ≤ t`. -/
theorem nsmul_subset_nsmul {B : Set ℕ} (h0 : 0 ∈ B) {s t : ℕ} (hst : s ≤ t) :
    s • B ⊆ t • B := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [add_nsmul]
  exact Set.subset_add_left _ (Set.zero_mem_nsmul h0)

end Erdos336Real
end

-- Erdos336Real.PrefixBasis
section

/-!
# From a basis to the sumsets of `B = A − min A`

§4 of `docs/upper-bound.md` works with `B = A − a₀`, where `a₀ = min A`, so `0 ∈ B`. A sum of
`K` members of `A` is `K a₀` plus an element of `K • B`, and conversely.

* `represents_of_mem_nsmul` and `exists_mem_nsmul_of_represents`: the two directions.
* `exists_not_mem_nsmul`: if `A` does not cover with `K` summands, then `K • B` misses
  arbitrarily large integers. These are the note's bad integers `n ∉ KB`.
* `exists_gap_bound`: if `A` has order at most `r`, then `r • B` meets every window
  `[x, x + G)` with `x ≥ G`, for one length `G`. The note says that `rB` has bounded gaps.
-/

open Erdos336
open scoped Pointwise

namespace Erdos336Real

variable {A : BasisSet} {a₀ : ℕ}

/-- The set `B = A − a₀`. -/
def shiftSet (A : BasisSet) (a₀ : ℕ) : Set ℕ := {b | A (a₀ + b)}

theorem zero_mem_shiftSet (ha₀ : A a₀) : 0 ∈ shiftSet A a₀ := by
  simpa [shiftSet] using ha₀

/-- An element `m` of `K • B` gives a representation of `K a₀ + m` by `K` members of `A`. -/
theorem represents_of_mem_nsmul {K m : ℕ} (hm : m ∈ K • shiftSet A a₀) :
    Represents A K (K * a₀ + m) := by
  induction K generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    exact ⟨[], rfl, by simp [this], by simp⟩
  | succ K ih =>
    rw [succ_nsmul] at hm
    obtain ⟨m₁, h₁, b, hb, rfl⟩ := Set.mem_add.1 hm
    obtain ⟨xs, len, sum, mem⟩ := ih h₁
    refine ⟨(a₀ + b) :: xs, by simp [len], ?_, ?_⟩
    · simp only [List.sum_cons, sum]
      ring
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact mem x hx

/-- A representation of `n` by `j` members of `A`, all at least `a₀`, is `j a₀` plus an
element of `j • B`. -/
theorem exists_mem_nsmul_of_represents (hmin : ∀ a, A a → a₀ ≤ a) {j n : ℕ}
    (rep : Represents A j n) : ∃ m ∈ j • shiftSet A a₀, n = j * a₀ + m := by
  obtain ⟨xs, rfl, rfl, mem⟩ := rep
  induction xs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, hm, sum⟩ := ih fun y hy ↦ mem y (List.mem_cons_of_mem _ hy)
    have hx := mem x List.mem_cons_self
    have hle := hmin x hx
    refine ⟨(x - a₀) + m, ?_, ?_⟩
    · rw [List.length_cons, succ_nsmul']
      exact Set.add_mem_add (by simpa [shiftSet, Nat.add_sub_cancel' hle] using hx) hm
    · simp only [List.sum_cons, List.length_cons, sum]
      rw [Nat.succ_mul]
      omega

/-- **Bad integers.** If `A` does not cover with `K` summands, then `K • B` misses arbitrarily
large integers. -/
theorem exists_not_mem_nsmul {K : ℕ} (notCover : ¬ CoversExactly A K) (N : ℕ) :
    ∃ n, N ≤ n ∧ n ∉ K • shiftSet A a₀ := by
  by_contra! all
  refine notCover ⟨N + K * a₀, fun n hn ↦ ?_⟩
  have := represents_of_mem_nsmul (all (n - K * a₀) (by omega))
  rwa [Nat.add_sub_cancel' (by omega)] at this

/-- **`rB` has bounded gaps.** If `A` has order at most `r`, then some length `G` has
`r • B` meeting every window `[x, x + G)` with `x ≥ G`. -/
theorem exists_gap_bound {r : ℕ} (order : OrderAtMost A r) (ha₀ : A a₀)
    (hmin : ∀ a, A a → a₀ ≤ a) :
    ∃ G, ∀ x, G ≤ x → ∃ q ∈ r • shiftSet A a₀, x ≤ q ∧ q < x + G := by
  obtain ⟨N, cover⟩ := order
  refine ⟨N + r * a₀ + 1, fun x hx ↦ ?_⟩
  obtain ⟨j, hj, rep⟩ := cover (x + r * a₀) (by omega)
  obtain ⟨m, hm, sum⟩ := exists_mem_nsmul_of_represents hmin rep
  have : j * a₀ ≤ r * a₀ := Nat.mul_le_mul_right a₀ hj
  exact ⟨m, nsmul_subset_nsmul (zero_mem_shiftSet ha₀) hj hm, by omega, by omega⟩

end Erdos336Real
end

-- Erdos336Real.PrefixEmbed
section

/-!
# Sets of naturals as subsets of `ℤ × Unit`

The density modules work in `ℤ × T` with `T` finite. §4 of `docs/upper-bound.md` applies them
to `G = ℤ`, which is `ℤ × Unit` with one-element fibers. `liftSet Y` is the image of `Y ⊆ ℕ`
under the additive map `n ↦ (n, ())`.

* `liftSet_nsmul`: the image of a sumset is the sumset of the image.
* `window_liftSet`: a window starting at a natural `n` has density
  `windowCount Y n R / R`, the count used by (U).
-/

open Finset Erdos336.Density
open scoped Pointwise

namespace Erdos336Real

/-- The additive embedding `n ↦ (n, ())` of `ℕ` into `ℤ × Unit`. -/
def embed : ℕ →+ ℤ × Unit := (AddMonoidHom.inl ℤ Unit).comp (Nat.castAddMonoidHom ℤ)

@[simp] theorem embed_apply (n : ℕ) : embed n = ((n : ℤ), ()) := rfl

/-- A set of naturals, as a subset of `ℤ × Unit`. -/
def liftSet (Y : Set ℕ) : Set (ℤ × Unit) := embed '' Y

theorem liftSet_mono {Y Y' : Set ℕ} (h : Y ⊆ Y') : liftSet Y ⊆ liftSet Y' :=
  Set.image_mono h

theorem liftSet_nsmul (Y : Set ℕ) (k : ℕ) : liftSet (k • Y) = k • liftSet Y :=
  Set.image_nsmul embed Y k

theorem mem_liftSet_natCast {Y : Set ℕ} {n : ℕ} : ((n : ℤ), ()) ∈ liftSet Y ↔ n ∈ Y := by
  constructor
  · rintro ⟨m, hm, hmn⟩
    have : (m : ℤ) = n := congrArg Prod.fst hmn
    exact (Int.ofNat_inj.1 this) ▸ hm
  · exact fun hn ↦ ⟨n, hn, rfl⟩

theorem count_liftSet (Y : Set ℕ) (n R : ℕ) : count (liftSet Y) n R = windowCount Y n R := by
  classical
  rw [windowCount_eq_sum, count]
  refine sum_congr rfl fun i _ ↦ ?_
  have : ((n : ℤ) + i, ()) ∈ liftSet Y ↔ n + i ∈ Y := by
    rw [← mem_liftSet_natCast]; push_cast; rfl
  by_cases h : n + i ∈ Y <;> simp [fiber, this, h]

/-- A window of `liftSet Y` starting at a natural `n` has density `windowCount Y n R / R`. -/
theorem window_liftSet (Y : Set ℕ) (n R : ℕ) :
    window (liftSet Y) n R = windowCount Y n R / R := by
  simp [window, count_liftSet]

end Erdos336Real
end

-- Erdos336Real.PrefixWeakDensity
section

/-!
# The sumset `rB` has uniform density at least `1 / r` and generates `ℤ`

§4 of `docs/upper-bound.md` applies (G1) to `X = rB` in `G = ℤ`, where `B = A − min A` and `A`
has order at most `r`. This file supplies two hypotheses of (G1).

* `le_mul_windowCount`: every large `x` is `j a₀ + y` with `1 ≤ j ≤ r` and `y ∈ rB`, so a
  window of length `R` far out satisfies `R ≤ r |rB ∩ I|`, where `I` is the window extended
  down by `r a₀`. This is the note's `|I| ≤ r |rB ∩ I| + r² a`.
* `inv_le_density_liftSet`: hence `d(rB) ≥ 1 / r`.
* `mem_nsmul_sub_liftSet`: if `A` covers with `D` summands, then `DB` contains two consecutive
  integers, so `±1 ∈ D(rB − rB)` and every integer lies in some `m (rB − rB)`.
-/

open Finset Filter Erdos336 Erdos336.Density
open scoped Pointwise Topology

namespace Erdos336Real

variable {A : BasisSet} {a₀ r : ℕ}

/-- **Weak order covers windows by `r` shifts of `rB`.** -/
theorem le_mul_windowCount (order : OrderAtMost A r) (ha₀ : A a₀) (hmin : ∀ a, A a → a₀ ≤ a) :
    ∃ N, ∀ m, N ≤ m → ∀ R, R ≤ r * windowCount (r • shiftSet A a₀) m (R + r * a₀) := by
  classical
  obtain ⟨N, cover⟩ := order
  refine ⟨N + 1, fun m hm R ↦ ?_⟩
  set Q := r • shiftSet A a₀
  set I := Ico (m + r * a₀) (m + r * a₀ + R)
  set W := (Ico m (m + (R + r * a₀))).filter (· ∈ Q)
  -- Every `x ∈ I` is `j a₀ + y` with `1 ≤ j ≤ r` and `y ∈ rB`.
  have cover' : I ⊆ (Icc 1 r).biUnion fun j ↦ I.filter fun x ↦ x - j * a₀ ∈ Q := by
    intro x hx
    have hxI := mem_Ico.1 hx
    obtain ⟨j, hj, rep⟩ := cover x (by omega)
    obtain ⟨y, hy, hxy⟩ := exists_mem_nsmul_of_represents hmin rep
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | pos
      · have : y = 0 := by simpa using hy
        omega
      · exact pos
    refine mem_biUnion.2 ⟨j, mem_Icc.2 ⟨hj1, hj⟩, mem_filter.2 ⟨hx, ?_⟩⟩
    rw [hxy, Nat.add_sub_cancel_left]
    exact nsmul_subset_nsmul (zero_mem_shiftSet ha₀) hj hy
  -- Each shift `x ↦ x − j a₀` maps its part of `I` into `rB ∩ [m, m + R + r a₀)`.
  have part : ∀ j ∈ Icc 1 r, (I.filter fun x ↦ x - j * a₀ ∈ Q).card ≤ W.card := by
    intro j hj
    have hja : j * a₀ ≤ r * a₀ := Nat.mul_le_mul_right a₀ (mem_Icc.1 hj).2
    refine card_le_card_of_injOn (· - j * a₀) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    · obtain ⟨hxI, hxQ⟩ := mem_filter.1 hx
      have := mem_Ico.1 hxI
      show x - j * a₀ ∈ (W : Set ℕ)
      exact mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hxQ⟩)
    · have := mem_Ico.1 (mem_filter.1 hx).1
      have := mem_Ico.1 (mem_filter.1 hy).1
      simp only at hxy
      omega
  calc R = I.card := by simp [I]
    _ ≤ _ := card_le_card cover'
    _ ≤ ∑ j ∈ Icc 1 r, (I.filter fun x ↦ x - j * a₀ ∈ Q).card := card_biUnion_le
    _ ≤ ∑ _j ∈ Icc 1 r, W.card := sum_le_sum part
    _ = r * windowCount Q m (R + r * a₀) := by simp [W, windowCount]

/-- **`d(rB) ≥ 1 / r`.** -/
theorem inv_le_density_liftSet (order : OrderAtMost A r) (ha₀ : A a₀)
    (hmin : ∀ a, A a → a₀ ≤ a) (hr : 0 < r) :
    1 / (r : ℝ) ≤ density (liftSet (r • shiftSet A a₀)) := by
  obtain ⟨N, cover⟩ := le_mul_windowCount order ha₀ hmin
  set C := r * a₀
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- The level `R / (r (R + C))` is reached by every far window of length `R + C`.
  have level : ∀ R : ℕ, 0 < R →
      1 / (r : ℝ) * (R / (R + C : ℕ)) ≤ density (liftSet (r • shiftSet A a₀)) := by
    intro R hR
    refine le_density ⟨R + C, by omega, ?_⟩
    filter_upwards [eventually_ge_atTop (N : ℤ)] with n hn
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ n)
    have hRC : (0 : ℝ) < (R + C : ℕ) := by exact_mod_cast (by omega : 0 < R + C)
    rw [window_liftSet, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hRC]
    have h : (R : ℝ) ≤ r * windowCount (r • shiftSet A a₀) m (R + C) := by
      exact_mod_cast cover m (by omega) R
    calc (R : ℝ) * (R + C : ℕ) ≤ (r * windowCount (r • shiftSet A a₀) m (R + C)) * (R + C : ℕ) :=
          mul_le_mul_of_nonneg_right h hRC.le
      _ = _ := by ring
  have lim : Tendsto (fun R : ℕ ↦ 1 / (r : ℝ) * (R / (R + C : ℕ))) atTop (𝓝 (1 / r * 1)) := by
    refine tendsto_const_nhds.mul ?_
    simpa using tendsto_natCast_div_add_atTop (C : ℝ)
  rw [← mul_one (1 / (r : ℝ))]
  exact le_of_tendsto lim (eventually_gt_atTop 0 |>.mono level)

/-- **`rB` generates `ℤ`.** If `A` covers with `D` summands, every element of `ℤ × Unit` lies
in some `m (rB − rB)`. -/
theorem mem_nsmul_sub_liftSet {D : ℕ} (covers : CoversExactly A D) (ha₀ : A a₀)
    (hmin : ∀ a, A a → a₀ ≤ a) (hr : 1 ≤ r) (g : ℤ × Unit) :
    ∃ m : ℕ, g ∈ m • (liftSet (r • shiftSet A a₀) - liftSet (r • shiftSet A a₀)) := by
  obtain ⟨N, cover⟩ := covers
  set X := liftSet (r • shiftSet A a₀)
  -- Two consecutive integers in `DB ⊆ D (rB)`.
  obtain ⟨y₁, hy₁, e₁⟩ := exists_mem_nsmul_of_represents hmin (cover N le_rfl)
  obtain ⟨y₂, hy₂, e₂⟩ := exists_mem_nsmul_of_represents hmin (cover (N + 1) (by omega))
  have sub : D • shiftSet A a₀ ⊆ D • (r • shiftSet A a₀) := by
    rw [← mul_nsmul]
    exact nsmul_subset_nsmul (zero_mem_shiftSet ha₀) (Nat.le_mul_of_pos_left D hr)
  have mem : ∀ y ∈ D • shiftSet A a₀, embed y ∈ D • X := fun y hy ↦ by
    rw [← liftSet_nsmul]; exact ⟨y, sub hy, rfl⟩
  have pm : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ((ε, ()) : ℤ × Unit) ∈ D • (X - X) := by
    rintro ε (rfl | rfl) <;> rw [nsmul_sub]
    · refine ⟨_, mem y₂ hy₂, _, mem y₁ hy₁, ?_⟩
      ext; simp; omega
    · refine ⟨_, mem y₁ hy₁, _, mem y₂ hy₂, ?_⟩
      ext; simp; omega
  obtain ⟨z, u⟩ := g
  obtain ⟨n, hz | hz⟩ := Int.eq_nat_or_neg z
  · refine ⟨n * D, ?_⟩
    rw [mul_comm, mul_nsmul]
    convert Set.nsmul_mem_nsmul (n := n) (pm 1 (Or.inl rfl)) using 1
    ext; simp [hz]
  · refine ⟨n * D, ?_⟩
    rw [mul_comm, mul_nsmul]
    convert Set.nsmul_mem_nsmul (n := n) (pm (-1) (Or.inr rfl)) using 1
    ext; simp [hz]

end Erdos336Real
end

-- Erdos336Real.FourierTranslation
section

/-!
# Near-invariance under translation (§4, Step 3)

If translating `f` by `b` changes it little in `L¹`, then every large Fourier coefficient
sits at a frequency `k` for which `b k / N` is close to an integer. Precisely
(`norm_dft_mul_circDist_le`):

`‖f̂ k‖ · 4 ‖b k / N‖ ≤ ∑ₓ |f (x - b) - f x|`.

This combines three facts:

* `dft_translate`: translation by `b` multiplies `f̂ k` by `e(-b k / N)`;
* `norm_dft_le`: `‖ĝ k‖ ≤ ∑ ‖g‖`;
* `four_mul_circDist_le`: `‖e(j/N) - 1‖ ≥ 4 ‖j/N‖`, by Jordan's inequality `sin x ≥ 2x/π`.

`circDist_mul_le` restates it in the form the note uses: a coefficient of size at least
`N M` and an `L¹` defect at most `D` give `‖b k / N‖ ≤ D / (4 N M)`.
-/

open Finset ZMod Real ComplexConjugate
open scoped ZMod

namespace Erdos336Real

variable {N : ℕ} [NeZero N]

theorem circDist_nonneg (k : ZMod N) : 0 ≤ circDist k := by
  unfold circDist
  have : (k.val : ℝ) < N := by exact_mod_cast k.val_lt
  positivity

/-- `‖e(j/N) - 1‖ ≥ 4 ‖j/N‖`. -/
theorem four_mul_circDist_le (j : ZMod N) : 4 * circDist j ≤ ‖(stdAddChar j : ℂ) - 1‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hv : (j.val : ℝ) < N := by exact_mod_cast j.val_lt
  have hv0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have eq : ‖(stdAddChar j : ℂ) - 1‖ = 2 * |Real.sin (π * j.val / N)| := by
    rw [stdAddChar_apply, toCircle_apply]
    have : 2 * π * Complex.I * (j.val : ℂ) / N = Complex.I * ((2 * π * j.val / N : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    congr 3
    ring
  -- Jordan's inequality at `π t` for `0 ≤ t ≤ 1/2`.
  have jordan : ∀ t : ℝ, 0 ≤ t → 2 * t ≤ 1 → 2 * t ≤ Real.sin (π * t) := by
    intro t ht0 ht1
    have s := Real.mul_le_sin (x := π * t) (by positivity) (by nlinarith [Real.pi_pos])
    have : 2 / π * (π * t) = 2 * t := by field_simp
    linarith
  rw [eq, circDist]
  rcases le_total (j.val : ℝ) (N - j.val) with h | h
  · rw [min_eq_left h]
    have s := jordan (j.val / N) (by positivity) (by rw [← mul_div_assoc, div_le_one hN]; linarith)
    rw [← mul_div_assoc, ← mul_div_assoc] at s
    have : 4 * ((j.val : ℝ) / N) = 2 * (2 * j.val / N) := by ring
    linarith [le_abs_self (Real.sin (π * j.val / N))]
  · rw [min_eq_right h]
    have hs : Real.sin (π * j.val / N) = Real.sin (π * ((N - j.val) / N)) := by
      rw [← Real.sin_pi_sub]
      congr 1
      field_simp
    have s := jordan ((N - j.val) / N) (div_nonneg (by linarith) hN.le)
      (by rw [← mul_div_assoc, div_le_one hN]; linarith)
    rw [hs]
    linarith [le_abs_self (Real.sin (π * ((N - j.val) / N)))]

/-- Translating by `b` multiplies the transform by `e(-b k / N)`. -/
theorem dft_translate (f : ZMod N → ℂ) (b k : ZMod N) :
    𝓕 (fun x ↦ f (x - b)) k = stdAddChar (-(b * k)) * 𝓕 f k := by
  rw [dft_apply, dft_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply, smul_eq_mul]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 1
  congr 1
  ring

theorem norm_dft_le (g : ZMod N → ℂ) (k : ZMod N) : ‖𝓕 g k‖ ≤ ∑ x, ‖g x‖ := by
  rw [dft_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ ↦ ?_))
  rw [norm_smul, norm_stdAddChar, one_mul]

/-- **Step 3.** A coefficient times the distance of `b k / N` from the integers is at most
the `L¹` change of `f` under translation by `b`. -/
theorem norm_dft_mul_circDist_le (f : ZMod N → ℝ) (b k : ZMod N) :
    ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ * (4 * circDist (b * k)) ≤ ∑ x, |f (x - b) - f x| := by
  set φ : ZMod N → ℂ := fun x ↦ (f x : ℂ) with hφ
  have diff : 𝓕 (fun x ↦ ((f (x - b) - f x : ℝ) : ℂ)) k =
      (stdAddChar (-(b * k)) - 1) * 𝓕 φ k := by
    have split : (fun x ↦ ((f (x - b) - f x : ℝ) : ℂ)) = (fun x ↦ φ (x - b)) - φ := by
      ext x; simp [hφ]
    rw [split, map_sub, Pi.sub_apply, dft_translate]
    ring
  have bound := norm_dft_le (fun x ↦ ((f (x - b) - f x : ℝ) : ℂ)) k
  rw [diff, norm_mul] at bound
  simp only [Complex.norm_real, Real.norm_eq_abs] at bound
  have conjEq : ‖(stdAddChar (-(b * k)) : ℂ) - 1‖ = ‖(stdAddChar (b * k) : ℂ) - 1‖ := by
    have := Complex.norm_conj ((stdAddChar (b * k) : ℂ) - 1)
    simpa [AddChar.map_neg_eq_conj] using this
  rw [conjEq] at bound
  calc ‖𝓕 φ k‖ * (4 * circDist (b * k)) = 4 * circDist (b * k) * ‖𝓕 φ k‖ := by ring
    _ ≤ ‖(stdAddChar (b * k) : ℂ) - 1‖ * ‖𝓕 φ k‖ :=
        mul_le_mul_of_nonneg_right (four_mul_circDist_le _) (norm_nonneg _)
    _ ≤ _ := bound

/-- Step 3 in the note's form: a coefficient of size at least `N M` and an `L¹`
translation defect at most `D` give `‖b k / N‖ ≤ D / (4 N M)`. -/
theorem circDist_mul_le (f : ZMod N → ℝ) (b k : ZMod N) {M D : ℝ} (hM : 0 < M)
    (large : N * M ≤ ‖𝓕 (fun x ↦ (f x : ℂ)) k‖) (defect : ∑ x, |f (x - b) - f x| ≤ D) :
    circDist (b * k) ≤ D / (4 * N * M) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have step := norm_dft_mul_circDist_le f b k
  have h0 := circDist_nonneg (b * k)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right large (by positivity : (0 : ℝ) ≤ 4 * circDist (b * k))]

end Erdos336Real
end

-- Erdos336Real.FourierLimit
section

/-!
# The limiting character (§4, Step 4)

Each bad residue in §4 gives a modulus `N i`, a frequency `k i ∈ ZMod (N i)` with a large
coefficient, and Step 3's bound at every `b ∈ B`. Mapped to the unit circle by
`ZMod.toAddCircle`, the frequencies `θ i = k i / N i` have a convergent subsequence. The
lower bound `δ ≤ ‖θ i‖` survives in the limit, and the error term `b / N i` in Step 3
disappears because `b` is fixed while `N i → ∞`.

* `circDist_eq_norm_toAddCircle`: `circDist` is the norm on `UnitAddCircle`.
* `exists_limit_of_bounds`: the compactness argument, for any sequence on the circle.
* `exists_thin_character`: Steps 3 and 4 together. A coefficient of size at least `N i · M`
  at a frequency at least `δ` from zero, with `L¹` translation defect at most
  `2 (N i · η + b)` for each `b ∈ B`, gives `θ` with `‖θ‖ ≥ δ` and `‖b θ‖ ≤ η / (2M)`
  for every `b ∈ B`.

With `M = c²/6` from `exists_large_coeff_far_of_uniform`, the last bound is `3η/c²`,
as in `docs/upper-bound.md`.
-/

open Finset ZMod Filter Topology
open scoped ZMod

namespace Erdos336Real

/-- `circDist` is the distance to the nearest integer, read on the unit circle. -/
theorem circDist_eq_norm_toAddCircle {N : ℕ} [NeZero N] (j : ZMod N) :
    circDist j = ‖toAddCircle j‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hv : (j.val : ℝ) < N := by exact_mod_cast j.val_lt
  have hv0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  rw [toAddCircle_apply, circDist]
  rcases le_total (j.val : ℝ) (N - j.val) with h | h
  · rw [min_eq_left h, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2,
      abs_of_nonneg (by positivity)]
    rw [abs_one, abs_of_nonneg (by positivity), div_le_iff₀ hN]
    linarith
  · have shift : ((j.val / N - 1 : ℝ) : UnitAddCircle) = ((j.val / N : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hle : (j.val : ℝ) / N ≤ 1 := (div_le_one hN).2 hv.le
    rw [min_eq_right h, ← shift,
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2,
      abs_of_nonpos (by linarith)]
    · field_simp
      ring
    · have half : (1 : ℝ) / 2 ≤ j.val / N := by rw [le_div_iff₀ hN]; linarith
      rw [abs_one, abs_of_nonpos (by linarith)]
      linarith

theorem toAddCircle_natCast_mul {N : ℕ} [NeZero N] (b : ℕ) (k : ZMod N) :
    toAddCircle ((b : ZMod N) * k) = b • toAddCircle k := by
  rw [← nsmul_eq_mul, map_nsmul]

/-- **Compactness.** If `‖θ n‖ ≥ δ` eventually, and for each `b ∈ B` eventually
`‖b θ n‖ ≤ C₁ + C₂ b / h n` with `h n → ∞`, then some `θ` has `‖θ‖ ≥ δ` and `‖b θ‖ ≤ C₁`
for every `b ∈ B`. -/
theorem exists_limit_of_bounds (θ : ℕ → UnitAddCircle) (h : ℕ → ℝ)
    (hh : Tendsto h atTop atTop) {δ C₁ C₂ : ℝ} (B : Set ℕ)
    (far : ∀ᶠ n in atTop, δ ≤ ‖θ n‖)
    (near : ∀ b ∈ B, ∀ᶠ n in atTop, ‖b • θ n‖ ≤ C₁ + C₂ * b / h n) :
    ∃ θ' : UnitAddCircle, δ ≤ ‖θ'‖ ∧ ∀ b ∈ B, ‖b • θ'‖ ≤ C₁ := by
  obtain ⟨θ', -, φ, hφ, lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set UnitAddCircle)).tendsto_subseq
      (fun n ↦ Set.mem_univ (θ n))
  refine ⟨θ', ?_, fun b hb ↦ ?_⟩
  · exact ge_of_tendsto ((continuous_norm.tendsto θ').comp lim) (hφ.tendsto_atTop.eventually far)
  · have limNorm : Tendsto (fun n ↦ ‖b • θ (φ n)‖) atTop (𝓝 ‖b • θ'‖) :=
      ((continuous_id.nsmul b).norm.tendsto θ').comp lim
    have limBound : Tendsto (fun n ↦ C₁ + C₂ * b / h (φ n)) atTop (𝓝 C₁) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (hh.comp hφ.tendsto_atTop))
    exact le_of_tendsto_of_tendsto limNorm limBound (hφ.tendsto_atTop.eventually (near b hb))

/-- **Steps 3 and 4.** Moduli `N i → ∞`, frequencies `k i` at least `δ` from zero with
coefficients at least `N i · M`, and `L¹` translation defects at most `2 (N i · η + b)` for
each fixed `b ∈ B` give a limit `θ` with `‖θ‖ ≥ δ` and `‖b θ‖ ≤ η / (2M)` on `B`. -/
theorem exists_thin_character {N : ℕ → ℕ} [∀ i, NeZero (N i)]
    (hN : Tendsto (fun i ↦ (N i : ℝ)) atTop atTop)
    (f : ∀ i, ZMod (N i) → ℝ) (k : ∀ i, ZMod (N i)) {M δ η : ℝ} (hM : 0 < M)
    (large : ∀ᶠ i in atTop, (N i : ℝ) * M ≤ ‖𝓕 (fun x ↦ (f i x : ℂ)) (k i)‖)
    (far : ∀ᶠ i in atTop, δ ≤ circDist (k i)) (B : Set ℕ)
    (shift : ∀ b ∈ B, ∀ᶠ i in atTop,
      ∑ x, |f i (x - (b : ZMod (N i))) - f i x| ≤ 2 * ((N i : ℝ) * η + b)) :
    ∃ θ : UnitAddCircle, δ ≤ ‖θ‖ ∧ ∀ b ∈ B, ‖b • θ‖ ≤ η / (2 * M) := by
  refine exists_limit_of_bounds (fun i ↦ toAddCircle (k i)) (fun i ↦ (N i : ℝ)) hN
    (C₂ := 1 / (2 * M)) B ?_ fun b hb ↦ ?_
  · filter_upwards [far] with i hi
    rwa [← circDist_eq_norm_toAddCircle]
  · filter_upwards [large, shift b hb] with i hl hs
    have hNi : (0 : ℝ) < N i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N i))
    rw [← toAddCircle_natCast_mul, ← circDist_eq_norm_toAddCircle]
    refine (circDist_mul_le (f i) _ (k i) hM hl hs).trans (le_of_eq ?_)
    field_simp
    ring

end Erdos336Real
end

-- Erdos336Real.FourierArcLift
section

/-!
# Real lifts of a basis from a thin character

`exists_thin_character` yields `θ` on the unit circle with `‖b θ‖ ≤ ε` for every
`b ∈ B = A - a₀`, where `a₀ = min A`. This file turns it into the lifts that
`RegionBasis` consumes.

* `liftOf θ a₀ a = a θ - round ((a - a₀) θ)`. It has the form `a θ + j` with `j ∈ ℤ`
  (`liftOf_eq`). For `a ∈ A` it lies within `ε` of `a₀ θ` (`liftOf_mem`), so the lifts of
  `A` fill an interval of width `2ε`.
* `exists_lt_of_coversExactly`: if `A` covers every large integer with exactly `k`
  summands and `θ` is not an integer, then any lifts `y a ≡ a θ (mod 1)` take two distinct
  values on `A`. Otherwise all lifts equal some `c`. Then `n θ ≡ k c ≡ (n + 1) θ (mod 1)`,
  so `θ` is an integer.
-/

open Erdos336

namespace Erdos336Real

/-- The lift of `a` relative to the base point `a₀`. -/
noncomputable def liftOf (θ : ℝ) (a₀ a : ℕ) : ℝ := a * θ - round (((a : ℝ) - a₀) * θ)

theorem liftOf_eq (θ : ℝ) (a₀ a : ℕ) : ∃ j : ℤ, liftOf θ a₀ a = a * θ + j :=
  ⟨-round (((a : ℝ) - a₀) * θ), by rw [liftOf]; push_cast; ring⟩

/-- A thin character puts the lifts of `A` within `ε` of `a₀ θ`. -/
theorem liftOf_mem {A : BasisSet} {θ ε : ℝ} {a₀ : ℕ} (hmin : ∀ a, A a → a₀ ≤ a)
    (near : ∀ b, A (a₀ + b) → ‖b • (θ : UnitAddCircle)‖ ≤ ε) {a : ℕ} (ha : A a) :
    a₀ * θ - ε ≤ liftOf θ a₀ a ∧ liftOf θ a₀ a ≤ a₀ * θ + ε := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (hmin a ha)
  have bound := near b ha
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] at bound
  have shift : ((a₀ + b : ℕ) : ℝ) - a₀ = b := by push_cast; ring
  rw [liftOf, shift]
  have := abs_le.1 bound
  push_cast
  constructor <;> linarith [this.1, this.2]

/-- **Distinct values from finite exact order.** Lifts `y a ≡ a θ (mod 1)` of a set that
covers every large integer with exactly `k` summands take two distinct values on `A`,
unless `θ` is an integer. -/
theorem exists_lt_of_coversExactly {A : BasisSet} {k : ℕ} (covers : CoversExactly A k)
    {θ : ℝ} {y : ℕ → ℝ} (lift : ∀ a, A a → ∃ j : ℤ, y a = a * θ + j)
    (notInt : ∀ m : ℤ, θ ≠ m) : ∃ u v, A u ∧ A v ∧ y u < y v := by
  by_contra! allEq
  obtain ⟨N₀, cover⟩ := covers
  obtain ⟨xs, length, sum, members⟩ := cover (N₀ + 1) (by omega)
  obtain ⟨xs', length', sum', members'⟩ := cover (N₀ + 2) (by omega)
  -- `xs` is nonempty because its sum is positive; its first member fixes the common lift.
  obtain ⟨u, hu⟩ : ∃ u, u ∈ xs := by
    cases xs with
    | nil => simp at sum
    | cons x _ => exact ⟨x, List.mem_cons_self⟩
  have const : ∀ a, A a → y a = y u := fun a ha ↦
    le_antisymm (allEq u a (members u hu) ha) (allEq a u ha (members u hu))
  have lift' : ∀ a, A a → ∃ j : ℤ, y a = a * θ + 0 + j * 1 := fun a ha ↦ by
    obtain ⟨j, hj⟩ := lift a ha
    exact ⟨j, by rw [hj]; ring⟩
  have arc : ∀ a, A a → y u ≤ y a ∧ y a ≤ y u + 0 := fun a ha ↦ by
    rw [const a ha]; constructor <;> linarith
  obtain ⟨J, lifted, low, high⟩ := liftedSum members lift' arc
  obtain ⟨J', lifted', low', high'⟩ := liftedSum members' lift' arc
  rw [sum] at lifted
  rw [length] at lifted low high
  rw [sum'] at lifted'
  rw [length'] at lifted' low' high'
  push_cast at lifted lifted'
  -- Both lifted sums equal `k y u`, so `θ = J - J'`.
  apply notInt (J - J')
  push_cast
  linarith

end Erdos336Real
end

-- Erdos336Real.FourierArc
section

/-!
# A short interval with near-extremal endpoints

§1 of `docs/upper-bound.md` takes lifts of `A` in an arc of width `w` and two members
`u, v` whose lift difference `s = y v - y u` satisfies `s ≥ (1 - 1/r) w`. Then `w` is
essentially the actual diameter of the lifts, and `d / s` is controlled by `d / w`.

* `exists_near_extremal`: bounded lifts with two distinct values have an interval
  `[γ, γ + w]` from their infimum to their supremum. For any `0 < η ≤ 1` there are members
  `u, v` with `y u < y v` and `(1 - η) w < y v - y u`. This avoids assuming the supremum is
  attained.
* `exists_arc_of_thin_character`: a character `θ` with `‖θ‖ ≥ δ > 0` and `‖b θ‖ ≤ ε` on
  `B = A - min A`, for `A` with finite exact order, gives a real `θr` representing `θ`,
  lifts `y a = a θr + j`, an interval of width `0 < w ≤ 2ε`, and near-extremal members
  `u, v`. These are the hypotheses of `RegionBasis`.
* `OrderAtMost.three_div_le_of_thin_character`: feeding them to
  `OrderAtMost.three_div_le_of_thinCharacter` gives `3 / w ≤ (r + 2)²`, as a check that
  the interfaces compose.

Building §1's lattice, including its vertical kernel `d`, belongs to the geometry
modules. Producing `ε` from the prefix sets belongs to the `L¹` defect modules.
-/

open Erdos336

namespace Erdos336Real

/-- **Near-extremal endpoints.** Bounded lifts with two distinct values fit in
`[γ, γ + w]` with `0 < w ≤ hi - lo`, and some members satisfy
`(1 - η) w < y v - y u` and `y u < y v`. -/
theorem exists_near_extremal {A : BasisSet} {y : ℕ → ℝ} {lo hi : ℝ}
    (bounds : ∀ a, A a → lo ≤ y a ∧ y a ≤ hi) {u₀ v₀ : ℕ} (hu₀ : A u₀) (hv₀ : A v₀)
    (lt : y u₀ < y v₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ γ w : ℝ, ∃ u v : ℕ, A u ∧ A v ∧ 0 < w ∧ w ≤ hi - lo ∧
      (∀ a, A a → γ ≤ y a ∧ y a ≤ γ + w) ∧ y u < y v ∧ (1 - η) * w < y v - y u := by
  set S : Set ℝ := {t | ∃ a, A a ∧ y a = t} with hS
  have mem : ∀ a, A a → y a ∈ S := fun a ha ↦ ⟨a, ha, rfl⟩
  have ne : S.Nonempty := ⟨_, mem u₀ hu₀⟩
  have above : BddAbove S := ⟨hi, by rintro _ ⟨a, ha, rfl⟩; exact (bounds a ha).2⟩
  have below : BddBelow S := ⟨lo, by rintro _ ⟨a, ha, rfl⟩; exact (bounds a ha).1⟩
  have leSup : ∀ a, A a → y a ≤ sSup S := fun a ha ↦ le_csSup above (mem a ha)
  have infLe : ∀ a, A a → sInf S ≤ y a := fun a ha ↦ csInf_le below (mem a ha)
  have hiBound : sSup S ≤ hi := csSup_le ne (by rintro _ ⟨a, ha, rfl⟩; exact (bounds a ha).2)
  have loBound : lo ≤ sInf S := le_csInf ne (by rintro _ ⟨a, ha, rfl⟩; exact (bounds a ha).1)
  set w := sSup S - sInf S with hw
  have wpos : 0 < w := by linarith [leSup v₀ hv₀, infLe u₀ hu₀]
  have ηw : 0 < η * w := mul_pos hη wpos
  obtain ⟨_, ⟨v, hv, rfl⟩, vBig⟩ :=
    exists_lt_of_lt_csSup ne (by linarith : sSup S - η * w / 2 < sSup S)
  obtain ⟨_, ⟨u, hu, rfl⟩, uSmall⟩ :=
    exists_lt_of_csInf_lt ne (by linarith : sInf S < sInf S + η * w / 2)
  have gap : (1 - η) * w < y v - y u := by linarith
  have nonneg : 0 ≤ (1 - η) * w := mul_nonneg (by linarith) wpos.le
  exact ⟨sInf S, w, u, v, hu, hv, wpos, by linarith,
    fun a ha ↦ ⟨infLe a ha, by linarith [leSup a ha]⟩, by linarith, gap⟩

/-- **From the limiting character to lifts in a short interval.** -/
theorem exists_arc_of_thin_character {A : BasisSet} {k : ℕ} (covers : CoversExactly A k)
    {a₀ : ℕ} (hmin : ∀ a, A a → a₀ ≤ a) {θ : UnitAddCircle} {δ ε η : ℝ} (hδ : 0 < δ)
    (far : δ ≤ ‖θ‖) (near : ∀ b, A (a₀ + b) → ‖b • θ‖ ≤ ε) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (θr : ℝ) (y : ℕ → ℝ) (γ w : ℝ) (u v : ℕ),
      (θr : UnitAddCircle) = θ ∧ (∀ a, A a → ∃ j : ℤ, y a = a * θr + j) ∧
      (∀ a, A a → γ ≤ y a ∧ y a ≤ γ + w) ∧ 0 < w ∧ w ≤ 2 * ε ∧
      A u ∧ A v ∧ y u < y v ∧ (1 - η) * w < y v - y u := by
  obtain ⟨θr, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have notInt : ∀ m : ℤ, θr ≠ m := by
    intro m hm
    have zero : ((θr : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by rw [hm]; simp⟩
    have : ‖((θr : ℝ) : UnitAddCircle)‖ = 0 := by rw [zero, norm_zero]
    change δ ≤ ‖((θr : ℝ) : UnitAddCircle)‖ at far
    linarith
  have lift : ∀ a, A a → ∃ j : ℤ, liftOf θr a₀ a = a * θr + j := fun a _ ↦ liftOf_eq θr a₀ a
  have bounds : ∀ a, A a → a₀ * θr - ε ≤ liftOf θr a₀ a ∧ liftOf θr a₀ a ≤ a₀ * θr + ε :=
    fun a ha ↦ liftOf_mem hmin near ha
  obtain ⟨u₀, v₀, hu₀, hv₀, lt⟩ := exists_lt_of_coversExactly covers lift notInt
  obtain ⟨γ, w, u, v, hu, hv, wpos, wLe, arc, uv, gap⟩ :=
    exists_near_extremal bounds hu₀ hv₀ lt hη hη1
  exact ⟨θr, liftOf θr a₀, γ, w, u, v, rfl, lift, arc, wpos, by linarith, hu, hv, uv, gap⟩

/-- The arc composes with `RegionBasis`: the lifts give `3 / w ≤ (r + 2)²`, so a
limiting character cannot be thinner than `3 / (2 (r + 2)²)`. -/
theorem OrderAtMost.three_div_le_of_thin_character {A : BasisSet} {r k : ℕ}
    (order : OrderAtMost A r) (covers : CoversExactly A k) {a₀ : ℕ}
    (hmin : ∀ a, A a → a₀ ≤ a) {θ : UnitAddCircle} {δ ε : ℝ} (hδ : 0 < δ)
    (far : δ ≤ ‖θ‖) (near : ∀ b, A (a₀ + b) → ‖b • θ‖ ≤ ε) :
    3 / (2 * ε) ≤ ((r : ℝ) + 2) ^ 2 := by
  obtain ⟨θr, y, γ, w, u, v, -, lift, arc, wpos, wLe, hu, hv, uv, -⟩ :=
    exists_arc_of_thin_character covers hmin hδ far near one_pos le_rfl
  have bound := order.three_div_le_of_thinCharacter lift arc hu hv uv
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) wpos wLe) bound

end Erdos336Real
end

-- Erdos336Real.PrefixDefect
section

/-!
# The translation defect of a prefix indicator

Step 3 of §4 of `docs/upper-bound.md` compares `1_S` with its translate by `b ∈ B`.
`exists_thin_character` takes the `L¹` defect `∑ x |1_S(x − b) − 1_S(x)|` as its hypothesis.

* `sum_abs_ind_sub`: the defect is `2 |(S + b) \ S|`, because `1_S(x − b)` is the indicator of
  `S + b`, and `S + b` has as many elements outside `S` as `S` has outside `S + b`.
* `card_shift_sdiff_le`: for `S = S_t`, `|(S + b) \ S| ≤ |S_{t+1} \ S_t| + b`. A residue
  `s ∈ S` with `s.val + b < h` moves to `s.val + b ∈ tB + B = (t+1)B`; at most `b` residues
  have `s.val + b ≥ h`.
* `sum_abs_ind_sub_le`: with the prefix increment `|S_{t+1} \ S_t| ≤ h η`, the defect is at
  most `2 (h η + b)`.
-/

open Finset
open scoped Pointwise

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- The `L¹` translation defect of an indicator is twice the size of `(S + b) \ S`. -/
theorem sum_abs_ind_sub (S : Finset (ZMod h)) (b : ZMod h) :
    ∑ x, |ind S (x - b) - ind S x| = 2 * ((S.image (· + b)) \ S).card := by
  set S' := S.image (· + b)
  have shifted : ∀ x, ind S (x - b) = ind S' x := by
    intro x
    have : x - b ∈ S ↔ x ∈ S' := by simp [S', ← sub_eq_add_neg]
    simp only [ind, this]
  have term : ∀ x, |ind S' x - ind S x| = ind (S' \ S) x + ind (S \ S') x := by
    intro x
    by_cases h₁ : x ∈ S' <;> by_cases h₂ : x ∈ S <;> simp [ind, h₁, h₂]
  have count : ∀ A : Finset (ZMod h), ∑ x, ind A x = A.card := by
    intro A
    simp [ind]
  -- `S'` and `S` have the same size, so the two differences do too.
  have same : (S \ S').card = (S' \ S).card := by
    have e₁ := card_sdiff_add_card_inter S S'
    have e₂ := card_sdiff_add_card_inter S' S
    rw [card_image_of_injective _ (add_left_injective b), inter_comm] at e₂
    omega
  simp only [shifted, term, sum_add_distrib, count, same]
  ring

/-- **Translating a prefix set by `b ∈ B`** leaves at most `|S_{t+1} \ S_t| + b` residues
outside `S_t`. -/
theorem card_shift_sdiff_le {B : Set ℕ} {t b : ℕ} (hb : b ∈ B) :
    (((prefixSet (t • B) h).image (· + (b : ZMod h))) \ prefixSet (t • B) h).card ≤
      (prefixSet ((t + 1) • B) h \ prefixSet (t • B) h).card + b := by
  set S := prefixSet (t • B) h
  -- The residues that wrap around when `b` is added.
  set wrap := (univ : Finset (ZMod h)).filter fun x ↦ h ≤ x.val + b
  have hwrap : wrap.card ≤ b := by
    have := card_le_card_of_injOn (s := wrap) (t := Ico (h - b) h) ZMod.val
      (fun x hx ↦ by
        have := x.val_lt
        have hx' : h ≤ x.val + b := (mem_filter.1 (mem_coe.1 hx)).2
        rw [mem_coe, mem_Ico]
        omega)
      (ZMod.val_injective h).injOn
    rw [Nat.card_Ico] at this
    omega
  have cover : S.image (· + (b : ZMod h)) \ S ⊆
      (prefixSet ((t + 1) • B) h \ S) ∪ wrap.image (· + (b : ZMod h)) := by
    intro y hy
    obtain ⟨hyS', hyS⟩ := mem_sdiff.1 hy
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hyS'
    by_cases hw : h ≤ s.val + b
    · exact mem_union_right _ (mem_image_of_mem _ (by simp [wrap, hw]))
    · refine mem_union_left _ (mem_sdiff.2 ⟨mem_prefixSet.2 ?_, hyS⟩)
      have hbh : b < h := by omega
      rw [ZMod.val_add_of_lt (by rw [ZMod.val_cast_of_lt hbh]; omega),
        ZMod.val_cast_of_lt hbh, succ_nsmul]
      exact Set.add_mem_add (mem_prefixSet.1 hs) hb
  calc _ ≤ ((prefixSet ((t + 1) • B) h \ S) ∪ wrap.image (· + (b : ZMod h))).card :=
        card_le_card cover
    _ ≤ (prefixSet ((t + 1) • B) h \ S).card + wrap.card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    _ ≤ _ := Nat.add_le_add_left hwrap _

/-- **The defect bridge.** If the prefix increment is at most `h η`, then translating `1_{S_t}`
by `b ∈ B` changes it by at most `2 (h η + b)` in `L¹`. -/
theorem sum_abs_ind_sub_le {B : Set ℕ} {t b : ℕ} (hb : b ∈ B) {η : ℝ}
    (hη : ((prefixSet ((t + 1) • B) h \ prefixSet (t • B) h).card : ℝ) ≤ h * η) :
    ∑ x, |ind (prefixSet (t • B) h) (x - b) - ind (prefixSet (t • B) h) x| ≤
      2 * ((h : ℝ) * η + b) := by
  rw [sum_abs_ind_sub]
  have := card_shift_sdiff_le (h := h) hb (t := t)
  have : ((((prefixSet (t • B) h).image (· + (b : ZMod h))) \ prefixSet (t • B) h).card : ℝ) ≤
      (prefixSet ((t + 1) • B) h \ prefixSet (t • B) h).card + b := by exact_mod_cast this
  linarith

end Erdos336Real
end

-- Erdos336Real.PrefixPigeonhole
section

/-!
# A prefix set with a small increment

§4 of `docs/upper-bound.md` chooses `t` with a small increment `|S_{t+1} \ S_t|`. With
`0 ∈ B` the prefix sets `S_t` grow with `t`, so over `m` consecutive values of `t` their
increments telescope to at most `|S_{t₀ + m}| ≤ h`. One of them is therefore at most `h / m`
(`exists_small_increment`). The note takes `m ≥ r²/100 − 2`, giving `η ≤ 200 / r²`.
-/

open Finset
open scoped Pointwise

namespace Erdos336Real

/-- **Pigeonhole over increments.** Among `m ≥ 1` consecutive steps of an increasing sequence
of subsets of a finite type `α`, some step adds at most `|α| / m` elements. -/
theorem exists_small_increment {α : Type*} [Fintype α] [DecidableEq α] (S : ℕ → Finset α)
    (mono : ∀ t, S t ⊆ S (t + 1)) (t₀ : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ t, t₀ ≤ t ∧ t < t₀ + m ∧ m * (S (t + 1) \ S t).card ≤ Fintype.card α := by
  have telescope : ∀ k, ∑ i ∈ range k, (S (t₀ + i + 1) \ S (t₀ + i)).card + (S t₀).card =
      (S (t₀ + k)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_right_comm, ih, add_comm,
        card_sdiff_add_card_eq_card (mono _), add_assoc]
  by_contra! big
  have lower : ∑ i ∈ range m, Fintype.card α <
      ∑ i ∈ range m, m * (S (t₀ + i + 1) \ S (t₀ + i)).card :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hm.ne') fun i hi ↦
      big (t₀ + i) (by omega) (by simp at hi; omega)
  rw [← mul_sum, sum_const, card_range, smul_eq_mul] at lower
  have upper := (telescope m).trans_le (card_le_univ _)
  have := Nat.mul_le_mul_left m (show ∑ i ∈ range m, (S (t₀ + i + 1) \ S (t₀ + i)).card ≤
    Fintype.card α by omega)
  omega

/-- The prefix sets of the sumsets `t • B` grow with `t` when `0 ∈ B`. -/
theorem prefixSet_nsmul_mono {B : Set ℕ} (h0 : 0 ∈ B) {h : ℕ} [NeZero h] (t : ℕ) :
    prefixSet (t • B) h ⊆ prefixSet ((t + 1) • B) h :=
  prefixSet_mono (nsmul_subset_nsmul h0 t.le_succ)

end Erdos336Real
end

-- Erdos336Real.PrefixZero
section

/-!
# The zero set of `1_S ∗ 1_S`

In §4 of `docs/upper-bound.md`, `F = 1_S ∗ 1_S` vanishes off `2S = S + S`
(`conv_ind_eq_zero`). When `4S` misses a residue `n`, the sets `2S` and `n − 2S` are disjoint,
so `|2S| ≤ h/2` and the zero set `Z = (2S)ᶜ` has `h ≤ 2|Z|` (`le_two_mul_card_compl`). These
are the hypotheses `hZ` and `hZcard` of `exists_large_coeff_far_of_uniform`.
-/

open Finset
open scoped Pointwise

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- `1_S ∗ 1_S` vanishes outside `S + S`. -/
theorem conv_ind_eq_zero (S : Finset (ZMod h)) {x : ZMod h} (hx : x ∉ S + S) :
    conv (ind S) (ind S) x = 0 := by
  refine sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y ∈ S
  · have hxy : x - y ∉ S := fun hxy ↦ hx (by simpa using add_mem_add hy hxy)
    simp [ind, hxy]
  · simp [ind, hy]

/-- If `4S` misses some residue, then `S + S` covers at most half of `ZMod h`. -/
theorem le_two_mul_card_compl {S : Finset (ZMod h)} {n : ZMod h} (hn : n ∉ S + S + (S + S)) :
    h ≤ 2 * (S + S)ᶜ.card := by
  set D := S + S
  have disj : Disjoint D (D.image (n - ·)) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha'
    exact hn (by simpa using add_mem_add ha hb)
  have total : D.card + D.card ≤ h := by
    have := card_le_univ (D ∪ D.image (n - ·))
    rwa [card_union_of_disjoint disj, card_image_of_injective _ sub_right_injective,
      ZMod.card] at this
  have := card_compl D
  rw [ZMod.card] at this
  omega

end Erdos336Real
end

-- Erdos336Real.PrefixBad
section

/-!
# Bad residues miss `4 S_t`

§4 of `docs/upper-bound.md` picks a large `n ∉ KB` and a modulus `h ∈ rB` with
`4h ≤ n ≤ 5h`. If `n ≡ s₁ + s₂ + s₃ + s₄ (mod h)` with `sᵢ ∈ S_t`, then the representatives
`pᵢ = sᵢ.val ∈ tB` satisfy `n = p₁ + p₂ + p₃ + p₄ + j h` with `1 ≤ j ≤ 5`, because
`0 ≤ ∑ pᵢ < 4h ≤ n ≤ 5h`. That puts `n` in `4tB + 5rB ⊆ KB`, a contradiction.

* `natCast_not_mem_four_prefixSet`: the residue argument, for any sets `T` and `W` such that
  every such sum lies in `W`.
* `four_add_mul_mem_nsmul`: the sumset arithmetic, `4 tB + j rB ⊆ KB` when `0 ∈ B`, `j ≤ 5`
  and `4t + 5r ≤ K`.
* `exists_mem_between`: a set meeting every window `[m, m + L)` with `m ≥ L` has an element
  `h` with `4h ≤ n ≤ 5h` once `n ≥ 20 L`. The note applies it to `rB`, whose gaps are bounded.
-/

open Finset
open scoped Pointwise

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- **A bad residue misses `4S`.** -/
theorem natCast_not_mem_four_prefixSet {T W : Set ℕ} {n : ℕ} (hn4 : 4 * h ≤ n)
    (hn5 : n ≤ 5 * h)
    (hW : ∀ p₁ ∈ T, ∀ p₂ ∈ T, ∀ p₃ ∈ T, ∀ p₄ ∈ T, ∀ j, 1 ≤ j → j ≤ 5 →
      p₁ + p₂ + p₃ + p₄ + j * h ∈ W)
    (hnW : n ∉ W) :
    (n : ZMod h) ∉ prefixSet T h + prefixSet T h + (prefixSet T h + prefixSet T h) := by
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hmem
  obtain ⟨s₁, h₁, s₂, h₂, rfl⟩ := mem_add.1 ha
  obtain ⟨s₃, h₃, s₄, h₄, rfl⟩ := mem_add.1 hb
  rw [mem_prefixSet] at h₁ h₂ h₃ h₄
  set p := s₁.val + s₂.val + s₃.val + s₄.val
  have hp : p < 4 * h := by
    have := s₁.val_lt; have := s₂.val_lt; have := s₃.val_lt; have := s₄.val_lt
    omega
  -- `n ≡ p (mod h)`, so `n = p + j h` with `1 ≤ j ≤ 5`.
  have hmod : p % h = n % h := by
    rw [← ZMod.natCast_eq_natCast_iff', ← hab]
    simp [p, add_assoc]
  obtain ⟨j, hj⟩ : h ∣ n - p := (Nat.modEq_iff_dvd' (by omega)).1 hmod
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    · exact hj0
  have hj5 : j ≤ 5 := by
    by_contra! big
    have : h * 6 ≤ h * j := Nat.mul_le_mul_left h big
    omega
  have hn : n = p + j * h := by rw [mul_comm]; omega
  exact hnW (hn ▸ hW _ h₁ _ h₂ _ h₃ _ h₄ j hj1 hj5)

omit [NeZero h] in
/-- **The sumset arithmetic.** With `0 ∈ B` and `4t + 5r ≤ K`, four elements of `tB` and
`j ≤ 5` copies of `h ∈ rB` sum into `KB`. -/
theorem four_add_mul_mem_nsmul {B : Set ℕ} (h0 : 0 ∈ B) {t r K : ℕ} (hK : 4 * t + 5 * r ≤ K)
    (hh : h ∈ r • B) :
    ∀ p₁ ∈ t • B, ∀ p₂ ∈ t • B, ∀ p₃ ∈ t • B, ∀ p₄ ∈ t • B, ∀ j, 1 ≤ j → j ≤ 5 →
      p₁ + p₂ + p₃ + p₄ + j * h ∈ K • B := by
  intro p₁ h₁ p₂ h₂ p₃ h₃ p₄ h₄ j _ hj
  have four : p₁ + p₂ + p₃ + p₄ ∈ (t + t + t + t) • B := by
    simp only [add_nsmul]
    exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add h₁ h₂) h₃) h₄
  have copies : j * h ∈ (j * r) • B := by
    rw [mul_nsmul', ← smul_eq_mul]
    exact Set.nsmul_mem_nsmul hh
  have total := Set.add_mem_add four copies
  rw [← add_nsmul] at total
  have : j * r ≤ 5 * r := Nat.mul_le_mul_right r hj
  exact nsmul_subset_nsmul h0 (by omega) total

/-- **Choosing the modulus.** A set meeting every window `[m, m + L)` with `m ≥ L` contains
some `h` with `4h ≤ n ≤ 5h`, once `n ≥ 20 L`. -/
theorem exists_mem_between {Q : Set ℕ} {L n : ℕ}
    (hQ : ∀ m, L ≤ m → ∃ q ∈ Q, m ≤ q ∧ q < m + L) (hn : 20 * L ≤ n) :
    ∃ q ∈ Q, 4 * q ≤ n ∧ n ≤ 5 * q := by
  obtain ⟨q, hq, lo, hi⟩ := hQ ((n + 4) / 5) (by omega)
  exact ⟨q, hq, by omega, by omega⟩

end Erdos336Real
end

-- Erdos336Real.PrefixSmoothing
section

/-!
# The exceptional interval for the smoothed prefix

In Step 1 of §4 of `docs/upper-bound.md`, `f_L(x) = (1/L) ∑_{j<L} f(x − j)` is the average of
`f = 1_S` over the window `[x − L + 1, x]`. For a residue `x` with `x.val ≥ 2L`, that window
lies in `[L, h)`, so it does not wrap around and its average is the window count of `T`
divided by `L`. Uniform density (U) then gives `f_L x ≥ c` (`le_conv_prefix_boxKernel`).
The residues below `2L` form the exceptional interval `exceptional L`, of size at most `2L`,
so `7 |E| ≤ h` once `14 L ≤ h` (`seven_mul_card_exceptional_le`). These are the hypotheses
`hfL` and `hE` of `exists_large_coeff_far_of_uniform`.
-/

open Finset
open scoped Classical

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- The exceptional interval: the residues of `0, 1, …, 2L − 1`. -/
def exceptional (L : ℕ) : Finset (ZMod h) := (range (2 * L)).image Nat.cast

omit [NeZero h] in
theorem seven_mul_card_exceptional_le {L : ℕ} (hLh : 14 * L ≤ h) :
    7 * (exceptional L : Finset (ZMod h)).card ≤ h := by
  have : (exceptional L : Finset (ZMod h)).card ≤ 2 * L := card_image_le.trans (by simp)
  omega

/-- **Uniform density smooths the prefix.** If every window `[m, m + L)` with `m ≥ L` holds at
least `c L` elements of `T`, then `f_L x ≥ c` for `f = 1_S` and `x` outside `[0, 2L)`. -/
theorem le_conv_prefix_boxKernel {T : Set ℕ} {L : ℕ} (hL : 0 < L) {c : ℝ}
    (hU : ∀ m, L ≤ m → c * L ≤ windowCount T m L) {x : ZMod h} (hx : x ∉ exceptional L) :
    c ≤ conv (ind (prefixSet T h)) (boxKernel L) x := by
  have hx2 : 2 * L ≤ x.val := by
    by_contra! small
    exact hx (mem_image.2 ⟨x.val, mem_range.2 small, ZMod.natCast_zmod_val x⟩)
  have hxh := x.val_lt
  -- The window `[x − L + 1, x]` starts at `m ≥ L` and does not wrap around.
  set m := x.val + 1 - L
  have term : ∀ j ∈ range L, ind (prefixSet T h) (x - j) =
      if m + (L - 1 - j) ∈ T then 1 else 0 := by
    intro j hj
    have hjL := mem_range.1 hj
    have hval : (x - (j : ZMod h)).val = m + (L - 1 - j) := by
      rw [ZMod.val_sub] <;> rw [ZMod.val_cast_of_lt (by omega)] <;> omega
    simp only [ind, mem_prefixSet, hval]
  have window : ∑ j ∈ range L, ind (prefixSet T h) (x - j) = windowCount T m L := by
    rw [sum_congr rfl term, sum_range_reflect (fun i ↦ if m + i ∈ T then (1 : ℝ) else 0),
      windowCount_eq_sum]
    push_cast
    rfl
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [conv_boxKernel, window, inv_mul_eq_div, le_div_iff₀ hL']
  exact hU m (by omega)

end Erdos336Real
end

-- Erdos336Real.PrefixUniform
section

/-!
# Uniform density and a bad residue give a large far coefficient

This file assembles Steps 1–2 of §4 of `docs/upper-bound.md` for the prefix set
`S = S_t = (tB ∩ [0, h)) mod h`. The hypotheses are the note's:

* `0 ∈ B`, and (U) for `t₀B`: every window `[m, m + L)` with `m ≥ L` holds at least `c L`
  elements of `t₀B`; it passes to `tB` for `t ≥ t₀`;
* a bad residue: `n ∉ KB` with `4h ≤ n ≤ 5h`, a modulus `h ∈ rB`, and `4t + 5r ≤ K`;
* `14 L ≤ h`.

`exists_large_coeff_far_of_prefix` discharges every hypothesis of
`exists_large_coeff_far_of_uniform` with `f = 1_S`, the zero set `Z = (S + S)ᶜ` and the
exceptional interval `E = [0, 2L)`. It concludes in the form `exists_thin_character` uses:
a frequency `k` with `‖k/h‖ ≥ c²/(6πL)` and `‖1̂_S(k)‖ ≥ h c²/6`.
-/

open Finset Real
open scoped Pointwise ZMod

namespace Erdos336Real

/-- **Steps 1–2 for prefix sets.** -/
theorem exists_large_coeff_far_of_prefix {B : Set ℕ} (h0 : 0 ∈ B) {t₀ t r K L n h : ℕ}
    [NeZero h] {c : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hU : ∀ m, L ≤ m → c * L ≤ windowCount (t₀ • B) m L) (ht : t₀ ≤ t)
    (hK : 4 * t + 5 * r ≤ K) (hh : h ∈ r • B) (hn4 : 4 * h ≤ n) (hn5 : n ≤ 5 * h)
    (hnK : n ∉ K • B) (hLh : 14 * L ≤ h) :
    ∃ k : ZMod h, c ^ 2 / (6 * π * L) ≤ circDist k ∧
      (h : ℝ) * (c ^ 2 / 6) ≤ ‖𝓕 (fun x ↦ (ind (prefixSet (t • B) h) x : ℂ)) k‖ := by
  set S := prefixSet (t • B) h
  have hZ : ∀ x ∈ (S + S)ᶜ, conv (ind S) (ind S) x = 0 :=
    fun x hx ↦ conv_ind_eq_zero S (mem_compl.1 hx)
  have hZcard : h ≤ 2 * (S + S)ᶜ.card := le_two_mul_card_compl
    (natCast_not_mem_four_prefixSet hn4 hn5 (four_add_mul_mem_nsmul h0 hK hh) hnK)
  have hUt : ∀ m, L ≤ m → c * L ≤ windowCount (t • B) m L := fun m hm ↦
    (hU m hm).trans (by exact_mod_cast windowCount_mono (nsmul_subset_nsmul h0 ht) m L)
  obtain ⟨k, far, big⟩ := exists_large_coeff_far_of_uniform (ind S) (ind_nonneg S)
    (ind_le_one S) hL _ hZ hZcard hc (exceptional L) (seven_mul_card_exceptional_le hLh)
    fun x hx ↦ le_conv_prefix_boxKernel hL hUt hx
  refine ⟨k, ?_, ?_⟩
  · have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have : 0 ≤ (h : ℝ) * (c ^ 2 / 6) := by positivity
    nlinarith [norm_nonneg (𝓕 (fun x ↦ (ind S x : ℂ)) k)]

end Erdos336Real
end

-- Erdos336Real.PrefixLimit
section

/-!
# Diverging moduli and the limiting character

Step 4 of §4 of `docs/upper-bound.md` runs Steps 1–3 for infinitely many bad integers and
passes to a limit. `exists_thin_character_of_prefix` does this for any `B ∋ 0`:

* for each `i`, a bad integer `n ≥ i` outside `K • B` gives a modulus `h ∈ r • B` with
  `4h ≤ n ≤ 5h`, so the moduli diverge;
* the pigeonhole over `t ∈ [t₀, t₀ + m)` gives an increment of at most `h / m`;
* `exists_large_coeff_far_of_prefix` gives a large coefficient at a far frequency;
* `sum_abs_ind_sub_le` bounds the translation defect by `2 (h / m + b)`;
* `exists_thin_character` takes the limit, with `M = c² / 6` and `η = 1 / m`.

The result is `θ` with `‖θ‖ ≥ c² / (6 π L)` and `‖b θ‖ ≤ 3 / (m c²)` for every `b ∈ B`.
-/

open Finset Filter Real
open scoped Pointwise ZMod

namespace Erdos336Real

/-- **Steps 1–4 of §4 for a set `B ∋ 0`.** Uniform density (U) for `t₀ • B`, bounded gaps of
`r • B`, arbitrarily large integers outside `K • B`, and `4 (t₀ + m − 1) + 5 r ≤ K` give a
character that is far from zero and nearly trivial on `B`. -/
theorem exists_thin_character_of_prefix {B : Set ℕ} (h0 : 0 ∈ B) {t₀ m r K L G : ℕ} {c : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hm : 0 < m)
    (hU : ∀ x, L ≤ x → c * L ≤ windowCount (t₀ • B) x L)
    (gaps : ∀ x, G ≤ x → ∃ q ∈ r • B, x ≤ q ∧ q < x + G)
    (bad : ∀ N, ∃ n, N ≤ n ∧ n ∉ K • B) (hK : 4 * (t₀ + m - 1) + 5 * r ≤ K) :
    ∃ θ : UnitAddCircle, c ^ 2 / (6 * π * L) ≤ ‖θ‖ ∧
      ∀ b ∈ B, ‖b • θ‖ ≤ 3 / (m * c ^ 2) := by
  -- A bad integer `n ≥ i` and a modulus `h ∈ r • B` with `4h ≤ n ≤ 5h` and `14 L ≤ h`.
  have modulus : ∀ i, ∃ h n, i ≤ n ∧ n ∉ K • B ∧ h ∈ r • B ∧ 4 * h ≤ n ∧ n ≤ 5 * h ∧
      14 * L ≤ h := by
    intro i
    obtain ⟨n, hn, hnK⟩ := bad (i + 20 * G + 70 * L)
    obtain ⟨h, hh, h4, h5⟩ := exists_mem_between gaps (n := n) (by omega)
    exact ⟨h, n, by omega, hnK, hh, h4, h5, by omega⟩
  choose h n hin hnK hh h4 h5 hLh using modulus
  haveI : ∀ i, NeZero (h i) := fun i ↦ ⟨by have := hLh i; omega⟩
  -- A step `t` with a small increment, then a large coefficient at a far frequency.
  have step : ∀ i, ∃ t, t₀ ≤ t ∧ t < t₀ + m ∧
      m * (prefixSet ((t + 1) • B) (h i) \ prefixSet (t • B) (h i)).card ≤ h i := by
    intro i
    simpa [ZMod.card] using exists_small_increment (fun t ↦ prefixSet (t • B) (h i))
      (prefixSet_nsmul_mono h0) t₀ hm
  choose t ht₀ htm hinc using step
  have coeff : ∀ i, ∃ k : ZMod (h i), c ^ 2 / (6 * π * L) ≤ circDist k ∧
      (h i : ℝ) * (c ^ 2 / 6) ≤ ‖𝓕 (fun x ↦ (ind (prefixSet (t i • B) (h i)) x : ℂ)) k‖ :=
    fun i ↦ exists_large_coeff_far_of_prefix h0 hc hL hU (ht₀ i) (by have := htm i; omega) (hh i) (h4 i)
      (h5 i) (hnK i) (hLh i)
  choose k far large using coeff
  -- The moduli diverge, since `i ≤ 5 h i`.
  have hN : Tendsto (fun i ↦ (h i : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 5))
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (hin i).trans (h5 i) |>.trans_eq (mul_comm _ _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have increment : ∀ i, ((prefixSet ((t i + 1) • B) (h i) \ prefixSet (t i • B) (h i)).card : ℝ)
      ≤ h i * (1 / m) := by
    intro i
    rw [mul_one_div, le_div_iff₀ hm', mul_comm]
    exact_mod_cast hinc i
  obtain ⟨θ, hθ, near⟩ := exists_thin_character hN (fun i ↦ ind (prefixSet (t i • B) (h i))) k
    (by positivity : (0 : ℝ) < c ^ 2 / 6) (Eventually.of_forall large)
    (Eventually.of_forall far) B
    fun _ hb ↦ Eventually.of_forall fun i ↦ sum_abs_ind_sub_le hb (increment i)
  refine ⟨θ, hθ, fun b hb ↦ (near b hb).trans_eq ?_⟩
  field_simp
  ring

end Erdos336Real
end

-- Erdos336Real.PrefixCharacter
section

/-!
# A large exact order forces a thin character

This file states §4 of `docs/upper-bound.md` for a basis, with uniform density (U) as an
explicit hypothesis. Let `a₀ = min A`, `B = A − a₀`, `r ≥ 100`, and let `A` have order at most
`r` and exact order `D > r² / 3`. The note's constants are

* `t₀ = ⌈r² / 100⌉`, the level where (U) holds;
* `K = 10 ⌊r² / 50⌋ < D`, so `K • B` misses arbitrarily large integers;
* the steps `t ∈ [t₀, ⌊r² / 50⌋)`, of which there are `m ≥ r² / 200`.

`prefix_constants` checks the arithmetic: `m > 0`, `4 t + 5 r ≤ K` for every such `t`,
`r² ≤ 200 m`, and `K < D`. `OrderAtMost.exists_thin_character` then gives `θ` with
`‖θ‖ ≥ c² / (6 π L)` and `‖b θ‖ ≤ 600 / (c² r²)` for every `b ∈ B`, the note's bound.
Its last hypothesis is in the form `exists_arc_of_thin_character` takes.
-/

open Erdos336 Real
open scoped Pointwise

namespace Erdos336Real

/-- The arithmetic of the note's constants, with `s = r²`. -/
theorem prefix_constants {r s D : ℕ} (hr : 100 ≤ r) (hs : 100 * r ≤ s) (hD : s < 3 * D) :
    0 < s / 50 - (s + 99) / 100 ∧
      4 * ((s + 99) / 100 + (s / 50 - (s + 99) / 100) - 1) + 5 * r ≤ 10 * (s / 50) ∧
      s ≤ 200 * (s / 50 - (s + 99) / 100) ∧ 10 * (s / 50) < D := by
  omega

/-- **§4 for a basis.** A basis of order at most `r ≥ 100` with exact order `D > r² / 3`,
whose shift `B` satisfies (U) at level `⌈r² / 100⌉` with constant `c` and length `L`, has a
character `θ` far from zero with `‖b θ‖ ≤ 600 / (c² r²)` on `B`. -/
theorem OrderAtMost.exists_thin_character {A : BasisSet} {r D : ℕ} (order : OrderAtMost A r)
    (exact : ExactOrder A D) (hr : 100 ≤ r) (big : r ^ 2 < 3 * D) {a₀ : ℕ} (ha₀ : A a₀)
    (hmin : ∀ a, A a → a₀ ≤ a) {c : ℝ} {L : ℕ} (hc : 0 < c) (hL : 0 < L)
    (hU : ∀ x, L ≤ x → c * L ≤ windowCount (((r ^ 2 + 99) / 100) • shiftSet A a₀) x L) :
    ∃ θ : UnitAddCircle, c ^ 2 / (6 * π * L) ≤ ‖θ‖ ∧
      ∀ b, A (a₀ + b) → ‖b • θ‖ ≤ 600 / (c ^ 2 * r ^ 2) := by
  have hs : 100 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr
  obtain ⟨hm, hK, hηm, hKD⟩ := prefix_constants hr hs big
  set m := r ^ 2 / 50 - (r ^ 2 + 99) / 100
  obtain ⟨G, gaps⟩ := exists_gap_bound order ha₀ hmin
  obtain ⟨θ, far, near⟩ := exists_thin_character_of_prefix (zero_mem_shiftSet ha₀) hc hL hm hU
    gaps (exists_not_mem_nsmul (exact.2 _ hKD)) hK
  refine ⟨θ, far, fun b hb ↦ (near b hb).trans ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hηm' : ((r : ℝ)) ^ 2 ≤ 200 * m := by exact_mod_cast hηm
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg c, mul_pos hc hc]

end Erdos336Real
end

-- Erdos336.Attainment
section

/-!
# The at-most-order maximum is attained

For every positive `r`, some exact order is attainable with order at most `r`:
the set of all naturals has order at most `r` and exact order `1`. Every
attainable exact order is bounded by `ExactOrder.uniformBound`, so a largest
one exists. Choosing it for each `r` gives an `h` with `Extremal h`, the first
half of `Problem336`.
-/

namespace Erdos336

/-- A predicate on naturals with a witness and an upper bound has a largest
element. Testing `bound` itself is a case split on an undecidable predicate. -/
theorem exists_greatest (P : Nat → Prop) {witness : Nat} (holds : P witness) :
    ∀ bound, (∀ k, P k → k ≤ bound) → ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  intro bound
  induction bound with
  | zero =>
    intro bounded
    have zero : witness = 0 := Nat.le_zero.mp (bounded witness holds)
    exact ⟨witness, holds, fun k hk => zero ▸ bounded k hk⟩
  | succ bound ih =>
    intro bounded
    by_cases top : P (bound + 1)
    · exact ⟨bound + 1, top, bounded⟩
    · refine ih fun k hk => ?_
      have atMost := bounded k hk
      have differs : k ≠ bound + 1 := fun same => top (same ▸ hk)
      omega

/-- Every natural number. -/
def everything : BasisSet := fun _ => True

theorem everything_orderAtMost {r : Nat} (positive : 1 ≤ r) : OrderAtMost everything r :=
  ⟨0, fun _ _ => ⟨1, positive, Represents.single trivial⟩⟩

theorem everything_exactOrder : ExactOrder everything 1 := by
  refine ⟨⟨0, fun n _ => Represents.single trivial⟩, fun j below => ?_⟩
  have zero : j = 0 := by omega
  subst zero
  -- No empty sum reaches `N + 1`.
  intro ⟨N, cover⟩
  obtain ⟨xs, length, sum, _⟩ := cover (N + 1) (Nat.le_succ N)
  rw [List.length_eq_zero_iff.mp length] at sum
  simp at sum

theorem attainable_one {r : Nat} (positive : 1 ≤ r) : Attainable r 1 :=
  ⟨everything, everything_orderAtMost positive, everything_exactOrder⟩

/-- Attainable exact orders obey the uniform bound. -/
theorem Attainable.le {r k : Nat} (attainable : Attainable r k) :
    k ≤ (9 * r ^ 2 + 6 * r) / 4 := by
  obtain ⟨A, order, exactOrder⟩ := attainable
  have bound := exactOrder.uniformBound order
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)

/-- **Attainment.** For each positive `r`, a largest attainable exact order exists. -/
theorem attainable_greatest {r : Nat} (positive : 1 ≤ r) :
    ∃ m, Attainable r m ∧ ∀ k, Attainable r k → k ≤ m :=
  exists_greatest (Attainable r) (attainable_one positive) _ fun _ => Attainable.le

/-- The first conjunct of `Problem336`: an attained maximum function exists. -/
theorem extremal_exists : ∃ h, Extremal h := by
  have choice : ∀ r, ∃ m, 2 ≤ r → Attainable r m ∧ ∀ k, Attainable r k → k ≤ m := by
    intro r
    by_cases large : 2 ≤ r
    · obtain ⟨m, greatest⟩ := attainable_greatest (r := r) (by omega)
      exact ⟨m, fun _ => greatest⟩
    · exact ⟨0, fun small => absurd small large⟩
  exact ⟨fun r => Classical.choose (choice r),
    fun r large => Classical.choose_spec (choice r) large⟩

end Erdos336
end

-- Erdos336.Limit
section

/-!
# The final asymptotic reduction

`Problem336` follows from one missing upper bound, kept here as an explicit
hypothesis: every attainable exact order eventually satisfies
`3 k ≤ r² + C r` for one absolute constant `C`.

The existence clause is `extremal_exists`, and the lower half of the limit is
`Extremal.eventually_above` from the one-third witnesses. The upper half needs
`d C r < 3 r²` for tolerance `1/d`, which holds once `r > d C`.
-/

namespace Erdos336

/-- The missing upper bound: `h(r) ≤ r²/3 + O(r)` with one absolute constant.
This module does not prove it. -/
def UpperOneThird : Prop :=
  ∃ C R : Nat, ∀ r ≥ R, ∀ k, Attainable r k → 3 * k ≤ r ^ 2 + C * r

/-- The upper half of `TendsToOneThird`: eventually `h(r)/r² < 1/3 + 1/d`. -/
theorem Extremal.eventually_below {h : Nat → Nat} (extremal : Extremal h)
    (upper : UpperOneThird) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
      d * (3 * h r) < d * r ^ 2 + 3 * r ^ 2 := by
  obtain ⟨C, R, bound⟩ := upper
  intro d _
  refine ⟨d * C + R + 1, fun r large two => ?_⟩
  have atMost := bound r (by omega) (h r) (extremal r two).1
  have scaled : d * (3 * h r) ≤ d * (r ^ 2 + C * r) := Nat.mul_le_mul_left d atMost
  -- `d C < 3 r` because `r > d C`, so `d C r < 3 r · r`.
  have linear : (d * C) * r < (3 * r) * r :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have expand : d * (r ^ 2 + C * r) = d * r ^ 2 + (d * C) * r := by grind
  have square : (3 * r) * r = 3 * r ^ 2 := by grind
  omega

/-- **Reduction.** The missing upper bound settles `Problem336`. -/
theorem problem336_of_upper (upper : UpperOneThird) : Problem336 := by
  refine ⟨extremal_exists, fun h extremal d positive => ?_⟩
  obtain ⟨below, belowBound⟩ := extremal.eventually_below upper d positive
  obtain ⟨above, aboveBound⟩ := extremal.eventually_above d positive
  refine ⟨below + above, fun r large two => ⟨?_, ?_⟩⟩
  · exact belowBound r (by omega) two
  · exact aboveBound r (by omega) two

end Erdos336
end

-- Erdos336.SmallCases
section

/-! Two-residue witnesses for the known small values, checked by computation.

`h(2) = 4` is due to Erdős and Graham (1980) and `h(3) = 7` to Nash (1993).
We prove only the lower bounds: the residues `{1, 4}` mod `5` and `{1, 6}`
mod `8` attain them with least variable orders `2` and `3`. -/

namespace Erdos336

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

end Erdos336
end

-- Erdos336.EveryOrder
section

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

namespace Erdos336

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

end Erdos336
end

-- Erdos336.LeastAttainment
section

/-!
# Attainment for the least-order formulation

Erdős and Graham's `g(s)` maximizes the exact order over bases whose least
variable order is exactly `s`. Unlike the at-most version, that set can be
empty for some `s` without a construction, so attainment here needs one
witness basis. Each witness also bounds the at-most maximum `h` from below
at every `r ≥ s`, which is the form a lower-bound construction can use.
-/

namespace Erdos336

variable {s k : Nat}

/-- One witness with least order `s` gives a largest exact order for `s`. -/
theorem AttainableLeast.greatest (witness : AttainableLeast s k) :
    ∃ m, AttainableLeast s m ∧ ∀ j, AttainableLeast s j → j ≤ m :=
  exists_greatest (AttainableLeast s) witness _
    fun _ ⟨A, least, exactOrder⟩ => Attainable.le ⟨A, least.1, exactOrder⟩

/-- A least-order witness at `s` lower-bounds the at-most maximum at each `r ≥ s`. -/
theorem AttainableLeast.le_extremal {h : Nat → Nat} (extremal : Extremal h)
    (witness : AttainableLeast s k) {r : Nat} (bound : s ≤ r) (large : 2 ≤ r) :
    k ≤ h r :=
  (extremal r large).2 k (attainable_iff_least.mpr ⟨s, bound, witness⟩)

end Erdos336
end

-- Erdos336.LeastLimit
section

/-!
# The limit for Erdős and Graham's least-order `g`

The 1980 paper maximizes the exact order over bases whose least variable
order is exactly `r`. `ProblemLeast` is `Problem336` for that `g`, and it
follows from the same missing hypothesis `UpperOneThird`.

Every `r ≥ 2` has a witness (`attainableLeast_every`), so `g` is attained
(`AttainableLeast.greatest`) and satisfies `r² + 3r ≤ 3 g(r) + 4`. From above,
`g(r) ≤ h(r)` for any at-most maximum `h`, so the upper half reuses
`Extremal.eventually_below`.
-/

namespace Erdos336

/-- Attained maxima for least variable order exactly `r`. No value at 0 or 1. -/
def ExtremalLeast (g : Nat → Nat) : Prop :=
  ∀ r ≥ 2, AttainableLeast r (g r) ∧ ∀ k, AttainableLeast r k → k ≤ g r

/-- `Problem336` for the paper's least-order `g`. -/
def ProblemLeast : Prop :=
  (∃ g, ExtremalLeast g) ∧ ∀ g, ExtremalLeast g → TendsToOneThird g

theorem extremalLeast_exists : ∃ g, ExtremalLeast g := by
  have choice : ∀ r, ∃ m, 2 ≤ r →
      AttainableLeast r m ∧ ∀ k, AttainableLeast r k → k ≤ m := by
    intro r
    by_cases large : 2 ≤ r
    · obtain ⟨k, witness, _⟩ := attainableLeast_every large
      obtain ⟨m, greatest⟩ := witness.greatest
      exact ⟨m, fun _ => greatest⟩
    · exact ⟨0, fun small => absurd small large⟩
  exact ⟨fun r => Classical.choose (choice r),
    fun r large => Classical.choose_spec (choice r) large⟩

variable {g : Nat → Nat}

/-- The least-order maximum is at most the at-most-order maximum. -/
theorem ExtremalLeast.le_extremal (extremalLeast : ExtremalLeast g) {h : Nat → Nat}
    (extremal : Extremal h) {r : Nat} (large : 2 ≤ r) : g r ≤ h r :=
  (extremalLeast r large).1.le_extremal extremal (Nat.le_refl r) large

theorem ExtremalLeast.every_le (extremalLeast : ExtremalLeast g) {r : Nat} (large : 2 ≤ r) :
    r * r + 3 * r ≤ 3 * g r + 4 := by
  obtain ⟨k, witness, bound⟩ := attainableLeast_every large
  have := (extremalLeast r large).2 k witness
  omega

/-- The lower half of `TendsToOneThird`: eventually `g(r)/r² > 1/3 - 1/d`. -/
theorem ExtremalLeast.eventually_above (extremalLeast : ExtremalLeast g) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
      d * r ^ 2 < d * (3 * g r) + 3 * r ^ 2 := by
  intro d _
  refine ⟨2 * d, fun r large two => ?_⟩
  have lower := extremalLeast.every_le two
  have scaled : d * (r * r) ≤ d * (3 * g r + 4) := Nat.mul_le_mul_left d (by omega)
  -- `4 d < 3 r²` because `r ≥ 2 d` and `r ≥ 2`.
  have square : 2 * r ≤ r * r := Nat.mul_le_mul_right r two
  rw [Nat.pow_two, Nat.mul_add] at *
  omega

/-- The upper half of `TendsToOneThird`, through `g ≤ h`. -/
theorem ExtremalLeast.eventually_below (extremalLeast : ExtremalLeast g)
    (upper : UpperOneThird) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
      d * (3 * g r) < d * r ^ 2 + 3 * r ^ 2 := by
  obtain ⟨h, extremal⟩ := extremal_exists
  intro d positive
  obtain ⟨N, below⟩ := extremal.eventually_below upper d positive
  refine ⟨N, fun r large two => ?_⟩
  have smaller : d * (3 * g r) ≤ d * (3 * h r) :=
    Nat.mul_le_mul_left d (Nat.mul_le_mul_left 3 (extremalLeast.le_extremal extremal two))
  exact Nat.lt_of_le_of_lt smaller (below r large two)

/-- **Reduction.** The missing upper bound settles the least-order problem too. -/
theorem problemLeast_of_upper (upper : UpperOneThird) : ProblemLeast := by
  refine ⟨extremalLeast_exists, fun g extremalLeast d positive => ?_⟩
  obtain ⟨below, belowBound⟩ := extremalLeast.eventually_below upper d positive
  obtain ⟨above, aboveBound⟩ := extremalLeast.eventually_above d positive
  refine ⟨below + above, fun r large two => ⟨?_, ?_⟩⟩
  · exact belowBound r (by omega) two
  · exact aboveBound r (by omega) two

end Erdos336
end

-- Erdos336.LatticeConstants
section

/-!
# From the lattice bound to `UpperOneThird`

This module formalizes the last numerical step of `docs/upper-bound.md`
("Conclusion and constants"). The lattice bound of its §1, combined with
the triangle covering of §2, is a hypothesis here, stated with cleared
denominators: for `r ≥ 100` and an attainable exact order `D > r²/3`, some
`k ≤ 70 C₀ + 2` satisfies

  `3 D (r - 1) ≤ (r + 2)² r + 3 (5 k r + 1) (r - 1)`.

This is `D ≤ (r+2)² / (3 (1 - 1/r)) + 5 k r + 1` multiplied by `3 (r - 1)`.
The other case, `3 D ≤ r²`, is the small-order alternative and needs no
hypothesis.

From `r = 13` on the triangle step has slack
`r (r - 10) ≥ 3 (r - 1)`, which absorbs it. So the note's constant
`C = 15 (70 C₀ + 2) + 6` stands, with `R = 100`.
-/

namespace Erdos336

/-- `C₀ = 1200 · 1300²`, the thin-character width constant of §4. -/
def thinWidth : Nat := 1200 * 1300 ^ 2

/-- The repetition bound `70 C₀ + 2` from (G2) in §1. -/
def latticeRepeats : Nat := 70 * thinWidth + 2

/-- The constant this module derives for `UpperOneThird`. -/
def oneThirdConstant : Nat := 15 * latticeRepeats + 6

/-- **Prerequisite (§§1–2 and §4 of the note, unproved here).** Beyond `r = 100`,
every attainable exact order above `r²/3` obeys the lattice bound with some
`k ≤ 70 C₀ + 2`. -/
def LatticeBound : Prop :=
  ∀ r ≥ 100, ∀ D, Attainable r D → r ^ 2 < 3 * D →
    ∃ k ≤ latticeRepeats, 3 * D * (r - 1) ≤ (r + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1)

/-- `(r + 2)² r + 3 (r - 1) ≤ (r² + 6 r)(r - 1)` once `r ≥ 13`: the slack is
`r (r - 10) - 3 (r - 1) = r² - 13 r + 3`, which is `-9` at `r = 12`. -/
theorem triangle_le {r : Nat} (large : 13 ≤ r) :
    (r + 2) ^ 2 * r + 3 * (r - 1) ≤ (r ^ 2 + 6 * r) * (r - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le large
  rw [show 13 + t - 1 = 12 + t by omega]
  -- With `r = 13 + t` the slack is `t² + 13 t + 3`.
  have expand : ((13 + t) ^ 2 + 6 * (13 + t)) * (12 + t)
      = (13 + t + 2) ^ 2 * (13 + t) + 3 * (12 + t) + (t ^ 2 + 13 * t + 3) := by
    grind
  omega

/-- One case of the lattice bound, after dividing by `r - 1`:
`3 D ≤ r² + (15 k + 6) r`. -/
theorem lattice_step {r D k : Nat} (large : 13 ≤ r)
    (bound : 3 * D * (r - 1) ≤ (r + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1)) :
    3 * D ≤ r ^ 2 + (15 * k + 6) * r := by
  have triangle := triangle_le large
  -- Both sides now carry the factor `r - 1 > 0`; the `+ 3` sits in the triangle slack.
  have factored : 3 * D * (r - 1) ≤ (r ^ 2 + 6 * r + 15 * k * r) * (r - 1) := by
    have expand : (r ^ 2 + 6 * r + 15 * k * r) * (r - 1)
        = (r ^ 2 + 6 * r) * (r - 1) + 15 * k * r * (r - 1) := by grind
    have spread : 3 * (5 * k * r + 1) * (r - 1) = 15 * k * r * (r - 1) + 3 * (r - 1) := by grind
    omega
  have cancelled := Nat.le_of_mul_le_mul_right factored (show 0 < r - 1 by omega)
  have spread : (15 * k + 6) * r = 15 * k * r + 6 * r := by grind
  omega

/-- **Reduction.** The lattice bound gives `UpperOneThird` with `R = 100` and
`C = 15 (70 C₀ + 2) + 6`. -/
theorem upperOneThird_of_lattice (lattice : LatticeBound) : UpperOneThird := by
  refine ⟨oneThirdConstant, 100, fun r large D attainable => ?_⟩
  by_cases small : 3 * D ≤ r ^ 2
  · -- Small-order alternative: `D ≤ r²/3` already fits.
    omega
  · obtain ⟨k, kBound, bound⟩ := lattice r large D attainable (by omega)
    have step := lattice_step (by omega) bound
    have constant : (15 * k + 6) * r ≤ oneThirdConstant * r :=
      Nat.mul_le_mul_right r (by unfold oneThirdConstant; omega)
    omega

theorem problem336_of_lattice (lattice : LatticeBound) : Problem336 :=
  problem336_of_upper (upperOneThird_of_lattice lattice)

theorem problemLeast_of_lattice (lattice : LatticeBound) : ProblemLeast :=
  problemLeast_of_upper (upperOneThird_of_lattice lattice)

end Erdos336
end

-- Erdos336Real.RegionRepresentationBound
section

/-!
# From the representation step to `LatticeBound`

`LatticeBound` in `Erdos336.LatticeConstants` asks, with cleared denominators, for

  `3 D (r - 1) ≤ (r + 2)² r + 3 (5 k r + 1)(r - 1)`.

* `lattice_inequality` derives it from three real facts: `D ≤ d/s + 5 k r + 1` from the
  representation step, the triangle bound `3 d / w ≤ (r + 2)²`, and the near-extremal step
  `(r - 1) w ≤ r s`. The last two give `3 (d/s)(r - 1) ≤ 3 d r / w ≤ (r + 2)² r`.
* `OrderAtMost.lattice_inequality_of_cosetCovers` runs §1 for one basis.
  `OrderAtMost.three_mul_div_le_of_lifts` supplies the lattice `{(n, nβ + jd)}` and the
  triangle bound. Coset coverage for that lattice, with some `k ≤ latticeRepeats`, is the
  remaining hypothesis.
* `latticeBound_of_cosetCovers` states `LatticeBound` given, for every large attainable
  exact order, lifts, near-extremal members and coset coverage. Producing them is the
  job of §4 (lifts, through `exists_arc_of_thin_character`) and of the quotient density
  argument (coverage).
-/

namespace Erdos336

variable {A : BasisSet} {y : ℕ → ℝ} {u v : ℕ}

/-- **Numerics.** The representation bound, the triangle bound and the near-extremal step
give `LatticeBound`'s inequality. -/
theorem lattice_inequality {r D k : ℕ} (hr : 1 ≤ r) {d s w : ℝ} (dNonneg : 0 ≤ d)
    (spos : 0 < s) (wpos : 0 < w) (triangle : 3 * (d / w) ≤ ((r : ℝ) + 2) ^ 2)
    (gap : ((r : ℝ) - 1) * w ≤ r * s) (bound : (D : ℝ) ≤ d / s + 5 * k * r + 1) :
    3 * D * (r - 1) ≤ (r + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rm1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by push_cast [Nat.cast_sub hr]; ring
  -- `(d/s)(r - 1) ≤ d r / w`.
  have ratio : d / s * ((r : ℝ) - 1) ≤ d / w * r := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ spos wpos]
    have : ((r : ℝ) - 1) * w ≤ r * s := gap
    nlinarith
  have tri : 3 * (d / s) * ((r : ℝ) - 1) ≤ ((r : ℝ) + 2) ^ 2 * r := by
    have := mul_le_mul_of_nonneg_right triangle (by linarith : (0 : ℝ) ≤ r)
    nlinarith
  have scaled : (D : ℝ) * ((r : ℝ) - 1) ≤ (d / s + 5 * k * r + 1) * ((r : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right bound (by linarith)
  have real : (3 * D * (r - 1 : ℕ) : ℝ) ≤
      ((r : ℝ) + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1 : ℕ) := by
    rw [rm1]
    nlinarith
  exact_mod_cast real

/-- **§1 for one basis.** Lifts of `A` in an arc of width `w`, members `u, v` with
`(r - 1) w ≤ r (y v - y u)`, and coset coverage for the lift lattice give the
`LatticeBound` inequality for the exact order `D`. -/
theorem OrderAtMost.lattice_inequality_of_cosetCovers {r D : ℕ} (hr : 2 ≤ r)
    (order : OrderAtMost A r) (exact : ExactOrder A D) {θ γA w : ℝ}
    (lift : ∀ a, A a → ∃ j : ℤ, y a = a * θ + j)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v) (differ : y u < y v)
    (gap : ((r : ℝ) - 1) * w ≤ r * (y v - y u))
    (coverage : ∀ (β : ℝ) (d : ℕ), 0 < d →
      (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
      ∃ k ≤ latticeRepeats, ∃ N₀ : ℤ, CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d) :
    ∃ k ≤ latticeRepeats,
      3 * D * (r - 1) ≤ (r + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1) := by
  obtain ⟨β, d, dpos, shape, triangle⟩ :=
    order.three_mul_div_le_of_lifts exact.1 lift arc hu hv differ
  obtain ⟨k, kLe, N₀, covers⟩ := coverage β d dpos shape
  have contains : ∀ n i : ℤ, liftLattice A y u n (n * β + i * (d : ℝ)) :=
    fun n i => (shape _ _).2 ⟨i, rfl⟩
  have spos : 0 < y v - y u := by linarith
  have wpos : 0 < w := by linarith [(arc u hu).1, (arc v hv).2]
  have bound := exactOrder_le_note hr exact covers (by exact_mod_cast dpos) contains arc hu hv
    rfl spos gap
  exact ⟨k, kLe, lattice_inequality (by omega) (Nat.cast_nonneg d) spos wpos triangle gap bound⟩

/-- **`LatticeBound` from §1's inputs.** It suffices that every basis of order at most
`r ≥ 100` whose exact order `D` exceeds `r²/3` has lifts in an arc, near-extremal members
and coset coverage of its lift lattice with some `k ≤ latticeRepeats`. -/
theorem latticeBound_of_cosetCovers
    (inputs : ∀ r ≥ 100, ∀ (A : BasisSet) (D : ℕ), OrderAtMost A r → ExactOrder A D →
      r ^ 2 < 3 * D →
      ∃ (θ γA w : ℝ) (y : ℕ → ℝ) (u v : ℕ),
        (∀ a, A a → ∃ j : ℤ, y a = a * θ + j) ∧
        (∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) ∧ A u ∧ A v ∧ y u < y v ∧
        ((r : ℝ) - 1) * w ≤ r * (y v - y u) ∧
        ∀ (β : ℝ) (d : ℕ), 0 < d →
          (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
          ∃ k ≤ latticeRepeats, ∃ N₀ : ℤ,
            CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d) :
    LatticeBound := by
  intro r large D attainable big
  obtain ⟨A, order, exact⟩ := attainable
  obtain ⟨θ, γA, w, y, u, v, lift, arc, hu, hv, differ, gap, coverage⟩ :=
    inputs r large A D order exact big
  exact order.lattice_inequality_of_cosetCovers (by omega) exact lift arc hu hv differ gap
    coverage

end Erdos336
end

-- Erdos336Real.UpperConditional
section

/-!
# The one-third upper bound from two outstanding hypotheses

This module chains §4 and §1 of `docs/upper-bound.md` for every basis. Only two inputs
remain, and both are stated as explicit propositions:

* `UniformPrefix` is (U) at `c = 1/1300`. For `r ≥ 100` and every basis `A` of order at
  most `r` with an exact order, the shift `B = A − min A` has `⌈r²/100⌉ • B` meeting every
  window `[x, x + L)` with `x ≥ L` in at least `L / 1300` points, for some `L > 0`.
* `NarrowCoverage` is bounded coset coverage for narrow lifts. Take lifts `y a = aθ + j` in
  an arc of width `0 < w ≤ C₀/r²`, where `C₀ = thinWidth`, and members `u, v` with
  `(r − 1) w ≤ r (y v − y u)`. Then, for the lift lattice `{(n, nβ + jd)}`, some
  `k ≤ latticeRepeats` has `CosetCovers` with `k r` summands in the window
  `[k r w, k r w + d)`.

The chain for one basis with `r ≥ 100` and exact order `D > r²/3` (`latticeBound_of_inputs`):

1. `OrderAtMost.exists_thin_character` (§4) gives `θ` with `‖θ‖ ≥ c²/(6πL)` and
   `‖bθ‖ ≤ 600/(c² r²)` on `B`.
2. `exists_arc_of_thin_character` with `η = 1/r` gives lifts in an arc of width
   `w ≤ 1200/(c² r²) = C₀/r²` and members with `(1 − 1/r) w < y v − y u`.
3. `OrderAtMost.lattice_inequality_of_cosetCovers` (§1) gives `LatticeBound`'s inequality.

`problem336_of_inputs` and `problemLeast_of_inputs` give both formulations: the at-most
order of `Problem336` and the least order of `ProblemLeast`.
-/

open Erdos336 Real
open scoped Pointwise

namespace Erdos336Real

/-- **(U) at `c = 1/1300` (hypothesis).** -/
def UniformPrefix : Prop :=
  ∀ r ≥ 100, ∀ (A : BasisSet) (D a₀ : ℕ), OrderAtMost A r → ExactOrder A D → A a₀ →
    (∀ a, A a → a₀ ≤ a) →
    ∃ L : ℕ, 0 < L ∧ ∀ x, L ≤ x →
      (1 / 1300 : ℝ) * L ≤ windowCount (((r ^ 2 + 99) / 100) • shiftSet A a₀) x L

/-- **Bounded coset coverage for narrow lifts (hypothesis).** -/
def NarrowCoverage : Prop :=
  ∀ r ≥ 100, ∀ (A : BasisSet) (D : ℕ), OrderAtMost A r → ExactOrder A D →
    ∀ (θ γA w : ℝ) (y : ℕ → ℝ) (u v : ℕ),
      (∀ a, A a → ∃ j : ℤ, y a = a * θ + j) →
      (∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) → 0 < w → w ≤ (thinWidth : ℝ) / r ^ 2 →
      A u → A v → y u < y v → ((r : ℝ) - 1) * w ≤ r * (y v - y u) →
      ∀ (β : ℝ) (d : ℕ), 0 < d →
        (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
        ∃ k ≤ latticeRepeats, ∃ N₀ : ℤ,
          CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d

/-- At `c = 1/1300` the arc width `2 · 600/(c² r²)` is `C₀ / r²`. -/
theorem two_mul_thin_bound (r : ℕ) :
    2 * (600 / ((1 / 1300 : ℝ) ^ 2 * r ^ 2)) = (thinWidth : ℝ) / r ^ 2 := by
  unfold thinWidth
  push_cast
  rcases eq_or_ne (r : ℝ) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- A set with an exact order `D > 0` has a least member. -/
theorem exists_min_of_exactOrder {A : BasisSet} {D : ℕ} (exact : ExactOrder A D)
    (Dpos : 0 < D) : ∃ a₀, A a₀ ∧ ∀ a, A a → a₀ ≤ a := by
  obtain ⟨N, cover⟩ := exact.1
  obtain ⟨xs, length, -, members⟩ := cover N le_rfl
  obtain ⟨x, hx⟩ : ∃ x, x ∈ xs := by
    cases xs with
    | nil => simp at length; omega
    | cons x _ => exact ⟨x, List.mem_cons_self⟩
  obtain ⟨a₀, ha₀, least⟩ := exists_least (P := A) x (members x hx)
  exact ⟨a₀, ha₀, fun a ha ↦ by
    by_contra lt
    exact least a (by omega) ha⟩

/-- **`LatticeBound` from (U) and narrow coverage.** -/
theorem latticeBound_of_inputs (uniform : UniformPrefix) (coverage : NarrowCoverage) :
    LatticeBound := by
  intro r large D attainable big
  obtain ⟨A, order, exact⟩ := attainable
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_of_exactOrder exact (by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; have : 0 < r ^ 2 := by positivity
      omega
    · exact h)
  obtain ⟨L, hL, hU⟩ := uniform r large A D a₀ order exact ha₀ hmin
  -- §4: a thin character.
  obtain ⟨θ, far, near⟩ := OrderAtMost.exists_thin_character order exact large big ha₀ hmin
    (by norm_num : (0 : ℝ) < 1 / 1300) hL hU
  have hr : (100 : ℝ) ≤ r := by exact_mod_cast large
  -- Lifts in a narrow arc with near-extremal members, `η = 1/r`.
  obtain ⟨θr, y, γ, w, u, v, -, lift, arc, wpos, wLe, hu, hv, uv, gapη⟩ :=
    exists_arc_of_thin_character exact.1 hmin (by positivity) far near
      (by positivity : (0 : ℝ) < 1 / r) (by rw [div_le_one (by linarith)]; linarith)
  rw [two_mul_thin_bound] at wLe
  have gap : ((r : ℝ) - 1) * w ≤ r * (y v - y u) := by
    have := mul_le_mul_of_nonneg_left gapη.le (by linarith : (0 : ℝ) ≤ r)
    have expand : (r : ℝ) * ((1 - 1 / r) * w) = ((r : ℝ) - 1) * w := by
      field_simp
    linarith
  -- §1 with the coverage hypothesis.
  exact order.lattice_inequality_of_cosetCovers (by omega) exact lift arc hu hv uv gap
    (coverage r large A D order exact θr γ w y u v lift arc wpos wLe hu hv uv gap)

/-- **Erdős #336, at-most formulation**, from (U) and narrow coverage. -/
theorem problem336_of_inputs (uniform : UniformPrefix) (coverage : NarrowCoverage) :
    Problem336 :=
  problem336_of_lattice (latticeBound_of_inputs uniform coverage)

/-- **Erdős #336, least-order formulation**, from (U) and narrow coverage. -/
theorem problemLeast_of_inputs (uniform : UniformPrefix) (coverage : NarrowCoverage) :
    ProblemLeast :=
  problemLeast_of_lattice (latticeBound_of_inputs uniform coverage)

end Erdos336Real
end

-- Erdos336Real.PrefixGrowth
section

/-!
# Uniform density (U) from the density-growth lemma

§4 of `docs/upper-bound.md` derives (U) at `c = 1/1300` from (G1) and (P). (P) is
`density_sub_le_window` and (G1) is `density_nsmul_ge_real`. For a basis of order at most
`r ≥ 100` with exact order `D`, let `X = rB`, `t₀ = ⌈r²/100⌉` and `k = ⌊t₀ / r⌋ ≥ 1`.

* `d(X) ≥ 1/r` and `X` generates `ℤ` (`PrefixWeakDensity`).
* (G1) with `δ = 1/r` gives `d(kX) ≥ min(1/2, (k + 12)/(13 r))`, which exceeds `1/1300`
  because `r < 100 (k + 1)`.
* `kX = (kr) B ⊆ t₀ B`, so `d(t₀ B) > 1/1300`.
* (P) with the margin `d(t₀ B) − 1/1300` gives one length `L` such that every window
  `[x, x + L)` with `x ≥ L` holds at least `L / 1300` elements of `t₀ B`.
-/

open Erdos336 Erdos336.Density Real
open scoped Pointwise

namespace Erdos336Real

/-- The arithmetic of `k = ⌊⌈r²/100⌉ / r⌋`: `1 ≤ k`, `k r ≤ t₀` and `r < 100 (k + 1)`. -/
theorem growth_constants {r : ℕ} (hr : 100 ≤ r) :
    1 ≤ (r ^ 2 + 99) / 100 / r ∧ r * ((r ^ 2 + 99) / 100 / r) ≤ (r ^ 2 + 99) / 100 ∧
      r < 100 * ((r ^ 2 + 99) / 100 / r + 1) := by
  have hs : 100 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr
  set t₀ := (r ^ 2 + 99) / 100
  set k := t₀ / r
  have hr0 : 0 < r := by omega
  refine ⟨(Nat.le_div_iff_mul_le hr0).2 (by omega), Nat.mul_div_le t₀ r, ?_⟩
  have lt : t₀ < k * r + r := Nat.lt_div_mul_add hr0
  have : r * r < (100 * (k + 1)) * r := by
    rw [← sq]
    have : r ^ 2 ≤ 100 * t₀ := by omega
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right this

/-- **(U) at `c = 1/1300` from (G1) and (P).** -/
theorem uniformPrefix : UniformPrefix := by
  intro r hr A D a₀ order exact ha₀ hmin
  obtain ⟨hk1, hkt, hkr⟩ := growth_constants hr
  set t₀ := (r ^ 2 + 99) / 100
  set k := t₀ / r
  set B := shiftSet A a₀
  set X := liftSet (r • B)
  have hr' : (100 : ℝ) ≤ r := by exact_mod_cast hr
  -- (G1) for `X = rB` with `δ = 1/r`.
  have h0X : (0 : ℤ × Unit) ∈ X :=
    ⟨0, Set.zero_mem_nsmul (zero_mem_shiftSet ha₀), map_zero embed⟩
  have grow := density_nsmul_ge_real (δ := 1 / r) h0X
    (mem_nsmul_sub_liftSet exact.1 ha₀ hmin (by omega)) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    (inv_le_density_liftSet order ha₀ hmin (by omega)) hk1
  -- `kX ⊆ t₀ B`.
  have sub : k • X ⊆ liftSet (t₀ • B) := by
    rw [← liftSet_nsmul, ← mul_nsmul]
    exact liftSet_mono (nsmul_subset_nsmul (zero_mem_shiftSet ha₀) hkt)
  -- The growth bound exceeds `1/1300`.
  have gap : (1 / 1300 : ℝ) < density (liftSet (t₀ • B)) := by
    refine lt_of_lt_of_le ?_ (grow.trans (density_mono sub))
    refine lt_min (by norm_num) ?_
    have hk' : (r : ℝ) < 100 * (k + 1) := by exact_mod_cast hkr
    have expand : 1 / (r : ℝ) + ((k : ℝ) - 1) * (1 / r) / 13 = (k + 12) / (13 * r) := by
      field_simp
      ring
    rw [expand, lt_div_iff₀ (by positivity)]
    linarith
  -- (P) with the margin `d(t₀ B) − 1/1300`.
  obtain ⟨R₀, hR₀, N₀, hP⟩ := density_sub_le_window (liftSet (t₀ • B)) (sub_pos.2 gap)
  refine ⟨R₀ + N₀.toNat, by omega, fun x hx ↦ ?_⟩
  have hx' : N₀ ≤ (x : ℤ) := (Int.self_le_toNat N₀).trans (by exact_mod_cast (by omega))
  have := hP (R₀ + N₀.toNat) (by omega) x hx'
  rw [window_liftSet, sub_sub_cancel, le_div_iff₀ (by positivity)] at this
  linarith

/-- **Erdős #336, both formulations**, from narrow coverage. -/
theorem problem336_of_narrowCoverage (coverage : NarrowCoverage) :
    Problem336 ∧ ProblemLeast :=
  ⟨problem336_of_inputs uniformPrefix coverage, problemLeast_of_inputs uniformPrefix coverage⟩

end Erdos336Real
end

-- Erdos336Real.RegionNarrowCoverage
section

/-!
# Narrow coverage, and Erdős #336

`NarrowCoverage` (`UpperConditional`) asks for bounded coset coverage of the lift lattice of
narrow lifts. Here it is proved (`narrowCoverage`) by running (G2) in the quotient
`Q = ℤ × ZMod g` of §1 with `δ = 1/(5 C₀)`:

* `zero_mem_rSums` and `rSums_generates`: `X` contains zero and generates `Q`.
* `density_rSums_ge`: `d(X) ≥ 1/(5 C₀)`, from the weak cover, `d ≥ 1` and `w ≤ C₀/r²`.
* `Density.exists_nsmul_cover`: some `k = 2⌈7/δ⌉ ≤ 14/δ + 2 = 70 C₀ + 2 = latticeRepeats`
  has `k • X` containing every point of large height.
* `coverage_of_eventually_mem` turns this into `CosetCovers` with `k r` summands.

`problem336_of_narrowCoverage` then gives both formulations unconditionally
(`problem336_and_least`).
-/

open Erdos336 Erdos336.Quotient

namespace Erdos336Real

/-- **Narrow coverage holds.** -/
theorem narrowCoverage : NarrowCoverage := by
  intro r hr A D order _ θ γA w y u v _ arc _ wLe hu hv differ gap
  refine coverage_of_eventually_mem hu hv differ ?_
  intro β d j₀ dpos shape step
  have ht : ((v : ℤ) - u) ≠ 0 := by
    intro zero
    have : v = u := by omega
    subst this
    exact lt_irrefl _ differ
  haveI := neZero (j₀ := j₀) ht
  have C₀pos : (0 : ℝ) < thinWidth := by unfold thinWidth; norm_num
  have hδ : (0 : ℝ) < 1 / (5 * thinWidth) := by positivity
  have hδ1 : (1 : ℝ) / (5 * thinWidth) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 5 * thinWidth := by unfold thinWidth; norm_num
    exact one_div_le_one_div_of_le (by norm_num) this
  have density := density_rSums_ge (by omega) order C₀pos arc wLe hu hv differ gap dpos shape step
  obtain ⟨H, cover⟩ := Density.exists_nsmul_cover (zero_mem_rSums hu r d)
    (rSums_generates hu (by omega) (by exact_mod_cast dpos) shape ht) hδ hδ1 density
  refine ⟨2 * ⌈7 / (1 / (5 * (thinWidth : ℝ)))⌉₊, ?_, H, cover⟩
  have bound := Density.two_mul_ceil_le hδ
  have repeats : 14 / (1 / (5 * (thinWidth : ℝ))) + 2 = (latticeRepeats : ℝ) := by
    unfold latticeRepeats
    push_cast
    field_simp
    ring
  exact_mod_cast bound.trans repeats.le

/-- **Erdős #336**: `h(r)/r² → 1/3`, in both the at-most and the least-order formulation. -/
theorem problem336_and_least : Problem336 ∧ ProblemLeast :=
  problem336_of_narrowCoverage narrowCoverage

end Erdos336Real
end

end Submissions.Erdos336LeastOrderLimit.Complete

namespace Submissions.Erdos336LeastOrderLimit.Complete

/-- Erdős #336, least-order formulation (Erdős–Graham g). Ported from that1nerdy/erdos 71329f5.
Colin Snyder earlier proved the at-most formulation (erdosproblems.com proof claim, 2026-07-15). -/
theorem proof : Erdos336.ProblemLeast := Erdos336Real.problem336_and_least.2

end Submissions.Erdos336LeastOrderLimit.Complete
