/-! Ported from that1nerdy/erdos aa72084 (Erdos336.lean Erdos336/GapAbsorption.lean Erdos336/UniformBound.lean Erdos336/Attainment.lean), unchanged except namespaces. -/

/-! Asymptotic additive bases for https://www.erdosproblems.com/336. -/

namespace Submissions.Erdos336AttainedMaxima.Attainment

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

end Submissions.Erdos336AttainedMaxima.Attainment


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

namespace Submissions.Erdos336AttainedMaxima.Attainment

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

end Submissions.Erdos336AttainedMaxima.Attainment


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

namespace Submissions.Erdos336AttainedMaxima.Attainment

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

end Submissions.Erdos336AttainedMaxima.Attainment


/-!
# The at-most-order maximum is attained

For every positive `r`, some exact order is attainable with order at most `r`:
the set of all naturals has order at most `r` and exact order `1`. Every
attainable exact order is bounded by `ExactOrder.uniformBound`, so a largest
one exists. Choosing it for each `r` gives an `h` with `Extremal h`, the first
half of `Problem336`.
-/

namespace Submissions.Erdos336AttainedMaxima.Attainment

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

end Submissions.Erdos336AttainedMaxima.Attainment

namespace Submissions.Erdos336AttainedMaxima.Attainment

theorem proof : ∃ h : Nat → Nat, ∀ r ≥ 2,
    (∃ A, OrderAtMost A r ∧ ExactOrder A (h r)) ∧
    ∀ k, (∃ A, OrderAtMost A r ∧ ExactOrder A k) → k ≤ h r :=
  extremal_exists

end Submissions.Erdos336AttainedMaxima.Attainment
