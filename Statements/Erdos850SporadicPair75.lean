import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

namespace Statements.Erdos850SporadicPair75

/-- The sporadic pair 75, 1215 (outside the Benelux family) matches prime support at offsets 0 and 1 but not at offset 2. -/
abbrev statement : Prop :=
  let x := 75
  let y := 1215
  x ≠ y ∧
    x.primeFactors = y.primeFactors ∧
    (x + 1).primeFactors = (y + 1).primeFactors ∧
    (x + 2).primeFactors ≠ (y + 2).primeFactors

theorem target : statement := sorry

end Statements.Erdos850SporadicPair75
