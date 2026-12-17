namespace Submissions.Erdos336ZeroPadding.Padding

def Represents (A : Nat → Prop) (k n : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

def OrderAtMost (A : Nat → Prop) (r : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ k ≤ r, Represents A k n

def CoversExactly (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, Represents A k n

def ExactOrder (A : Nat → Prop) (k : Nat) : Prop :=
  CoversExactly A k ∧ ∀ j < k, ¬ CoversExactly A j

/-- Padding with zeros lengthens a representation without changing its sum. -/
theorem pad {A : Nat → Prop} {k n r : Nat} (rep : Represents A k n) (zero : A 0)
    (bound : k ≤ r) : Represents A r n := by
  induction bound with
  | refl => exact rep
  | step _ ih =>
    obtain ⟨xs, length, sum, members⟩ := ih
    refine ⟨0 :: xs, by simp [length], by simp [sum], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact zero
    · exact members x h

theorem proof : ∀ (A : Nat → Prop) (r k : Nat),
    OrderAtMost A r → ExactOrder A k → r < k → ¬ A 0 := by
  intro A r k order exactOrder gap zero
  obtain ⟨N, cover⟩ := order
  refine exactOrder.2 r gap ⟨N, fun n hn => ?_⟩
  obtain ⟨j, bound, rep⟩ := cover n hn
  exact pad rep zero bound

end Submissions.Erdos336ZeroPadding.Padding
