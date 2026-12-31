module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Pi

public section

namespace HodgeAtoms

/-- If every term of a finite sum is supported where a predicate `p` on the root
exponent holds, then the sum is supported there as well. -/
theorem finset_sum_support_parity {ι A B H : Type*} [AddCommMonoid H]
    (s : Finset ι) (f : ι → (A × ℤ) → B → H) (p : ℤ → Prop)
    (hf : ∀ i ∈ s, ∀ x m, f i x m ≠ 0 → p x.2) :
    ∀ x m, (∑ i ∈ s, f i) x m ≠ 0 → p x.2 := by
  intro x m hne
  have hsum : (∑ i ∈ s, f i) x m = ∑ i ∈ s, f i x m := by
    simp only [Finset.sum_apply]
  rw [hsum] at hne
  obtain ⟨i, his, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hf i his x m hi

end HodgeAtoms
