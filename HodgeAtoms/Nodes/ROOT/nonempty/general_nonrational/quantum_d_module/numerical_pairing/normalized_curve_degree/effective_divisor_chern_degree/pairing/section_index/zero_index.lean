module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

public section

namespace HodgeAtoms

/-- A function whose values agree with the coefficients on a Weil divisor's finite support has
sum equal to the divisor degree. -/
@[blueprint "effective_divisor_section_zero_index"]
theorem effectiveDivisorSectionZeroIndex {X : Type*}
    (D : X →₀ ℤ) (S : Finset X) (m : X → ℤ)
    (hS : S = D.support) (hm : ∀ x ∈ S, m x = D x) :
    (∑ x ∈ S, m x) = D.sum (fun _ n => n) := by
  have hsupport : D.support ⊆ S := by rw [hS]
  rw [D.sum_of_support_subset hsupport (fun _ n => n) (fun _ _ => rfl)]
  exact Finset.sum_congr rfl hm

end HodgeAtoms
