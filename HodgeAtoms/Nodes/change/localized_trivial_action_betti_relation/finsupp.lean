module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Finsupp.Basic

public section

namespace HodgeAtoms.Stack

/-- Transfer equality of finitely supported combinations by testing a single finite
relation on the support of their difference. -/
theorem localizedLinearCombination_eq_of_sum
    {L I A M N : Type*} [CommRing L] [CommRing A] [AddCommGroup M] [Module L M]
    [AddCommGroup N] [Module A N] (φ : L →+* A) (x : I → M) (y : I → N)
    (h : ∀ (s : Finset I) (b : I → L), (∑ i ∈ s, b i • x i) = 0 →
      (∑ i ∈ s, φ (b i) • y i) = 0)
    (l l' : I →₀ L)
    (hl : Finsupp.linearCombination L x l = Finsupp.linearCombination L x l') :
    l.sum (fun i b => φ b • y i) = l'.sum (fun i b => φ b • y i) := by
  have hz : Finsupp.linearCombination L x (l - l') = 0 := by rw [map_sub, hl, sub_self]
  rw [Finsupp.linearCombination_apply] at hz
  apply sub_eq_zero.mp
  rw [← Finsupp.sum_sub_index (h := fun i b => φ b • y i)
    (fun i a b => by rw [map_sub, sub_smul])]
  exact h (l - l').support (l - l') hz

end HodgeAtoms.Stack
