module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

/-- An additive self-map `G` of `V ⊗ R` with `G (x ⊗ r) = g x ⊗ r` fixes every finite sum of pure
tensors whose `V`-factors are fixed by `g`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.tensor_sum_fixed"]
theorem tensor_sum_fixed
    {K R V ι : Type*} [CommRing K] [AddCommGroup R] [Module K R] [AddCommGroup V] [Module K V]
    [Fintype ι] (g : V → V) (c a : V) (r₁ r₂ : R) (b : ι → V) (t : ι → R)
    (hc : g c = c) (ha : g a = a) (hb : ∀ i, g (b i) = b i)
    (G : V ⊗[K] R → V ⊗[K] R) (hG : ∀ x r, G (x ⊗ₜ[K] r) = g x ⊗ₜ[K] r)
    (hadd : ∀ u w, G (u + w) = G u + G w) :
    G (c ⊗ₜ[K] r₁ + a ⊗ₜ[K] r₂ + ∑ i, b i ⊗ₜ[K] t i) =
      c ⊗ₜ[K] r₁ + a ⊗ₜ[K] r₂ + ∑ i, b i ⊗ₜ[K] t i := by
  classical
  have h0 : G 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have hsum (S : Finset ι) : G (∑ i ∈ S, b i ⊗ₜ[K] t i) = ∑ i ∈ S, b i ⊗ₜ[K] t i := by
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert i S hi ih => rw [Finset.sum_insert hi, hadd, hG, hb, ih]
  rw [hadd, hadd, hG, hG, hc, ha, hsum]

end HodgeAtoms
