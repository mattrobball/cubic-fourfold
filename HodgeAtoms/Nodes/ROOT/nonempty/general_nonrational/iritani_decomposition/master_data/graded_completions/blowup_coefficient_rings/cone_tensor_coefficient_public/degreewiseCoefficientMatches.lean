module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis


@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings




/-- A target coefficient map on `M'` agrees with a source coefficient map on `M` at finite
precision for an `R`-linear map `f : S →ₗ[R] T` between submodules of quotient sequences:
there exists a source level `K₀` such that for every `x ∈ S` and all quotient representatives
`a : M` of `x K₀` and `b : M'` of `(f x) N`, we have `newCoefficient b = oldCoefficient a`. -/
def degreewiseCoefficientMatches
    {R : Type*} [CommRing R]
    {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {K : ℕ → Submodule R M} {L : ℕ → Submodule R M'}
    {S : Submodule R (∀ n : ℕ, M ⧸ K n)} {T : Submodule R (∀ n : ℕ, M' ⧸ L n)}
    (f : S →ₗ[R] T) (N : ℕ)
    {C : Type*} (oldCoefficient : M → C) (newCoefficient : M' → C) : Prop :=
  ∃ K₀ : ℕ, ∀ (x : S) (a : M) (b : M'),
    x.1 K₀ = Submodule.Quotient.mk a →
    (f x).1 N = Submodule.Quotient.mk b →
    newCoefficient b = oldCoefficient a


end HodgeAtoms.BlowupCoefficientRings
