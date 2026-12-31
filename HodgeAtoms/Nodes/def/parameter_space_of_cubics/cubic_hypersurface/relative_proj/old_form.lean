module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- Bridge to the old form: the structure morphism of `relativeProjOverComplex A 𝒜` is the canonical
morphism `Proj A ⟶ Spec A₀` followed by the morphism of spectra induced by `R → A₀`. -/
@[blueprint "relative_proj_old_form"]
theorem relativeProjOverComplex_eq_toSpecZero
    {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    relativeProjOverComplex A 𝒜 =
      Over.mk (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
  rw [relativeProjOverComplex, Proj.toSpecCoeff_def]
