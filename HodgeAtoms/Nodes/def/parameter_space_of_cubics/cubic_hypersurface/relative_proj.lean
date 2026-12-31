module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/-- The projective spectrum `Proj A` of an `ℕ`-graded commutative `R`-algebra `A`, as an object over
`Spec R` through the library's structure morphism `Proj.toSpecCoeff` to the spectrum of the
coefficient ring. The base ring `R` is any commutative ring; it is read off from the grading. -/
@[blueprint "def.parameter_space_of_cubics.cubic_hypersurface.relative_proj"]
noncomputable def relativeProjOverComplex
    {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    Over (Spec (CommRingCat.of R)) :=
  Over.mk (Proj.toSpecCoeff 𝒜)
