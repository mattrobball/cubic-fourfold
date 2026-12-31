module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
import all HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The structure morphism of `relativeProjOverComplex A 𝒜` is `Proj.toSpecCoeff 𝒜`. -/
theorem relativeProjOverComplex_hom
    {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    (relativeProjOverComplex A 𝒜).hom = Proj.toSpecCoeff 𝒜 := by
  rfl

end HodgeAtoms
