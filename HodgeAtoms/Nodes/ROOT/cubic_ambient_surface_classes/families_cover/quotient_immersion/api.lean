module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.quotient_immersion
import all HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.quotient_immersion

public section

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The projective quotient morphism is `Proj.map` of the graded quotient homomorphism. -/
theorem projectiveHomogeneousQuotientImmersion_eq_map {R σ : Type} [CommRing R]
    (I : HomogeneousIdeal (homogeneousSubmodule σ R)) :
    projectiveHomogeneousQuotientImmersion I =
      Proj.map (𝒜 := homogeneousSubmodule σ R) (ℬ := I.quotientGrading)
        { toRingHom := Ideal.Quotient.mk I.toIdeal
          map_mem := fun hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx }
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective) := by
  rfl

end HodgeAtoms
