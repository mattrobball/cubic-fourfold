module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points

public section

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The morphism of projective schemes induced by the graded quotient by a homogeneous ideal. -/
@[blueprint "projective_homogeneous_quotient_immersion"]
noncomputable def projectiveHomogeneousQuotientImmersion {R σ : Type} [CommRing R]
    (I : HomogeneousIdeal (homogeneousSubmodule σ R)) :
    Proj I.quotientGrading ⟶ Proj (homogeneousSubmodule σ R) := by
  let q : homogeneousSubmodule σ R →+*ᵍ I.quotientGrading :=
    { toRingHom := Ideal.Quotient.mk I.toIdeal
      map_mem := fun hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx }
  exact Proj.map q (HomogeneousIdeal.irrelevant_le_map_of_surjective q Ideal.Quotient.mk_surjective)

/-- The projective morphism induced by a homogeneous quotient is a closed immersion. -/
theorem projectiveHomogeneousQuotientImmersion_isClosedImmersion {R σ : Type} [CommRing R]
    (I : HomogeneousIdeal (homogeneousSubmodule σ R)) :
    IsClosedImmersion (projectiveHomogeneousQuotientImmersion I) := by
  unfold projectiveHomogeneousQuotientImmersion
  exact AlgebraicGeometry.Proj.isClosedImmersion_map _ _ Ideal.Quotient.mk_surjective

/-- The points in the image of the projective quotient are exactly the zeros of its ideal. -/
theorem range_projectiveHomogeneousQuotientImmersion {R σ : Type} [CommRing R]
    (I : HomogeneousIdeal (homogeneousSubmodule σ R)) :
    Set.range (projectiveHomogeneousQuotientImmersion I) =
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule σ R) (I : Set (MvPolynomial σ R)) := by
  ext p
  unfold projectiveHomogeneousQuotientImmersion
  change p ∈ Set.range (Proj.map _ _).base ↔ _
  rw [mem_range_proj_map_iff _ _ Ideal.Quotient.mk_surjective]
  change (∀ a, Ideal.Quotient.mk I.toIdeal a = 0 → a ∈ p.asHomogeneousIdeal.toIdeal) ↔
    ((I : Set (MvPolynomial σ R)) ⊆ p.asHomogeneousIdeal)
  constructor
  · intro h a ha
    exact h a (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  · intro h a ha
    exact h (Ideal.Quotient.eq_zero_iff_mem.mp ha)

end HodgeAtoms
