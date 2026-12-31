module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.carrier_public.quotientMap
import HodgeAtoms.Nodes.change.schemeTheoreticProjectiveHypersurfaceGeneral

public section

open CategoryTheory AlgebraicGeometry

section

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
  (F : A) (d : ℕ) (hF : F ∈ 𝒜 d)

/-- The hypersurface inclusion is the projective map induced by the graded quotient. -/
theorem scheme_hypersurface_subscheme_ι_eq_proj_map :
    let I := schemeHypersurfaceIdeal 𝒜 F d hF
    letI : GradedRing I.quotientGrading :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.toIdeal I.isHomogeneous
    let q := SchemeHypersurfaceSubscheme.quotientMap 𝒜 F d hF
    let hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    (scheme_hypersurface_subscheme A 𝒜 F d hF).ι =
      Proj.map q (HomogeneousIdeal.irrelevant_le_map_of_surjective q hq) := by
  dsimp only [scheme_hypersurface_subscheme,
    HodgeAtoms.schemeTheoreticProjectiveHypersurfaceGeneral]

end

/-- The hypersurface inclusion commutes with the structure morphisms over the complex base. -/
theorem scheme_hypersurface_subscheme_ι_toSpecCoeff
    {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    (F : A) (d : ℕ) (hF : F ∈ 𝒜 d) :
    let I := schemeHypersurfaceIdeal 𝒜 F d hF
    letI : GradedAlgebra I.quotientGrading :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.toIdeal I.isHomogeneous
    (scheme_hypersurface_subscheme A 𝒜 F d hF).ι ≫ Proj.toSpecCoeff (R := ℂ) 𝒜 =
      Proj.toSpecCoeff (R := ℂ) (A := A ⧸ I.toIdeal) I.quotientGrading := by
  let I := schemeHypersurfaceIdeal 𝒜 F d hF
  letI : GradedAlgebra I.quotientGrading :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.toIdeal I.isHomogeneous
  dsimp only
  rw [scheme_hypersurface_subscheme_ι_eq_proj_map]
  exact Proj.map_toSpecCoeff 𝒜 _ _ (fun _ => rfl)
