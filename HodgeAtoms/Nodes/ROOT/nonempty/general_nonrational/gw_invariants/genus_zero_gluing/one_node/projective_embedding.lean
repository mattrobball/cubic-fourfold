module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension

/-! # A smooth projective variety embeds in a projective space -/

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A smooth projective complex variety has a closed embedding over the complex numbers into a smooth
projective complex variety that is a projective space. -/
theorem exists_projective_embedding (Y : SmoothProjectiveComplexVariety) :
    ∃ (A : SmoothProjectiveComplexVariety) (m : ℕ)
      (_ : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ)))))
      (j : Y.over ⟶ A.over), IsClosedImmersion j.left := by
  obtain ⟨P⟩ := Y.projective.nonempty_presentation
  have h1 : IsIntegral (ProjectiveSpace (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))) :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ _
  have h2 : Smooth (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))) :=
    (HodgeAtoms.projective_space_smooth_relative_dimension P.ambientDimension).smooth
  have h3 : IsProjective (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1))
      (Spec (CommRingCat.of ℂ))) :=
    ⟨⟨{ ambientDimension := P.ambientDimension
        immersion := 𝟙 _
        immersion_toBase := Category.id_comp _ }⟩⟩
  let A : SmoothProjectiveComplexVariety :=
    { scheme := ProjectiveSpace (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))
      structureMap := ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)) }
  exact ⟨A, P.ambientDimension, ⟨Iso.refl _⟩, Over.homMk P.immersion P.immersion_toBase,
    P.isClosedImmersion⟩

end HodgeAtoms.Stack
