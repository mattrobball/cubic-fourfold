module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Complex projective `m`-space is a complex projective variety: integral, with identity
presentation into itself. -/
@[blueprint "projective_space_is_projective_variety"]
theorem projectiveSpace_is_projective_variety (m : ℕ) :
    let Y : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ)))
    «def.projective_variety» Y.left Y.hom := by
  intro Y
  refine ⟨TwistInvariance.projectiveSpace_fin_isIntegral ℂ m, ?_⟩
  refine ⟨⟨{ ambientDimension := m
             immersion := 𝟙 _
             immersion_toBase := Category.id_comp _ }⟩⟩

end HodgeAtoms
