module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_projective_space_projection_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_basechange_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp

@[expose] public section

open CategoryTheory Limits

namespace HodgeAtoms

@[blueprint "projective_space_base_projective"]
theorem projectiveSpace_base_projective
    {Y Z : AlgebraicGeometry.Scheme} (g : Y ⟶ Z)
    (hg : AlgebraicGeometry.IsProjective g) (d : ℕ) :
    AlgebraicGeometry.IsProjective
      (ProjectiveSpace.toBase (Fin (d + 1)) Y ≫ g) := by
  obtain ⟨P⟩ := hg.nonempty_presentation
  let e : ProjectiveSpace (Fin (d + 1)) Y ⟶
      ProjectiveSpace (Fin (d + 1)) (ProjectiveSpace (Fin (P.ambientDimension + 1)) Z) :=
    pullback.map _ _ _ _ P.immersion (𝟙 _) (𝟙 _)
      (by apply Subsingleton.elim) (by apply Subsingleton.elim)
  have he : AlgebraicGeometry.IsClosedImmersion e :=
    projectiveSpace_basechange_closedImmersion P.immersion P.isClosedImmersion d
  have heq :
      e ≫ ProjectiveSpace.toBase (Fin (d + 1))
          (ProjectiveSpace (Fin (P.ambientDimension + 1)) Z) =
        ProjectiveSpace.toBase (Fin (d + 1)) Y ≫ P.immersion := by
    dsimp [e, ProjectiveSpace.toBase]
    exact pullback.lift_fst _ _ _
  have hp := projectiveSpace_projectiveSpace_projection_projective Z d P.ambientDimension
  have h := projective_closedImmersion_comp e _ he hp
  rw [← P.immersion_toBase, ← Category.assoc, ← heq, Category.assoc]
  exact h

end HodgeAtoms
