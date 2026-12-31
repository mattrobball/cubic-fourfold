module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_base_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "projective_morphism_comp"]
theorem projectiveMorphism_comp
    {X Y Z : AlgebraicGeometry.Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : AlgebraicGeometry.IsProjective f)
    (hg : AlgebraicGeometry.IsProjective g) :
    AlgebraicGeometry.IsProjective (f ≫ g) := by
  obtain ⟨P⟩ := hf.nonempty_presentation
  rw [← P.immersion_toBase, Category.assoc]
  exact projective_closedImmersion_comp P.immersion
    (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) Y ≫ g)
    P.isClosedImmersion (projectiveSpace_base_projective g hg P.ambientDimension)

end HodgeAtoms
