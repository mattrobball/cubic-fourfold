module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_private.helpers_0
public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Limits/ProjectiveSpace.lean, Apache-2.0

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Limits/ProjectiveSpace.lean, Apache-2.0

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean, Apache-2.0

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Projective/BaseChange.lean, Apache-2.0

-- copied from AxiomMath/Stacks StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean, Apache-2.0
/-- H-projectivity is stable under base change. -/
theorem isProjective_pullback_snd {X S T : Scheme} {f : X ⟶ S} (g : T ⟶ S)
    (hf : IsProjective f) : IsProjective (Limits.pullback.snd f g) := by
  obtain ⟨P⟩ := hf.nonempty_presentation
  let : IsClosedImmersion P.immersion := P.isClosedImmersion
  rw [← P.immersion_toBase]
  exact isProjective_of_closedImmersion_pullback
    ((Limits.pullbackRightPullbackFstIso
        (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S) g P.immersion).inv ≫
      Limits.pullback.snd P.immersion
        (Limits.pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S) g))
    (Limits.pullbackRightPullbackFstIso_inv_snd_snd
      (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S) g P.immersion)

end HodgeAtoms
