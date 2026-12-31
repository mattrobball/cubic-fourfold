module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.scheme_stack_restriction

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Pulling `O(1)` on `P^(n+1)` back along Oka's hyperplane identifies the underlying stack
module with `O(1)` on `P^n`. -/
theorem stackProjSpaceO1_hyperplane_pullback_carrier_iso
    {K : Type} [Field K] (n : ℕ) :
    Nonempty ((stackFiniteLocallyFree_pullback
        (schemeStackMap (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
        (stackProjSpaceO1 K (n + 1))).carrier ≅
      (stackProjSpaceO1 K n).carrier) := by
  rw [stackProjSpaceO1_eq_ofSchemeMaps, stackProjSpaceO1_eq_ofSchemeMaps]
  exact schemeStackMap_ofSchemeMaps_carrier_iso (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)
    (projSpaceO1FLF K (n + 1)) (projSpaceO1FLF K n)
    (projSpaceO1FLF_hyperplane_pullback_iso n)
    (projStackStructureMaps K (n + 1)) (projStackStructureMaps_natural K (n + 1))
    (projStackStructureMaps K n) (projStackStructureMaps_natural K n)
    (projStackStructureMaps_apply K (n + 1)) (projStackStructureMaps_apply K n)

end HodgeAtoms.Stack
