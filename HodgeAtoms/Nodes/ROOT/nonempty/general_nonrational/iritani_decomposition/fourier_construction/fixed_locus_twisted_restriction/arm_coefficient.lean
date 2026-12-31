module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
/-- Pulling back the evaluation pairing and currying gives the transpose
of the comparison map for duals. -/
theorem bigJFixed_arm_transpose {X T : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hT : IsDeligneMumford T)
    (F : StackInGroupoids.Hom X T) (K : D[T]) :
    letI := derivedSheafMonoidalClosedData Ret[X]
    pullbackToDual hX hT F K =
      TauCeti.doubleDualMap ((dmStackDerivedPullback F hT hX).obj K) ≫
        complexDualMap (dualPullback hT hX F K) := by
  let _ := derivedSheafMonoidalClosedData Ret[X]
  let _ := derivedSheafMonoidalClosedData Ret[T]
  let _ : (dmStackDerivedPullback F hT hX).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism F hT hX)
  rw [pullbackToDual_eq,dualPullback_eq]
  exact (pullbackToDualMap_eq_map_doubleDualMap (dmStackDerivedPullback F hT hX) K).trans
    (Functor.map_doubleDualMap_comp_ihomComparison_app _ _)

end HodgeAtoms.Stack
