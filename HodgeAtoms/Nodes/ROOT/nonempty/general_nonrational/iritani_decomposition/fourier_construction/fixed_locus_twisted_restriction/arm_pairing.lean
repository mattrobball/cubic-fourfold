module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_coefficient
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

/-- Pulling back the transposed evaluation through another map gives
the transpose of the two consecutive dual comparisons. -/
theorem bigJFixed_arm_pairing {X Y T : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (p : StackInGroupoids.Hom Y X) (F : StackInGroupoids.Hom X T) (K : D[T]) :
    letI := derivedSheafMonoidalClosedData Ret[Y]
    let L := dmStackDerivedPullback F hT hX
    let P := dmStackDerivedPullback p hX hY
    P.map (pullbackToDual hX hT F K) ≫ dualPullback hX hY p (L.obj (complexDual K)) =
      TauCeti.doubleDualMap (P.obj (L.obj K)) ≫
        complexDualMap (P.map (dualPullback hT hX F K) ≫ dualPullback hX hY p (L.obj K)) := by
  let _ := derivedSheafMonoidalClosedData Ret[X]
  let _ := derivedSheafMonoidalClosedData Ret[Y]
  let _ : (dmStackDerivedPullback p hX hY).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism p hX hY)
  intro L P
  have nat : P.map (TauCeti.doubleDualMap (L.obj K)) ≫ dualPullback hX hY p (complexDual (L.obj K)) =
      TauCeti.doubleDualMap (P.obj (L.obj K)) ≫ complexDualMap (dualPullback hX hY p (L.obj K)) := by
    rw [dualPullback_eq,dualPullback_eq]
    exact Functor.map_doubleDualMap_comp_ihomComparison_app (dmStackDerivedPullback p hX hY) (L.obj K)
  rw [bigJFixed_arm_transpose hX hT F K,Functor.map_comp,Category.assoc,
    dualPullback_naturality hX hY p (dualPullback hT hX F K),← Category.assoc,nat,
    complexDualMap_comp,Category.assoc]

end HodgeAtoms.Stack
