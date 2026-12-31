module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.split_torus_comm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.coefficient.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_carrier_exists
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))

/-- The degree minus one term of the moving complex descends with its given labelled linearization to a bundle on the quotient. -/
theorem resolvedMoving_negativeCoefficient {k : Type} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) :
    ∃ N, IsDescendedMovingCoefficient R (-1) N := by
  rw [exists_descendedMovingCoefficient_iff]
  intro F G T t
  exact exists_labelledCarrier_splitTorus D.inclusion.stack _
    (splitTorusOverSpecIso k (ULift (Fin 1)))
    (splitTorusOver_mul_comm (Spec (CommRingCat.of k)) (ULift (Fin 1))) D.inclusion.isDM _
    (R.moving.bundles.locallyFree (-1)) (R.moving.bundles.lin (-1))

end HodgeAtoms
