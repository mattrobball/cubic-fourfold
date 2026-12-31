module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient.labelled.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_carrier_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))

/-- Two degree minus one descended moving coefficients for the same labelled resolution have isomorphic carriers. -/
theorem resolvedMoving_negativeIso {k : Type} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D)
    (N N' : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) D.fixed.stack D.fixed.action).X)
    (hN : IsDescendedMovingCoefficient R (-1) N) (hN' : IsDescendedMovingCoefficient R (-1) N') :
    Nonempty (N.carrier ≅ N'.carrier) := by
  rw [isDescendedMovingCoefficient_iff_labelled] at hN hN'
  obtain ⟨ε, h⟩ := hN
  obtain ⟨ε', h'⟩ := hN'
  obtain ⟨ψ⟩ := exists_carrierIso_of_labelledLinearizations D.inclusion.stack _ _
    D.inclusion.isDM.1 D.inclusion.isDM.2.2 _ _ _ _ ε ε' _ h h'
  obtain ⟨φ, hφ⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso ψ
  obtain ⟨δ⟩ := stackFiniteLocallyFree_dual_carrierIso_of_pullbackIso φ hφ
  exact ⟨stackFiniteLocallyFree_bidualCarrierIso N ≪≫ δ ≪≫
    (stackFiniteLocallyFree_bidualCarrierIso N').symm⟩

end HodgeAtoms
