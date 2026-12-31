module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion

import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_complement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.resolvedMoving_mixed_vanishing

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))

/-- The proper pushforward from the fixed locus of the given resolved obstruction theory is surjective on localized equivariant Chow over the original field. -/
theorem resolvedMoving_concentration {k : Type} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) :
    ∀ h : IsProperMorphismDMStacks D.fixed.isDM D.ambient.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1)))
        D.fixed.stack D.fixed.action D.ambient.stack D.ambient.action D.equivariantInclusion),
      Function.Surjective
        (localizedEquivariantChowPushforward D.fixed D.ambient D.equivariantInclusion h) := fun h =>
  localizedChow_surjective_of_mixed_complement D.ambient D.fixed D.equivariantInclusion h
    D.inclusion.closed fun _ => resolvedMoving_mixed_vanishing D

end HodgeAtoms
