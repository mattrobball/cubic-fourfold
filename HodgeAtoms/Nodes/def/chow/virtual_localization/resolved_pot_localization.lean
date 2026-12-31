module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion

import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization_of_inputs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_cone_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.rank_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.resolvedMoving_concentration
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.resolvedMoving_eulerBijective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.resolvedMoving_negativeCoefficient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.resolvedMoving_negativeIso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))

/-- Virtual localization for a resolved moving summand, with the inverse Euler cap acting
on the fixed virtual class before its proper pushforward. It holds for every pair of virtual classes
presented by compatible mixed-space theories. Such presentations need not exist: the mixed-space
theories map to the full cotangent complex, and the truncated arrow need not lift to it. -/
@[blueprint "resolved_pot_localization"]
theorem resolvedPotLocalization {k : Type} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D) :
    let N₀ := (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle
    ∃ (e : LocalizedEquivariantChow D.fixed ≃ₗ[Localization (equivariantChowDenominators.{0} 1)]
        LocalizedEquivariantChow D.fixed)
      (h : IsProperMorphismDMStacks D.fixed.isDM D.ambient.isDM
        (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1)))
          D.fixed.stack D.fixed.action D.ambient.stack D.ambient.action D.equivariantInclusion)),
      e.toLinearMap = localizedRankwiseTopChernCap D.fixed N₀ ∧
      ∃ N₁, IsDescendedMovingCoefficient R (-1) N₁ ∧
        ∀ x y, ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
        D.theory.presentation D.theory.phi D.theory.descent x →
          FixedTruncatedVirtualClass R y →
          LocalizedEquivariantChow.tmul D.ambient 1 x =
            localizedEquivariantChowPushforward D.fixed D.ambient D.equivariantInclusion h
              (e.symm (localizedRankwiseTopChernCap D.fixed N₁ (LocalizedEquivariantChow.tmul D.fixed 1 y))) :=
  (resolvedMoving_negativeCoefficient R).elim fun N hN =>
    resolvedPotLocalization_of_inputs R (resolvedMoving_concentration R)
      (resolvedMoving_eulerBijective R) N hN fun x y hx hy =>
        (localizedConeComparison R x y hx hy).elim fun N' h =>
          (resolvedMoving_negativeIso R N' N h.1 hN).elim fun e =>
            h.2.trans (congrArg (fun f => DFunLike.coe f (LocalizedEquivariantChow.tmul D.fixed 1 y))
              (localizedRankwiseTopChernCap_eq_of_carrierIso D.fixed N' N e))

end HodgeAtoms
