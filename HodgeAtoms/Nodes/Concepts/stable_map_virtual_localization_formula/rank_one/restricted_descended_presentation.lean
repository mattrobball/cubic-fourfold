module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.nonzero_weight_splitting
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.pullback_weight_sum
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.pullback_weight_realization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient.labelled.api
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
/-!
# Restriction of a descended moving bundle to a connected stack with trivial action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

attribute [local instance high] TauCeti.Ring.IsNagata.toIsNoetherian

/-- Restrict a descended term to a connected component, keeping the prescribed list
of weights and identifying the dual coefficient modules on the small étale site. -/
theorem MovingBundleResolution.exists_restricted_descended_presentation
    {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (t : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.fixed.action.action)
    (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, 1)) F F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, 1)) F.val) (𝟙 _) d')
    (j : ℤ) (N : StackFiniteLocallyFreeModule (stackActionQuotient
      Tor(k, 1) D.fixed.stack D.fixed.action).X)
    (hN : IsDescendedMovingCoefficient R j N)
    (l : List (Fin 1 →₀ ℤ)) (hn : l.Nodup)
    (hc : ∀ χ, χ ≠ 0 → χ ∉ l → Limits.IsZero
      (moduleWeightSubsheaf 1 D.inclusion.stack D.inclusion.isDM.1
        (R.moving.bundles.complex.X j) (R.moving.bundles.quasicoherent j)
        (R.moving.bundles.lin j) (Multiplicative.ofAdd χ))) :
    ∃ (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
      (ρ : (Fin 1 →₀ ℤ) → ℕ),
      (∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = ρ χ) ∧
      Nonempty ((stackFiniteLocallyFree_pullback
        (equivariantQuotientMap (trivialEquivariantDMStack F hF 1) D.fixed t) N).carrier ≅
          (movingWeightBundle (trivialEquivariantDMStack F hF 1)
            (trivialActionQuotientProjection Tor(k, 1) F d' hd').left l (fun χ => B χ.val)).carrier) ∧
      ∀ χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
        (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B χ)) ≅
        ((dmModulePullback (D.mapToFixed F hF t).left D.inclusion.isDM.1 hF.1).obj
          (moduleWeightSubsheaf 1 D.inclusion.stack D.inclusion.isDM.1
            (R.moving.bundles.complex.X j) (R.moving.bundles.quasicoherent j)
            (R.moving.bundles.lin j) (Multiplicative.ofAdd χ))).dual) := by
  classical
  refine ((isDescendedMovingCoefficient_iff_labelled R j N).mp hN).elim fun eps h => ?_
  refine (torsorQuotientCoconeDescent (𝟙 Tor(k, 1)) D.inclusion.stack D.inclusion.stack
    (trivialCoherentAction (yonedaGrp.obj Tor(k, 1)) D.inclusion.stack.val) (𝟙 _)).elim fun u hu => ?_
  refine (exists_nonzero_weight_splitting D.inclusion.stack D.inclusion.isDM
    (R.moving.bundles.complex.X j) (R.moving.bundles.locallyFree j)
    (R.moving.bundles.quasicoherent j) (R.moving.bundles.lin j) (R.moving.noZeroWeight j)
    (stackFiniteLocallyFree_dual N) eps h u hu l hn hc).elim fun E hh => hh.elim fun hE e => ?_
  let B := fun χ => stackFiniteLocallyFree_pullback (Z := (OnBase F).X)
    (Y := (OnBase D.inclusion.stack).X) (D.mapToFixed F hF t).left (stackFiniteLocallyFree_dual (E χ))
  choose ρ hρ using fun χ => stackFiniteLocallyFree_const_rank_of_connectedSpace (B χ)
  refine ⟨B, ρ, hρ, ?_, ?_⟩
  · exact pullback_dual_weight_sum F D.inclusion.stack hF D.inclusion.isDM t hd' hu N E l e.some
  · exact fun χ => pullback_dual_weight_realization (X := (OnBase F).X)
      (Y := (OnBase D.inclusion.stack).X) (D.mapToFixed F hF t).left D.inclusion.isDM.1 hF.1
      (E χ) _ (hE χ).some

end HodgeAtoms
