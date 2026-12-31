module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler

import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.restricted_descended_presentation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_product_push
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_piece_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_ratio_transfer
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.finite_weights
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient.degree_zero.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

/-!
# Restriction of a moving resolution to a component of the fixed stack
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance high] TauCeti.Ring.IsNagata.toIsNoetherian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

section

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (t : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.fixed.action.action)
    (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)
    (ha : t ≫ D.equivariantInclusion ≅ a)

variable (desc : D.DescentOn F hF a)

include ha in
/-- The Euler classes of the moving bundles on the whole fixed stack restrict to the moving Euler
correction of a component. -/
theorem MovingBundleResolution.euler_restriction
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (hdesc : D.IsRestrictedDescentOn F hF a desc)
    (proper : IsProperMorphismDMStacks hF D.fixed.isDM (D.mapToFixed F hF t))
    (N₁ : StackFiniteLocallyFreeModule (stackActionQuotient
      Tor(k, 1) D.fixed.stack D.fixed.action).X)
    (hN₁ : IsDescendedMovingCoefficient R (-1) N₁)
    (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, 1)) F F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, 1)) F.val) (𝟙 _) d')
    (y x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1))
    (h : RestrictedMovingEulerCorrection 1 F hF
      (D.complexOn F hF a) desc
      (trivialEquivariantDMStack F hF 1) (trivialActionQuotientProjection Tor(k, 1) F d' hd').left y x) :
    let N₀ := (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle
    let P := localizedEquivariantChowPushforward (trivialEquivariantDMStack F hF 1) D.fixed t proper
    localizedRankwiseTopChernCap D.fixed N₁ (P y) = localizedRankwiseTopChernCap D.fixed N₀ (P x) := by
  classical
  intro N₀ P
  let X := trivialEquivariantDMStack F hF 1
  let π := (trivialActionQuotientProjection Tor(k, 1) F d' hd').left
  refine ((restrictedMovingEulerCorrection_iff ..).mp h).elim
    fun V rest => rest.elim fun hV hr => ?_
  let W := R.moving.bundles
  refine (exists_finset_isZero_moduleWeightSubsheaf hF (V.complex.X (-1))
    (V.locallyFree (-1)) (V.quasicoherent (-1)) (V.lin (-1))).elim
    fun S₁ hS₁ => ?_
  refine (exists_finset_isZero_moduleWeightSubsheaf hF (V.complex.X 0)
    (V.locallyFree 0) (V.quasicoherent 0) (V.lin 0)).elim
    fun S₀ hS₀ => ?_
  refine (exists_finset_isZero_moduleWeightSubsheaf D.inclusion.isDM (W.complex.X (-1))
    (W.locallyFree (-1)) (W.quasicoherent (-1)) (W.lin (-1))).elim
    fun T₁ hT₁ => ?_
  refine (exists_finset_isZero_moduleWeightSubsheaf D.inclusion.isDM (W.complex.X 0)
    (W.locallyFree 0) (W.quasicoherent 0) (W.lin 0)).elim
    fun T₀ hT₀ => ?_
  let S := (S₁ ∪ S₀ ∪ T₁ ∪ T₀).erase 0
  let l := S.toList
  have hn : l.Nodup := S.nodup_toList
  have hz : (0 : Fin 1 →₀ ℤ) ∉ l := fun h => Finset.notMem_erase _ _ (Finset.mem_toList.mp h)
  have hm (χ : Fin 1 →₀ ℤ) (hχ : χ ≠ 0) (h : χ ∉ l) :
      χ ∉ S₁ ∧ χ ∉ S₀ ∧ χ ∉ T₁ ∧ χ ∉ T₀ := by
    have : χ ∉ S₁ ∪ S₀ ∪ T₁ ∪ T₀ := fun hu =>
      h (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hχ, hu⟩))
    simpa only [Finset.mem_union, not_or, and_assoc] using this
  refine (R.exists_restricted_descended_presentation F hF t d' hd' (-1) N₁ hN₁ l hn
    (fun χ hχ h => hT₁ χ (hm χ hχ h).2.2.1)).elim
    fun B₁ rest => rest.elim fun ρ₁ rest => rest.elim fun r₁ rest => rest.elim fun e₁ b₁ => ?_
  refine (R.exists_restricted_descended_presentation F hF t d' hd' 0 N₀
    (isDescendedMovingCoefficient_bundle R (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R))
    l hn (fun χ hχ h => hT₀ χ (hm χ hχ h).2.2.2)).elim
    fun B₀ rest => rest.elim fun ρ₀ rest => rest.elim fun r₀ rest => rest.elim fun e₀ b₀ => ?_
  refine (localizedRankwiseTopChernCap_pushforward_movingWeightBundle X D.fixed t proper N₁
    π l B₁ ρ₁ r₁ e₁.some y).trans (Eq.trans (congrArg P ?_)
      (localizedRankwiseTopChernCap_pushforward_movingWeightBundle X D.fixed t proper N₀
        π l B₀ ρ₀ r₀ e₀.some x).symm)
  refine movingWeightEulerRatio_eq_prod_of_weightPieces 1 F hF V hV π y x hr l hn hz
    (fun χ hχ h => hS₁ χ (hm χ hχ h).1)
    (fun χ hχ h => hS₀ χ (hm χ hχ h).2.1) B₁ B₀ ρ₁ ρ₀ r₁ r₀ ?_
  intro χ hχ
  refine (R.exists_weightPiece_restriction F hF t a ha desc hdesc V
    (Multiplicative.ofAdd χ) (fun h => hχ (Multiplicative.ofAdd.injective h))).elim
    fun C rest => rest.elim fun lo rest => rest.elim fun hi rest => rest.elim fun c q => ?_
  have fl (j : ℤ) : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) (C.X j) := by
    refine (SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))).prop_of_iso (c j).some.symm
      (dmModulePullback_isFiniteLocallyFree _ _ _ _ ?_)
    exact ((splitTorus_moduleWeightProjectors 1 D.inclusion.stack D.inclusion.isDM.1).2.2.2.2.2.1
      _ (W.locallyFree j) (W.quasicoherent j) (W.lin j)).1 _
  exact ⟨C, lo, hi, fl (-1), fl 0,
    ⟨(b₁ χ).some ≪≫ SheafOfModules.dualIso.{1} (c (-1)).some.symm⟩,
    ⟨(b₀ χ).some ≪≫ SheafOfModules.dualIso.{1} (c 0).some.symm⟩, q⟩

end

end HodgeAtoms
