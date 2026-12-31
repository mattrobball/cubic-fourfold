module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_commute
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_bundle.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.total_chow_group
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

/-- For a bundle realizing the cotangent line at a marked point, powers of its degree-one Chern character act by the corresponding psi powers on total rational Chow groups. -/
theorem qrrCutPsi (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))
    (i : Fin n) (G : StackFiniteLocallyFreeModule M(F,n,β).X)
    (h : QrrFlowGRRCotangentBundle F n β i G)
    (hG : ∀ x t, (G.pullback x).rank t = 1) (e : ℕ) :
    stableMapPsiPowerTotal F n β i e = (qrrFlowGRRCharacterTotal hM(F,n,β) G 1 hG 1) ^ e := by
  classical
  let L := stableMapPsiPowerCotangentModule F n β (hM(F,n,β)).1
    (chosenStableMapMarkedCotangentPresentation F n β (hM(F,n,β)).1) i
  let : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M(F,n,β).X.toSchPseudofunctor) L :=
    stableMapPsiPowerCotangentModule_isInvertible F n β (hM(F,n,β)).1
      (chosenStableMapMarkedCotangentPresentation F n β (hM(F,n,β)).1) i
  obtain ⟨v⟩ := ((QrrFlowGRRCotangentBundle_iff F n β i G).mp h).2
  have hu : Nonempty (stackFiniteLocallyFree_toEtale G ≅ L) := by
    unfold L
    rw [stableMapPsiPowerCotangentModule_def]
    obtain ⟨c, _⟩ := sheafOfModules_restrictScalars_cancel_iso
      (structureSheafComparison M(F,n,β).X).symm (stackFiniteLocallyFree_toEtale G)
    exact ⟨c.symm ≪≫ (SheafOfModules.restrictScalars (structureSheafComparison M(F,n,β).X).inv).mapIso v⟩
  obtain ⟨u⟩ := hu
  let : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stableMapDMRealization F n β).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale G) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} u.symm
  have hSG : qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F n β) G 1 hG 1 =
      chernOperationTotal (stableMapDMRealization F n β)
        (stableMapDMRealization_dm F n β) G 1 hG 1 := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRCharacterTotal_lof, chernOperationTotal_lof, dmStackChernCharacter_one_eq]
  have hpsi : stableMapPsiPowerTotal F n β i e =
      (qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F n β) G 1 hG 1) ^ e := by
    rw [hSG]
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [stableMapPsiPowerTotal_lof, chernOperationTotal_pow_apply]
    congr 1
    exact (LinearMap.congr_fun
      (stableMapPsiPower_eq.{0, 0} F n β (stableMapDMRealization_dm F n β).1 i e m)
        γ).trans
      (LinearMap.congr_fun
        (firstChernChowOperationIter_iso_congr (stableMapDMRealization F n β)
          (stableMapDMRealization_dm F n β) L (stackFiniteLocallyFree_toEtale G) u.symm e m)
        γ)
  exact hpsi

end HodgeAtoms
