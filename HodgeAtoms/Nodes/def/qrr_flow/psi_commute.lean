module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Psi powers may be reordered on the total Chow group before relabeling the markings. -/
theorem stableMapPsiPowerTotal_commute
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (i j : Fin n) (e f : ℕ) :
    Commute (stableMapPsiPowerTotal F n β i e) (stableMapPsiPowerTotal F n β j f) := by
  classical
  let M := stableMapDMRealization F n β
  let hM := stableMapDMRealization_dm F n β
  have present (a : Fin n) (b : ℕ) :
      ∃ (G : StackFiniteLocallyFreeModule M.X)
        (hG : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (G.pullback x).rank t = 1),
        stableMapPsiPowerTotal F n β a b = (chernOperationTotal M hM G 1 hG 1) ^ b := by
    let L := stableMapPsiPowerCotangentModule F n β hM.1
      (chosenStableMapMarkedCotangentPresentation F n β hM.1) a
    let : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf M.X.toSchPseudofunctor) L :=
      stableMapPsiPowerCotangentModule_isInvertible F n β hM.1
        (chosenStableMapMarkedCotangentPresentation F n β hM.1) a
    obtain ⟨G, hG, ⟨u⟩⟩ := stackFiniteLocallyFree_ofEtale_rank_one hM.1 L
    let : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf M.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale G) :=
      TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} u.symm
    refine ⟨G, hG, ?_⟩
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [stableMapPsiPowerTotal_lof, chernOperationTotal_pow_apply M hM G hG b m γ]
    congr 1
    exact (LinearMap.congr_fun (stableMapPsiPower_eq.{0, 0} F n β hM.1 a b m) γ).trans
      (LinearMap.congr_fun (firstChernChowOperationIter_iso_congr M hM L
        (stackFiniteLocallyFree_toEtale G) u.symm b m) γ)
  obtain ⟨G, hG, hi⟩ := present i e
  obtain ⟨H, hH, hj⟩ := present j f
  rw [hi, hj]
  exact ((chernOperationTotal_commute M hM G H 1 1 hG hH 1 1).pow_left e).pow_right f

end HodgeAtoms.Stack
