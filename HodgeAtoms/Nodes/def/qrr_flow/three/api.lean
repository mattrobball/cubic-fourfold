module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_three_marked_cotangent_trivial
import Mathlib.Algebra.BigOperators.Ring.List

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- A positive descendant or a missing twist coefficient kills the three-point cycle. -/
theorem qrrFlowThreeCycle_zero (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (k : Fin 3 → ℕ) (j r : ℕ)
    (h : k ≠ 0 ∨ (qrrFlowTwistingOperationTotal 3 0 W hW V j).coeff r = 0) :
    qrrFlowTwistedEvaluationCyclePart F W hW V 3 0 k j r = 0 := by
  classical
  unfold qrrFlowTwistedEvaluationCyclePart
  dsimp only
  rcases h with hk | hr
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    change k i ≠ 0 at hi
    have hz : stableMapPsiPowerTotal F 3 0 i (k i) = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [he]
      apply DirectSum.linearMap_ext
      intro m
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply, stableMapPsiPowerTotal_lof, stableMapPsiPower_eq.{0, 0} F 3 0
        (stableMapDMRealization_properties.{0} F 3 0).2.2.2.1,
        @firstChernChowOperationIter_succ ℂ _ _ _ _
          (stableMapPsiPowerCotangentModule_isInvertible F 3 0
            (stableMapDMRealization_properties.{0} F 3 0).2.2.2.1
            (chosenStableMapMarkedCotangentPresentation F 3 0
              (stableMapDMRealization_properties.{0} F 3 0).2.2.2.1) i) e m (by omega),
        degreeZero_threePoint_firstChern_eq_zero]
      have castZero {a b : ℤ} (h : a = b) :
          cast (congrArg (rationalChowGroup (stableMapDMRealization F 3 0).X) h)
            (0 : rationalChowGroup (stableMapDMRealization F 3 0).X a) = 0 := by
        cases h
        rfl
      rw [castZero (a := m - (e : ℤ) - 1) (b := m - ((e + 1 : ℕ) : ℤ)) (by omega), map_zero]
      rfl
    have hp : ((List.finRange 3).map fun i => stableMapPsiPowerTotal F 3 0 i (k i)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i, hz⟩)
    simp only [hp, LinearMap.zero_apply, map_zero]
  · simp only [qrrFlowTwistingOperation, hr, ZeroMemClass.coe_zero, LinearMap.zero_comp,
      LinearMap.comp_zero, LinearMap.zero_apply, map_zero]

end HodgeAtoms
