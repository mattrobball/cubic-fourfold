module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- The rational homology cycle class of the descendant evaluation cycle is the projective
cycle class of that evaluation cycle, written with the degree equality unfolded. -/
theorem descendantCycleClass_eq_projectiveCycleClass
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (k : ℕ) (h : descendantCycleDim Y n b β = Int.ofNat k) :
    descendantCycleClass Y n b β k h =
      (by
        let Yn := schemePower Y.over n
        let hP := schemePower_projective_integral Y n
        let hS := stableMapDMRealization_properties.{0} Y n β
        letI : AlgebraicGeometry.IsIntegral Yn.left := hP.1
        letI : IsLocallyNoetherian Yn.left := hP.2.1
        letI : IsProjective Yn.hom := hP.2.2.1
        letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
        letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hP.2.2.2.1
        exact projectiveCycleClass Yn (k : ℤ)
          (LinearMap.lTensor ℚ (@exists_addEquiv_chowGroup_schemeStack ℂ _ Yn.left
            ⟨Yn.hom⟩ hP.2.2.2.1 hP.2.1 (k : ℤ)).choose.toAddMonoidHom.toIntLinearMap
            (chowProperPushforward ℂ (k : ℤ)
              ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
              (@schemeStackOver_dm_ft _ Yn hP.2.2.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2)
              (evaluationProductMorphism Y n β)
              (properDMStack_hom_isProper _ _ hS.2.2.2.2.2 (evaluationProductMorphism Y n β))
              (descendantPsiCapClass Y n β b (k : ℤ))))) := by
  let Yn := schemePower Y.over n
  let hP := schemePower_projective_integral Y n
  let hS := stableMapDMRealization_properties.{0} Y n β
  letI : AlgebraicGeometry.IsIntegral Yn.left := hP.1
  letI : IsLocallyNoetherian Yn.left := hP.2.1
  letI : IsProjective Yn.hom := hP.2.2.1
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hP.2.2.2.1
  let cycle (m : ℤ) := LinearMap.lTensor ℚ
    (@exists_addEquiv_chowGroup_schemeStack ℂ _ Yn.left
      ⟨Yn.hom⟩ hP.2.2.2.1 hP.2.1 m).choose.toAddMonoidHom.toIntLinearMap
      (chowProperPushforward ℂ m
        ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
        (@schemeStackOver_dm_ft _ Yn hP.2.2.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2)
        (evaluationProductMorphism Y n β)
        (properDMStack_hom_isProper _ _ hS.2.2.2.2.2 (evaluationProductMorphism Y n β))
        (descendantPsiCapClass Y n β b m))
  have transport : ∀ (m : ℤ) (hm : m = Int.ofNat k),
      (show AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint Yn)) (2 * k)
        from by simpa only [hm] using projectiveCycleClass Yn m (cycle m)) =
        projectiveCycleClass Yn (k : ℤ) (cycle k) := by
    intro m hm
    subst m
    rfl
  unfold descendantCycleClass
  dsimp only
  rw [descendantEvaluationCycle_eq]
  exact transport _ h

end HodgeAtoms
