module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open AlgebraicTopology.Singular
open scoped DirectSum Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The total pairing of the evaluation cycle computes the descendant
correlator, including in negative virtual cycle dimensions. -/
theorem trrCyclePairing_descendant
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).1
    letI : IsLocallyNoetherian (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).2.1
    letI : IsProjective (schemePower Y.over n).hom :=
      (schemePower_projective_integral Y n).2.2.1
    letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral Y n).2.2.2.1
    (descendantCorrelators Y n b).1 β α =
      totalMixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n)))
        (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α)
        (projectiveCycleClassTotal (schemePower Y.over n) _ (descendantEvaluationCycle Y n β b)) := by
  let X := schemePower Y.over n
  let T := TopCat.of (ComplexPoint X)
  let : AlgebraicGeometry.IsIntegral X.left := (schemePower_projective_integral Y n).1
  let : IsLocallyNoetherian X.left := (schemePower_projective_integral Y n).2.1
  let : IsProjective X.hom := (schemePower_projective_integral Y n).2.2.1
  let : LocallyOfFiniteType (X.left ↘ Spec (.of ℂ)) :=
    (schemePower_projective_integral Y n).2.2.2.1
  let k := descendantCycleDim Y n b β
  let z : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left k) :=
    descendantEvaluationCycle Y n β b
  let c := externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α
  change _ = totalMixedKroneckerPairing ℚ T c (projectiveCycleClassTotal X k z)
  have hk : ∃ d, k = d := ⟨_, rfl⟩
  obtain ⟨d, h⟩ := hk
  cases d with
  | negSucc j =>
    have he (d : ℤ) (hd : d = Int.negSucc j) (w) :
        projectiveCycleClassTotal X d w = 0 := by
      subst d
      exact (projectiveCycleClassTotal_apply X).2 j w
    rw [descendantCorrelators_one_apply_neg Y n b β α (show k < 0 by omega), he k h z, map_zero]
  | ofNat j =>
    rw [descendantCorrelators_one_apply_ofNat Y n b β α j h]
    have he (d : ℤ) (hd : d = Int.ofNat j)
        (w : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left d)) :
        projectiveCycleClassTotal X d w =
          DirectSum.lof ℚ ℕ (fun r => ↥(Homology ℚ T r)) (2 * j)
            (by simpa only [hd] using projectiveCycleClass X d w) := by
      subst d
      exact (projectiveCycleClassTotal_apply X).1 j w
    have he' : projectiveCycleClassTotal X k z =
        DirectSum.lof ℚ ℕ (fun r => ↥(Homology ℚ T r)) (2 * j) (descendantCycleClass Y n b β j h) :=
      he k h z
    rw [he', totalMixedKroneckerPairing_lof_snd]

end HodgeAtoms
