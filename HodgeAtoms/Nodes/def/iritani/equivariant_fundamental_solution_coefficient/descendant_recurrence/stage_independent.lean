module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.coefficient_eq_of_mixed_unique
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Coefficients on a stage do not depend on the geometric stage chosen. -/
theorem finiteBorelDescendantCoefficient_stage_independent
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (a : Fin n → ℕ)
    (u : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (s : ℕ)
      (A B : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (hA : ∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (A.reindex (fun _ : PUnit.{1} => c)))
      (hB : ∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (B.reindex (fun _ : PUnit.{1} => c))) :
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) A
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (u j)) a =
        finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) B
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (u j)) a := by
    rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex,
      finiteBorelDescendantCoefficient_eq_sum_singleton_reindex]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc := isGeometricStableMapBorelStage_coefficient_eq_of_mixed_virtualClass_unique
      Y n c.val.2 s (A.reindex (fun _ : PUnit.{1} => c)) (B.reindex (fun _ : PUnit.{1} => c))
      (hA c) (hB c) (mixedStableMapVirtualClass_unique Y n s c.val.2) d
      (fun j => borelStageRestriction (ComplexPoint Y.over) s (u j)) a
    simpa only [FiniteBorelDescendantStage.reindex_reindex] using hc
end HodgeAtoms
