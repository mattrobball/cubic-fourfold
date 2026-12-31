module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.coefficient_eq_of_mixed_unique
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The geometric descendant integral does not depend on the chosen stages. -/
theorem geometricBorelDescendantIntegral_independent
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ) (st₁ st₂ mk₁ mk₂ c₁ c₂) :
    geometricBorelDescendantIntegral Y n d v a st₁ mk₁ c₁ =
      geometricBorelDescendantIntegral Y n d v a st₂ mk₂ c₂ := by
  have compare (u : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (s : ℕ)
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
  apply DirectSum.ext
  intro r
  rw [geometricBorelDescendantIntegral_component Y n d v a st₁ mk₁ c₁ r,
    geometricBorelDescendantIntegral_component Y n d v a st₂ mk₂ c₂ r,
    compare v r (st₁ r) (st₂ r) (mk₁ r) (mk₂ r)]

end HodgeAtoms
