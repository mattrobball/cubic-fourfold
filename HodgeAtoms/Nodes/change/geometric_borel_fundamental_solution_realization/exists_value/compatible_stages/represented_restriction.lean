module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.singleton_restriction
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.insertion_restriction
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] Classical.propDecidable in
/-- A comparison for single marked stages in nonnegative capped dimension
suffices for the restriction condition in the represented descendant assembly. -/
theorem representedBorelDescendantAssembly_compatible (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
      IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c)))
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : Fin n → ℕ)
    (single : ∀ (c : representedStableMapNumericalFiber Y d) (s t q : ℕ) (hst : s ≤ t),
      q ≤ 2 * s → (∑ j, (k j : ℤ)) ≤ gwVirtualDimension Y n c.val.2 + s →
      ∀ (A : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
        (A' : FiniteBorelDescendantStage PUnit.{1} n t (2 * t)
          (borelApproximation (ComplexPoint Y.over) t) (borelApproximation PUnit t)),
      IsGeometricStableMapBorelStage Y n c.val.2 s A →
      IsGeometricStableMapBorelStage Y n c.val.2 t A' →
      ∀ x : Fin n → DirectSum ℕ (borelStageFamily (ComplexPoint Y.over) t),
      cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst)
        (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d) (fun _ => True) (by intro z; simp)
          (A'.reindex Subtype.val) x k q) =
        finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d) (fun _ => True) (by intro z; simp)
          (A.reindex Subtype.val) (fun j => ordinaryCohomologyPullback ℂ
            (finiteModelInclusion (ComplexPoint Y.over) s t hst).hom (x j)) k q) :
    (fun {P Q : Prop} (_ : P → Q → _) => Q)
      (representedBorelDescendantAssembly Y n d stages v k
        (stableMapBorelDescendantDegreeBound Y n d (fun i => (v i).support) k)) := by
  intro s t q hst hq
  have hv (r : ℕ) (c : representedStableMapNumericalFiber Y d) :
      (stages r).v c = gwVirtualDimension Y n c.val.2 :=
    ((stages r).reindex_v (fun _ : PUnit => c) PUnit.unit).symm.trans
      ((mark r c).v_eq PUnit.unit)
  refine finiteBorelDescendantCoefficient_restrict_of_singletons _ _ _ _ _ (stages s)
    (stages t) (fun c => (hv t c).trans (hv s c).symm) _ _ _ _ hq ?_
  intro c hc
  rw [hv] at hc
  have h := single c s t q hst hq hc _ _ (mark s c) (mark t c)
    (fun j => borelStageRestriction (ComplexPoint Y.over) t (v j))
  simp only [FiniteBorelDescendantStage.reindex_reindex, borelStageRestriction_compatible] at h
  simp only [← atStageMap_eq_borelStageRestriction, ← atStage_eq_atStageMap] at h
  exact h

end HodgeAtoms
