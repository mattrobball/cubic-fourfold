module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.virtual_borel_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero

import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

theorem geometricBorelDescendantIntegral_component_of_le
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ)
    (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
      IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c)))
    (compat : (fun {P Q : Prop} (_ : P → Q → _) => Q)
      (representedBorelDescendantAssembly Y n d stages ins a
        (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a)))
    (r s : ℕ) (hrs : r ≤ s) :
    (geometricBorelDescendantIntegral Y n d ins a stages mark compat) r =
      borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} r s hrs
        ((HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit s)).inv r).hom
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (ins j)) a) r)) := by
  let insertionAt : ∀ s, DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) j)) →ₗ[ℂ]
      DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) :=
    fun s => DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
      fun j => (DirectSum.lof ℂ ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) j).comp
        (if h : s ≤ j then
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
        else
          let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
          (LinearEquiv.ofBijective
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
            (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj (by omega))).symm.toLinearMap)
  have hat (s : ℕ) : (fun j => insertionAt s (ins j)) =
      (fun j => borelStageRestriction (ComplexPoint Y.over) s (ins j)) := by
    funext j
    exact congrArg (fun f => f (ins j))
      ((atStage_eq_atStageMap (ComplexPoint Y.over) s).trans
        (atStageMap_eq_borelStageRestriction (ComplexPoint Y.over) s))
  have h := compat r s r hrs (by omega)
  change cohomologyMap ℂ r (finiteModelInclusion PUnit r s hrs)
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => insertionAt s (ins j)) a r) =
    finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
      (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
      (mem_representedStableMapNumericalFiber Y d) (stages r)
      (fun j => insertionAt r (ins j)) a r at h
  rw [hat s, hat r] at h
  rw [geometricBorelDescendantIntegral_component, ← h,
    bettiHcComparison_inv_cohomologyMap_finiteModelInclusion]

theorem finiteBorelDescendantCoefficient_zero_reindex
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n s : ℕ)
    (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y 0) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ c : representedStableMapNumericalFiber Y 0,
      IsGeometricStableMapBorelStage Y n c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c))) :
    ∃ st : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s),
      IsGeometricStableMapBorelStage Y n 0 s st ∧
      ∀ (v : Fin n → DirectSum ℕ (borelStageFamily (ComplexPoint Y.over) s)) (a : Fin n → ℕ),
        finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y 0) stage v a =
        finiteBorelDescendantCoefficient (0 : effectiveNumericalCurveClasses Y.structureMap)
          (Finset.univ : Finset PUnit.{1}) (fun _ => 0) (fun _ => True) (by intro z; simp)
          (st.reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => PUnit.unit)) v a := by
  classical
  have hz : (0, 0) ∈ representedStableMapNumericalFiber Y 0 := by
    refine (mem_representedStableMapNumericalFiber Y 0 _).mpr ⟨?_, rfl⟩
    apply (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite Y 0)).mp
    rw [fiber_zero]
    exact Finset.mem_singleton_self _
  let c : representedStableMapNumericalFiber Y 0 := ⟨(0, 0), hz⟩
  refine ⟨stage.reindex (fun _ : PUnit.{1} => c), mark c, fun v a => ?_⟩
  rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex,
    Finset.sum_eq_single_of_mem c (Finset.mem_univ c)
      (fun b _ hb => (hb (Subtype.ext (representedStableMapNumericalFiber_zero Y b))).elim)]
  rfl

end HodgeAtoms
