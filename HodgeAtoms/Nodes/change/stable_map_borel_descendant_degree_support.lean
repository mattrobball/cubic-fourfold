module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly
public import HodgeAtoms.Nodes.change.stable_map_borel_descendant_degree_bound
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.change.stable_map_borel_descendant_degree_bound.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Data.DFinsupp.Multiset
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.Topology.Order.ScottTopology
import Mathlib.Topology.Order.Separable
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Topology.Algebra.ConstMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "H(" Y "," q ")" => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) Y q : Type)

/-- Each one-class term has the virtual-dimension grading. Consequently the
entire numerical coefficient satisfies the explicit bound at every stable stage. -/
@[blueprint "stable_map_borel_descendant_degree_support"]
theorem stableMapBorelDescendantDegreeSupport
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (insertions : Fin n → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) j)))
    (a : Fin n → ℕ) :
    let bound := stableMapBorelDescendantDegreeBound Y n d (fun i => (insertions i).support) a
    ∀ stages, let value := representedBorelDescendantAssembly Y n d stages insertions a bound
      (∀ s c, IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit => c))) →
      (fun {P Q : Prop} (_ : P → Q → _) => P) value ∧
      ∀ (s : ℕ) c (degrees : Fin n → ℕ)
        (u : ∀ i : Fin n, H(borelApproximation (ComplexPoint Y.over) s,degrees i)),
        let C : Finset PUnit.{1} := Finset.univ
        let stage := (stages s).reindex (fun _ : C => c)
        let term := finiteBorelDescendantCoefficient d C (fun _ => d) (fun _ => True)
          (by intro x; simp [C]) stage (fun i => DirectSum.of _ (degrees i) (u i)) a
        ∀ j : ℕ, (j : ℤ) ≠ (∑ i : Fin n, ((degrees i : ℤ) + 2 * a i)) -
          2 * gwVirtualDimension Y n c.val.2 → term j = 0 := by
  intro bound stages value mark
  have hv : ∀ s (c : representedStableMapNumericalFiber Y d),
      (stages s).v c = gwVirtualDimension Y n c.val.2 := fun s c =>
    ((stages s).reindex_v (fun _ : PUnit => c) PUnit.unit).symm.trans
      ((mark s c).v_eq PUnit.unit)
  refine ⟨?_, ?_⟩
  · intro s q _ hb
    refine finiteBorelDescendantCoefficient_component_eq_zero _ _ _ _ _ _ _ _ _ fun c e he => ?_
    have he' : ∀ i, e i ∈ (insertions i).support := fun i =>
      DFinsupp.mem_support_iff.mpr fun h =>
        he i ((directSum_toModule_lof_comp_apply _ _ _).trans ((congrArg _ h).trans (map_zero _)))
    have hc := (mem_representedStableMapNumericalFiber Y d c.val).mp c.property
    have hle := le_stableMapBorelDescendantDegreeBound Y n d (fun i => (insertions i).support) a
      c.val.2 ((congrArg (fun t => c.val.2 ∈ representedStableMapHomologyClasses Y.over t) hc.2).mp hc.1) e he'
    have hb' : (bound : ℤ) < q := Int.ofNat_lt.mpr hb
    rw [hv s c]
    push_cast
    intro h
    linarith
  · intro s c degrees u C stage term j hj
    refine finiteBorelDescendantCoefficient_component_eq_zero _ _ _ _ _ _ _ _ _ fun x e he => ?_
    have he' : e = degrees := funext fun i => by
      by_contra h
      exact he i (DirectSum.of_eq_of_ne _ _ _ h)
    rw [he', FiniteBorelDescendantStage.reindex_v, hv s c]
    push_cast
    intro h
    apply hj
    linarith

end HodgeAtoms
