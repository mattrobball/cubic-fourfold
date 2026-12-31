module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import Mathlib.Order.Prod.Lex.Basic
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.absolute_relabel
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.curve_comparison.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.absolute
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.tautological
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.of_curve_equiv
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type

@[expose] public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- Pair each negative Laurent coefficient of the ordinary fundamental
solution with a rational basis vector and compute it as the primary
Hessian of the geometric potential on the finite jet of descendant levels. -/
@[blueprint "ordinary_primary_hessian_columns"]
theorem ordinaryPrimaryHessianColumns (Y : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ))
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c) :
    let X := ComplexPoint Y.over
    let H := OrdinaryCohomologyRing X ℂ
    let D := effectiveNumericalCurveClasses Y.structureMap
    let change : OrdinaryCohomologyRing X ℚ →+ H :=
      DirectSum.map (rationalToComplexCohomology (TopCat.of X))
    let odd (i : I) := decide (degree i % 2 = 1)
    ∃ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor ∧
      ∀ (d : D) (m : I →₀ ℕ) (a b : I) (k : ℕ),
        let J := Fin (k + 1) ×ₗ I
        let parity (j : J) : ZMod 2 := degree j.2
        let primary (i : I) : J := (0, i)
        let index := Finsupp.mapDomain primary m
        let F (u : {v : J →₀ ℕ // ∀ j, parity j = 1 → v j ≤ 1}) :=
          ordinaryRationalDescendantPotentialCoefficient Y (fun j : J => basis j.2)
            (fun j => j.1.val) (fun j => odd j.2)
            (fun j r h => by
              obtain ⟨c, hc⟩ := _homogeneous j.2
              have hr : r = degree j.2 := by
                by_contra hne
                apply h
                rw [hc]
                exact DirectSum.of_eq_of_ne _ _ _ hne
              rw [hr]) d u.val
        let column := genusZeroFundamentalSolution B (fun i => change (basis i)) odd cor
          (change (basis a)) (odd a) d m (k + 1)
        B column (change (basis b)) = if h : ∀ j, parity j = 1 → index j ≤ 1 then
          (-1 : ℂ) ^ k * (((coordinateShift parity (primary a)
            (coordinateShift parity (Fin.last k, b) F)) ⟨index, h⟩ : ℚ) : ℂ)
          else 0 := by
  refine ordinaryPrimaryHessianColumns_of_curve_equiv Y ?_ basis degree _homogeneous
  intro n a b _ β
  let τ := Equiv.swap a b
  let p := Stack.chosenStableMapMarkedCotangentPresentation Y n β (Stack.stableMapDMRealization_dm Y n β).1
  obtain ⟨ρ, hρ, hπ, hσ⟩ := Stack.exists_relabel_tautologicalCurve Y n β τ
  exact Stack.StableMapMarkedCotangentPresentation.relabel_of_slice Y n β τ p ρ hρ hπ hσ

end HodgeAtoms
