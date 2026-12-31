module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_dual_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Module.Rat

public section
open CategoryTheory AlgebraicGeometry
open scoped DirectSum Manifold ContDiff
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- A homogeneous rational basis for recursion and its complexification with compatible left dual. -/
theorem exists_rational_homogeneous_poincare_basis
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r => ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration (TopologicalSpace.dim Y.over.left) Y.over).comp
        (DirectSum.congrLinearEquiv eQ).toLinearMap
    let change := DirectSum.map (rationalToComplexCohomology TY)
    ∃ (N : ℕ) (T : Module.Basis (Fin N) ℚ (⨁ r : ℕ, H r))
      (deg : Fin N → ℕ) (v : Fin N → ⨁ r : ℕ, H r)
      (u : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
      (∀ i, ∃ x : H (deg i), T i = DirectSum.of H (deg i) x) ∧
      (∀ i j, integral (v i * T j) = if i = j then 1 else 0) ∧
      (∀ i, u i = change (T i)) ∧
      (∀ i, B.symm (u.coord i) = change (v i)) := by
  classical
  intro TY H eQ integral change
  let HC : ℕ → Type := fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let D := TopologicalSpace.dim Y.over.left
  haveI : Smooth Y.over.hom := SmoothOfRelativeDimension.smooth D Y.over.hom
  haveI := TwistInvariance.finiteDimensional_totalBetti Y.over
  let cmp := DirectSum.congrLinearEquiv eQ
  haveI : FiniteDimensional ℚ (⨁ r : ℕ, H r) :=
    FiniteDimensional.of_injective cmp.toLinearMap cmp.injective
  let b := fun r => Module.Free.chooseBasis ℚ (H r)
  let I := Σ r, Module.Free.ChooseBasisIndex ℚ (H r)
  let t : Module.Basis I ℚ (⨁ r : ℕ, H r) := DFinsupp.basis b
  haveI : Finite I := Module.Finite.finite_basis t
  letI := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let T := t.reindex e
  let deg := fun i => (e.symm i).1
  have hT : ∀ i, ∃ x : H (deg i), T i = DirectSum.of H (deg i) x := by
    intro i
    refine ⟨b _ (e.symm i).2, ?_⟩
    unfold T t
    rw [Module.Basis.reindex_apply, DFinsupp.basis_apply]
    exact (DirectSum.single_eq_lof ℚ _ _).trans (DirectSum.lof_eq_of ℚ ℕ H _ _)
  have htop := topological_duality D Y.over
  have hinst := htop.1.1
  haveI : CompactSpace (ComplexPoint Y.over) := hinst.1
  haveI : T2Space (ComplexPoint Y.over) := hinst.2.2.1
  haveI : IsManifold 𝓘(ℂ, Fin D → ℂ) ω (ComplexPoint Y.over) := hinst.2.2.2.2
  letI : ChartedSpace (Fin (2 * D) → ℝ) (ComplexPoint Y.over) :=
    complexChartRealCharts D (ComplexPoint Y.over)
  let S := Submodule.span ℂ (Set.range fun i => change (T i))
  have hr : ∀ x, change x ∈ S := by
    intro x
    rw [← T.sum_repr x, map_sum]
    apply S.sum_mem
    intro i _
    have hsmul : change (T.repr x i • T i) = (T.repr x i : ℂ) • change (T i) :=
      map_ratCast_smul change ℚ ℂ (T.repr x i) (T i)
    rw [hsmul]
    exact S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have hs : S = ⊤ := by
    apply top_unique
    intro x hxTop
    clear hxTop
    induction x using DirectSum.induction_on with
    | zero => exact S.zero_mem
    | add x y hx hy => exact S.add_mem hx hy
    | of r y =>
      have hy : y ∈ Submodule.span ℂ (Set.range (rationalToComplexCohomology TY r)) := by
        rw [compactManifold_rationalToComplex_span_eq_top (2 * D) (ComplexPoint Y.over) r]
        exact Submodule.mem_top
      rw [← DirectSum.lof_eq_of ℂ ℕ HC]
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, rfl⟩ := hz
        rw [DirectSum.lof_eq_of, ← DirectSum.map_of]
        exact hr _
      | zero => rw [map_zero]; exact S.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
      | smul a x _ hx => rw [map_smul]; exact S.smul_mem a hx
  have hc : Function.Injective change :=
    (DirectSum.map_injective _).mpr (Stack.rationalToComplexCohomology_injective' TY)
  let A := (LinearMap.mul ℚ (⨁ r : ℕ, H r)).compr₂ integral
  obtain ⟨u,v,hu,hv,hd⟩ := bulkTRR_dual_extension T change hc hs A B
    (ordinaryPairing_eq_rationalIntegration Y B cor hIn)
  exact ⟨_,T,deg,v,u,hT,hv,hu,hd⟩

end HodgeAtoms
