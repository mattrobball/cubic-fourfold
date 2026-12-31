module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

/-- The degree-zero correlator with zero cotangent power vanishes on more than two
insertions. -/
theorem cor_class_zero_of_two_lt (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (h : 2 < xs.length) :
    cor 0 0 xs = 0 := by
  classical
  refine LinearMap.ext fun y => ?_
  rw [← List.ofFn_get xs]
  rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn 0 0 xs.length xs.get y]
  have hm : 3 < xs.length + 1 := by omega
  have hFzero : complexDescendantCorrelator Y (xs.length + 1)
      (Fin.snoc (fun _ : Fin xs.length => (0 : ℕ)) (0 : ℕ)) 0 = 0 := by
    symm
    refine (existsUnique_complexDescendantCorrelator Y (xs.length + 1)
      (Fin.snoc (fun _ : Fin xs.length => (0 : ℕ)) (0 : ℕ)) 0).unique ?_ ?_
    · intro x
      rw [zero_apply]
      have hp : (((descendantCorrelators Y (xs.length + 1)
          (Fin.snoc (fun _ : Fin xs.length => (0 : ℕ)) (0 : ℕ))).2 0 x : ℚ) : ℂ) = 0 := by
        have hb : (Fin.snoc (fun _ : Fin xs.length => (0 : ℕ)) (0 : ℕ) :
            Fin (xs.length + 1) → ℕ) = (fun _ => 0) := by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        rw [descendantNumericalCorrelator_zero]
        rw [hb]
        rw [descendantCorrelators_one_cast_eq_primaryCorrelator Y (xs.length + 1) 0 x]
        have hs : ∀ β : AlgebraicTopology.Singular.IntegralSingularHomology 2
            (ComplexPoint Y.over),
            β ∈ ({0} : Finset _) ↔
              β ∈ representedStableMapHomologyClasses Y.over
                (0 : effectiveNumericalCurveClasses Y.structureMap) := by
          intro β
          have hmem : β ∈ (representedStableMapHomologyClasses_finite Y
              (0 : effectiveNumericalCurveClasses Y.structureMap)).toFinset ↔
              β ∈ representedStableMapHomologyClasses Y.over
                (0 : effectiveNumericalCurveClasses Y.structureMap) :=
            Set.Finite.mem_toFinset _
          rw [Finset.mem_singleton, ← hmem, fiber_zero Y, Finset.mem_singleton]
        have hnum : numericalPrimaryCorrelator Y (xs.length + 1) 0
              ((DirectSum.map
                (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))) ∘ x) =
            primaryCorrelator Y (xs.length + 1) 0
              ((DirectSum.map
                (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))) ∘ x) := by
          rw [numericalPrimaryCorrelator_eq_sum Y (xs.length + 1) 0 {0} hs
            ((DirectSum.map
              (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))) ∘ x),
            Finset.sum_singleton]
        rw [← hnum]
        exact (degree_zero_primary_correlators Y
          (TopologicalSpace.dim Y.over.left)).2 (xs.length + 1) hm
          ((DirectSum.map
            (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))) ∘ x)
      exact hp.symm
    · intro x
      exact complexDescendantCorrelator_rational Y (xs.length + 1)
        (Fin.snoc (fun _ : Fin xs.length => (0 : ℕ)) (0 : ℕ)) 0 x
  simp [hFzero]

end HodgeAtoms
