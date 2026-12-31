module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.top_class_proportional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- If the top rational cohomology is one dimensional, a class of integral `c` is `c` times the
cohomological class of any closed point. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_proportional"]
theorem closedPoint_class_proportional (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension N Y.hom] [ConnectedSpace Y.left] [DecidableEq Y.left]
    (hfin : Module.finrank ℚ ((TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * N)) = 1)
    (u : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * N)) (c : ℚ)
    (hu : rationalIntegration N Y
      (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ
        (TopCat.of (ComplexPoint Y)) k) (2 * N)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) (2 * N)).inv u)) = c)
    (x : Y.left) (hx : IsClosed ({x} : Set Y.left)) :
    ∃ cx : ↥(TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.left 0),
      (cx : AlgebraicCycle Y.left ℤ) = Function.locallyFinsuppWithin.single x 1 ∧
      let pt : (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * N) :=
        projectiveCohomologicalClass Y N 0
          (TensorProduct.tmul ℤ (1 : ℚ) (TauCeti.AlgebraicGeometry.Chow.cycleClass cx))
      u = c • pt := by
  obtain ⟨cx, hcx, hpt⟩ := closedPoint_rationalIntegration_eq_one N Y x hx
  let φ := (rationalIntegration N Y).comp
    ((DirectSum.lof ℚ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℚ
      (TopCat.of (ComplexPoint Y)) k) (2 * N)).comp
      (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) (2 * N)).inv.hom)
  exact ⟨cx, hcx, eq_smul_of_finrank_eq_one hfin φ u _ c hu hpt⟩

end HodgeAtoms
