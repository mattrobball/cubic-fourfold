module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.point_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.point_homology_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.poincare_integral
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- On a smooth connected projective complex variety of dimension `N`, the cohomological class of
a closed point has rational integral one. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral"]
theorem closedPoint_rationalIntegration_eq_one (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension N Y.hom] [ConnectedSpace Y.left] [DecidableEq Y.left]
    (x : Y.left) (hx : IsClosed ({x} : Set Y.left)) :
    ∃ cx : ↥(TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.left 0),
      (cx : AlgebraicCycle Y.left ℤ) = Function.locallyFinsuppWithin.single x 1 ∧
      let T := TopCat.of (ComplexPoint Y)
      let pt : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * N) :=
        projectiveCohomologicalClass Y N 0
          (TensorProduct.tmul ℤ (1 : ℚ) (TauCeti.AlgebraicGeometry.Chow.cycleClass cx))
      rationalIntegration N Y
        (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) (2 * N)
          ((cochainModelComparison ℚ T (2 * N)).inv pt)) = 1 := by
  obtain ⟨cx, hcxClassical⟩ := closedPointCycle_exists Y.left x hx
  have hcx : (cx : AlgebraicCycle Y.left ℤ) = Function.locallyFinsuppWithin.single x 1 := by
    rw [hcxClassical]
    congr 1
    exact Subsingleton.elim _ _
  refine ⟨cx, hcx, ?_⟩
  have h1 := closedPointHomology_augmentation_eq_one N Y x hx cx hcx
  have h2 := cohomologicalIntegral_eq_homologyAugmentation N Y
    (TensorProduct.tmul ℤ (1 : ℚ) (TauCeti.AlgebraicGeometry.Chow.cycleClass cx))
  exact h2.trans h1

end HodgeAtoms
