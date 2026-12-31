module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

theorem rationalIntegration_degreeComponent (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left]
    (α : Cohomology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N)) :
    rationalIntegration N Y
      (DirectSum.of (β := fun k => Cohomology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) k)
        (2 * N) α) =
        cohomologyEquivDualHomology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N) α
          (rationalFundamentalClass N Y) := by
  have hcomponent :
      DirectSum.component ℚ ℕ
        (fun k => Cohomology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) k) (2 * N)
        (DirectSum.of (β := fun k => Cohomology ℚ
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) k) (2 * N) α) = α := by
    change (DirectSum.of (β := fun k => Cohomology ℚ
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) k) (2 * N) α) (2 * N) = α
    rw [DirectSum.of_apply]
    simp
  simp only [rationalIntegration, LinearMap.comp_apply, hcomponent, Module.Dual.eval_apply]
  rfl

end HodgeAtoms
