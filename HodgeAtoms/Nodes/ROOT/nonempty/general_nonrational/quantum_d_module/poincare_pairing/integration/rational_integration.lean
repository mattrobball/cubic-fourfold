module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Rational integration against the complex-oriented fundamental class: the
degree-`2N` component of rational singular cohomology, paired with the rational
image of the integral fundamental class by evaluation. This is the rational form
of `HodgeAtoms.integration`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration"]
def rationalIntegration (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left] :
    DirectSum ℕ
        (fun k => Cohomology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) k) →ₗ[ℚ] ℚ := by
  let X : TopCat := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
  let cZ : Homology ℤ X (2 * N) :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
  let cQ : Homology ℚ X (2 * N) :=
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X (2 * N) cZ
  let trace : Cohomology ℚ X (2 * N) →ₗ[ℚ] ℚ :=
    (Module.Dual.eval ℚ (Homology ℚ X (2 * N)) cQ).comp
      (cohomologyEquivDualHomology ℚ X (2 * N)).toLinearMap
  exact trace.comp (DirectSum.component ℚ ℕ
    (fun k => Cohomology ℚ X k) (2 * N))

end HodgeAtoms
