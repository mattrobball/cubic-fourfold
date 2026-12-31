module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

/-!
# Integration against the complex-oriented fundamental class

For a smooth connected projective variety `Y` over `ℂ` of complex dimension `N`, the
integration map on the direct sum of singular cohomology groups is the degree-`2N` component,
paired with the complex-coefficient image of the integral fundamental class by evaluation.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration"]
def integration (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left] :
    DirectSum ℕ
        (fun k => Cohomology ℂ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) k) →ₗ[ℂ] ℂ := by
  let X : TopCat := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
  let cZ : Homology ℤ X (2 * N) :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
  let cC : Homology ℂ X (2 * N) :=
    integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) (2 * N) cZ
  let trace : Cohomology ℂ X (2 * N) →ₗ[ℂ] ℂ :=
    (Module.Dual.eval ℂ (Homology ℂ X (2 * N)) cC).comp
      (cohomologyEquivDualHomology ℂ X (2 * N)).toLinearMap
  exact trace.comp (DirectSum.component ℂ ℕ
    (fun k => Cohomology ℂ X k) (2 * N))

end HodgeAtoms
