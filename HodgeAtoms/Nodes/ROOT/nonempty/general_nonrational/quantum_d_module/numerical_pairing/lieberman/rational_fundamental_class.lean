module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology

namespace HodgeAtoms

/-- The rational fundamental class of the complex points of a smooth connected projective
variety: the unique integral class with the complex-orientation local images
(`integral_complex_fundamental_class`), with coefficients changed from `ℤ` to `ℚ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class"]
noncomputable def rationalFundamentalClass (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    Singular.Homology ℚ (TopCat.of (ComplexPoint Y)) (2 * N) :=
  (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 _ (2 * N)
    (Classical.choose (integral_complex_fundamental_class N Y).exists)

end HodgeAtoms
