module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology

namespace HodgeAtoms

/-- The rational fundamental class is the rational coefficient change of the chosen integral
fundamental class of the complex orientation. -/
theorem rationalFundamentalClass_eq_coefficientChange (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    rationalFundamentalClass N Y =
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint Y)) (2 * N)
        (Classical.choose (integral_complex_fundamental_class N Y).exists) := by
  rw [rationalFundamentalClass]

end HodgeAtoms
