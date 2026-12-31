module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_naturality

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open scoped TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- Let `X` be a smooth projective integral scheme over `Spec ℂ` and `n` a natural number. The
`ℂ`-linear extension `ℂ ⊗[ℚ] H^n(X(ℂ); ℚ) → H_dR^n(X)` of the map from rational constant-sheaf
cohomology of the analytic space `X(ℂ)` to holomorphic de Rham hypercohomology is bijective. -/
@[blueprint "betti_deRham_complexification_bijective"]
theorem betti_deRham_complexification_bijective (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    Function.Bijective ((fieldToDeRhamCohomologyLinear ℚ X n).liftBaseChange ℂ) := by
  rw [betti_deRham_complexification_naturality X n]
  exact (fieldToDeRhamCohomology_complex_bijective X n).comp
    (LinearEquiv.ofBijective _ (betti_constant_sheaf_complexification_equiv X n)).bijective

end HodgeAtoms.TwistInvariance

end
