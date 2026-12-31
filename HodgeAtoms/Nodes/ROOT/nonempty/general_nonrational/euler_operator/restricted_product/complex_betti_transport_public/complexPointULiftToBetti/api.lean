module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The transport `complexPointULiftToBetti` on a degree-`d` component is the
degree-`d` coefficient isomorphism followed by `complexBettiCompare`. -/
theorem complexPointULiftToBetti_of (X : Over (Spec (CommRingCat.of ℂ)))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    {d : ℕ}
    (t : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) d).obj (Opposite.op (TopCat.of (ComplexPoint X))))) :
    complexPointULiftToBetti X (DirectSum.of _ d t) = DirectSum.of _ d
      (((actualComplexPointSingularCohomologyULiftIso X ℂ d).toLinearEquiv.trans
        (complexBettiCompare (TopCat.of (ComplexPoint X)) d)) t) := by
  rw [complexPointULiftToBetti.eq_def]
  simp only [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
  rfl

end HodgeAtoms
