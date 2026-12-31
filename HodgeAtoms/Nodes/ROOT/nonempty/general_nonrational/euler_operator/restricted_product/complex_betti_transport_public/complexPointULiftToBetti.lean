module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms




/-- The total transport from Tau Ceti's singular cohomology of the complex points of `X`, with
coefficients `ULift ℂ`, to HodgeConjecture's complex singular cohomology: in each degree, the
coefficient `ULift` isomorphism followed by `complexBettiCompare`. -/
@[blueprint "HodgeAtoms.complexPointULiftToBetti"]
noncomputable def complexPointULiftToBetti (X : Over (Spec (CommRingCat.of ℂ)))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom] :
    (⨁ r : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op (TopCat.of (ComplexPoint X))))) ≃ₗ[ℂ]
      ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X)) n :=
  DirectSum.congrLinearEquiv (fun r =>
    (actualComplexPointSingularCohomologyULiftIso X ℂ r).toLinearEquiv.trans
      (complexBettiCompare (TopCat.of (ComplexPoint X)) r))

end HodgeAtoms
