module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Unfolding equation for the restricted bundle `(j^* O_B(D))^∨`. -/
theorem cartierDivisorRestrictedBundle_def {B : Scheme.{0}} (E : B.IdealSheafData)
    (hCart : E.IsEffectiveCartier) :
    cartierDivisorRestrictedBundle E hCart =
      TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback E.subschemeι).obj
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
            (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart))) := by
  rfl

end HodgeAtoms
