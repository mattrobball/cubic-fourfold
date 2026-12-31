module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The hyperplane line bundle `(j^* O_B(D))^∨` of an effective Cartier divisor `j : D → B`.

For `D` the subscheme of an effective Cartier ideal `E` on `B`, the invertible sheaf
associated to `E` is `O_B(-D)`; its dual is `O_B(D)`. Pulling `O_B(D)` back along
`j : D → B` and dualizing gives the restricted bundle `(j^* O_B(D))^∨` on `D`
(so for the exceptional divisor of a blow-up this is `O_D(1)`). The construction is
coefficient-independent: the first Chern class is taken from it afterwards. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle"]
noncomputable def cartierDivisorRestrictedBundle {B : Scheme.{0}} (E : B.IdealSheafData)
    (hCart : E.IsEffectiveCartier) : TauCeti.AlgebraicGeometry.InvertibleSheaf E.subscheme :=
  TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback E.subschemeι).obj
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
        (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart)))

end HodgeAtoms
