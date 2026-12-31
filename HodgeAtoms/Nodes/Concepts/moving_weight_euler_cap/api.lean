module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The moving Euler cap of a presentation is the moving Euler cap of its characters, bundles
and ranks. -/
theorem movingWeightEulerCapOfPresentation_eq {k : Type u} [Field k] {r : ℕ}
    {S : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    (F : FppfSliceStack S)
    (hF : IsDeligneMumford (OnBase F).X)
    (H : DifferentialStackModules (OnBase F).X)
    (hH : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      H)
    (π : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X (OnBase F).X)
    (N : MovingWeightBundlePresentation r F hF H hH lin) :
    movingWeightEulerCapOfPresentation X F hF H hH lin π N =
      movingWeightEulerCap X π N.characters N.bundle N.rank N.hasRank := by rfl

end HodgeAtoms.Stack
