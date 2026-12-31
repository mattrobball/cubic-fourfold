module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.moving_weight_bundle_presentation
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The graph of the Euler quotient, expressed by its two invertible cap operations. -/
@[blueprint "moving_weight_euler_ratio"]
def MovingWeightEulerRatio {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {S : Scheme.{u}} (F : FppfSliceStack S)
    (hF : IsDeligneMumford (OnBase F).X)
    (π : StackInGroupoids.Hom (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
      X.stack X.action).X (OnBase F).X)
    (H₁ : DifferentialStackModules (OnBase F).X)
    (hH₁ : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H₁)
    (lin₁ : DmStackModuleLinearization S
      (splitTorusOver S (ULift.{u} (Fin r))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      H₁)
    (H₀ : DifferentialStackModules (OnBase F).X)
    (hH₀ : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H₀)
    (lin₀ : DmStackModuleLinearization S
      (splitTorusOver S (ULift.{u} (Fin r))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      H₀)
    (y x : LocalizedEquivariantChow X) : Prop :=
    ∃ (N₁ : MovingWeightBundlePresentation r F hF H₁ hH₁ lin₁)
      (N₀ : MovingWeightBundlePresentation r F hF H₀ hH₀ lin₀),
      let e₁ := movingWeightEulerCapOfPresentation X F hF H₁ hH₁ lin₁ π N₁
      let e₀ := movingWeightEulerCapOfPresentation X F hF H₀ hH₀ lin₀ π N₀
      Function.Bijective e₀ ∧ Function.Bijective e₁ ∧ ∃ t, e₀ t = y ∧ e₁ t = x

end HodgeAtoms.Stack
