module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
public import HodgeAtoms.Nodes.Concepts.moving_weight_bundle_presentation
public import HodgeAtoms.Nodes.def.chow.localized_equivariant_chow_cap

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Multiply the character-twisted Chern polynomials of the pulled-back ordinary
bundles `bundle χ`, each at its constant rank `rank χ`, evaluated at the negative
character, then cap with their product. The stack `X` is a separated finite-type
Deligne–Mumford stack over `Spec k` with a coordinate split torus action, as
required by `localizedEquivariantChowCap`. An empty list gives the identity
operation. -/
@[blueprint "moving_weight_euler_cap"]
def movingWeightEulerCap {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X Z)
    (characters : List (Fin r →₀ ℤ))
    (bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule Z)
    (rank : {χ // χ ∈ characters} → ℕ)
    (hasRank : ∀ χ x, ∀ t : x.base, ((bundle χ).pullback x).rank t = rank χ) :
    Module.End (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow X) := by
  let factor (χ : {χ // χ ∈ characters}) : equivariantOperationalChowRing X :=
    characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (bundle χ)) (rank χ)
      (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-χ.val))
  exact localizedEquivariantChowCap X (characters.attach.map factor).prod

/-- The moving Euler cap for the full moving dual support of a presentation of a
trivially acted-on fixed stack: the quotient projection `π` replaces `p`, and the
characters, bundles and constant ranks are those of the presentation. -/
def movingWeightEulerCapOfPresentation {k : Type u} [Field k] {r : ℕ}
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
    Module.End (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow X) :=
  movingWeightEulerCap X π N.characters N.bundle N.rank N.hasRank

end HodgeAtoms.Stack
