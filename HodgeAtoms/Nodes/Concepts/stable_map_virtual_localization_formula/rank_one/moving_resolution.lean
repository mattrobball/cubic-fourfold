module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_presentation_of_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus.api

/-!
# A resolution of the moving part on the whole fixed stack

If the obstruction complex restricted to the fixed stack has an equivariant presentation by two
vector bundles, then its moving part has a global resolution by vector bundles without zero weight.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- An equivariant two-term presentation by vector bundles on the fixed stack of the restricted
obstruction complex, for a restricted descent, gives a resolution of its moving part. -/
theorem MovingBundleResolution.nonempty_of_presentation {k : Type} [Field k]
    (D : TorusObstructionFixedData k)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, 1)).X
      D.inclusion.isDM.1 (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack)
      ((dmStackDerivedPullback D.underlyingInclusion.left D.space.isDM.1 D.inclusion.isDM.1).obj
        D.theory.E)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack)
        D.inclusion.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack)
        D.inclusion.isDM.1)
      (smallEtaleHasDerivedCategory _))
    (hdesc : IsRestrictedActionGroupoidIso D.underlyingInclusion.left D.coordinateIsogeny
      (actFst (G := D.torus.val.X) D.space.toStackOver.toBase)
      (actFst (G := (Spl(k, 1)).X) (OnBase D.inclusion.stack).toBase)
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver)
      D.action.smul
      (groupSchemeActionProjectionPseudofunctor (Spl(k, 1)).X (OnBase D.inclusion.stack))
      (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack).smul
      D.space.isDM.1 D.inclusion.isDM.1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack)
        D.inclusion.isDM.1)
      D.theory.E D.theory.descent.descentIso desc.descentIso)
    (V : EquivariantVectorBundlePresentation
      (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) D.inclusion.isDM.1
      (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack)
        D.inclusion.isDM.1)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack)
        D.inclusion.isDM.1) _ desc)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) :
    Nonempty (MovingBundleResolution D) := by
  obtain ⟨R, hR⟩ := exists_movingTwoTermPresentation_of_eq D.inclusion.stack D.inclusion.isDM desc V hV
    D.restrictedComplex_spec
  refine ⟨⟨R, ?_⟩⟩
  have h : R.restrictedDescentIso = desc.descentIso := by
    rw [← hR]
    exact MovingTwoTermPresentation.restrictedDescentIso_eq D R
  rw [h]
  exact hdesc

end HodgeAtoms
