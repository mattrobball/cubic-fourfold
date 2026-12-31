module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_resolution

/-!
# The resolution of the moving part, for a given inclusion and isogeny
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- An equivariant two-term presentation by vector bundles of the obstruction complex restricted to
the fixed stack gives a resolution of its moving part. The inclusion of the fixed stack and the
isogeny in coordinates are given up to equality. -/
theorem MovingBundleResolution.nonempty_of_eq {k : Type} [Field k]
    (D : TorusObstructionFixedData k)
    (i : StackOver.Hom (OnBase D.inclusion.stack) D.space.toStackOver)
    (hi : D.underlyingInclusion = i)
    (c : StackInGroupoids.Hom (schemeStack (Spl(k, 1)).X.left) (schemeStack D.torus.val.X.left))
    (hc : D.coordinateIsogeny = c)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, 1)).X
      D.inclusion.isDM.1 (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack)
      ((dmStackDerivedPullback i.left D.space.isDM.1 D.inclusion.isDM.1).obj
        D.theory.E)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack)
        D.inclusion.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack)
        D.inclusion.isDM.1)
      (smallEtaleHasDerivedCategory _))
    (hdesc : IsRestrictedActionGroupoidIso i.left c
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
  subst hi hc
  exact MovingBundleResolution.nonempty_of_presentation D desc hdesc V hV

end HodgeAtoms
