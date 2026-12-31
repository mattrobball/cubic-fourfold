module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus.api

/-!
# The descent of a moving resolution as a restricted descent
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

section

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

/-- The descent of a moving resolution is the restriction of the descent of the obstruction
complex. -/
theorem MovingBundleResolution.isRestrictedActionGroupoidIso_descent :
    IsRestrictedActionGroupoidIso (F := (OnBase D.inclusion.stack).X) (X := D.space.toStackOver.X)
      D.underlyingInclusion.left D.coordinateIsogeny
      (actFst (G := D.torus.val.X) D.space.toStackOver.toBase)
      (actFst (G := (Spl(k, 1)).X) (OnBase D.inclusion.stack).toBase)
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver) D.action.smul
      (groupSchemeActionProjectionPseudofunctor (Spl(k, 1)).X (OnBase D.inclusion.stack))
      (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack).smul D.space.isDM.1 D.inclusion.isDM.1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack) D.inclusion.isDM.1)
      D.theory.E D.theory.descent.descentIso
      (D.restrictedComplex_spec ▸ R.moving.descent.descentIso) := by
  rw [← MovingTwoTermPresentation.restrictedDescentIso_eq]
  exact R.descent_restricted

end

end HodgeAtoms
