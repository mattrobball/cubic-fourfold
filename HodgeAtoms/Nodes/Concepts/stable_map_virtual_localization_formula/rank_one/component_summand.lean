module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_descent_restricted
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.restricted_summand_map
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.action_product_cell

/-!
# The weight-zero summand of the restricted obstruction complex on a component of the fixed stack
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
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)

variable (desc : D.DescentOn F hF a)

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The weight-zero summand of the restriction to a component is the pullback of the weight-zero
summand on the whole fixed stack, along any map of stacks which gives the restriction, compatibly
with the inclusions. -/
theorem MovingBundleResolution.exists_summandIso
    (j : StackOver.Hom (OnBase F) (OnBase D.inclusion.stack))
    (c : Cell((OnBase F).X, D.space.toStackOver.X;
      j.left.vcomp D.underlyingInclusion.left, (D.mapToAmbient F hF a).left))
    (W : SplitTorusWeightSummandsObjData 1 F hF.1 (D.complexOn F hF a) desc)
    (hdesc : D.IsRestrictedDescentOn F hF a desc) :
    ∃ κ : W.summand 1 ≅ (dmStackDerivedPullback j.left D.inclusion.isDM.1
        hF.1).obj (R.moving.weights.summand 1),
      κ.hom ≫ (dmStackDerivedPullback j.left D.inclusion.isDM.1 hF.1).map
          ((R.moving.weights.split 1).i ≫ (eqToIso D.restrictedComplex_spec).hom) =
        (W.split 1).i ≫ (restrictionComparison j.left D.underlyingInclusion.left
          (D.mapToAmbient F hF a).left c D.space.isDM.1 D.inclusion.isDM.1 hF.1 D.theory.E).hom := by
  obtain ⟨κ, hκ⟩ := exists_weightSummandIso_of_restricted hF.1 D.inclusion.isDM.1 (OnBase D.space.stack)
      D.space.isDM.1 D.space.isDM.2.1 (TX := (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X)
      (V := schemeStack D.torus.val.X.left)
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (actFst (G := D.torus.val.X) D.space.toStackOver.toBase)
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver) D.action.smul
      (fun m₁ m₂ e b => exists_actionProductCell D.torus.val.X D.space.toStackOver m₁ m₂ e b)
      D.coordinateIsogeny j D.underlyingInclusion.left
      (D.mapToAmbient F hF a).left c (δ := D.theory.descent.descentIso)
      D.restrictedComplex_spec R.moving.descent desc
      R.isRestrictedActionGroupoidIso_descent hdesc R.moving.weights W 1
  refine ⟨κ, ?_⟩
  refine Eq.trans ?_ (hκ.trans ?_)
  · with_reducible rfl
  · with_reducible rfl

end

end HodgeAtoms
