module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.weightSubbundleComplex
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus.api
import HodgeAtoms.Nodes.Concepts.dm_bounded_bundle_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.restricted_summand_map
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_cell
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_weight_piece
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.weight_complex

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_descent_restricted
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.action_product_cell

/-!
# Weight pieces of a moving resolution on a component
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

/-- For a nontrivial character, the restriction to `F` of the weight piece of the moving bundles is
represented by a complex in degrees `-1` and `0` whose terms are the pullbacks of the weight
subsheaves, and it is isomorphic in the derived category to the weight piece of every equivariant
presentation of the restricted obstruction complex. -/
theorem MovingBundleResolution.exists_weightPiece_restriction
    {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (t : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.fixed.action.action)
    (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)
    (ha : t ≫ D.equivariantInclusion ≅ a) (desc : D.DescentOn F hF a)
    (hdesc : D.IsRestrictedDescentOn F hF a desc)
    (V : EquivariantVectorBundlePresentation
      (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
      (trivialDmStackGroupAction Spl(k, 1) F)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      (D.complexOn F hF a) desc)
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) (hχ : χ ≠ 1) :
    ∃ E : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
      E.IsStrictlyGE (-1) ∧ E.IsStrictlyLE 0 ∧
      (∀ l, Nonempty (E.X l ≅
        (dmModulePullback (D.mapToFixed F hF t).left D.inclusion.isDM.1 hF.1).obj
          (moduleWeightSubsheaf 1 D.inclusion.stack D.inclusion.isDM.1
            (R.moving.bundles.complex.X l) (R.moving.bundles.quasicoherent l)
            (R.moving.bundles.lin l) χ))) ∧
      Nonempty (DerivedCategory.Q.obj (V.weightSubbundleComplex χ) ≅ DerivedCategory.Q.obj E) := by
  have hL := D.inclusion.isDM.1
  obtain ⟨c⟩ := D.nonempty_componentCell F hF t a ha
  let W : SplitTorusWeightSummandsObjData 1 F hF.1 (D.complexOn F hF a) desc :=
    mkSplitTorusWeightSummandsObjData 1 F hF.1 _ desc
  obtain ⟨κ, -⟩ := exists_weightSummandIso_of_restricted hF.1 D.inclusion.isDM.1 (OnBase D.space.stack)
      D.space.isDM.1 D.space.isDM.2.1 (TX := (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X)
      (V := schemeStack D.torus.val.X.left)
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (actFst (G := D.torus.val.X) D.space.toStackOver.toBase)
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver) D.action.smul
      (fun m₁ m₂ e b => exists_actionProductCell D.torus.val.X D.space.toStackOver m₁ m₂ e b)
      D.coordinateIsogeny (D.mapToFixed F hF t) D.underlyingInclusion.left
      (D.mapToAmbient F hF a).left c (δ := D.theory.descent.descentIso)
      D.restrictedComplex_spec R.moving.descent desc
      R.isRestrictedActionGroupoidIso_descent hdesc R.moving.weights W χ
  obtain ⟨e, -⟩ := V.exists_weightSubbundleIso χ (W.summand χ) (W.split χ).i (W.split χ).r
    (W.split χ).retract (W.split_r_i χ)
  obtain ⟨p⟩ := R.moving.exists_weightPieceIso χ hχ
  let C := R.moving.bundles.weightSubbundleComplex χ
  have : C.IsStrictlyGE (-1) := (C.isStrictlyGE_iff (-1)).mpr fun l hl =>
    weightSubbundleComplex_isZero R.moving.bundles _ l
      (R.moving.twoTerm l (by omega) (by omega))
  have : C.IsStrictlyLE 0 := (C.isStrictlyLE_iff 0).mpr fun l hl =>
    weightSubbundleComplex_isZero R.moving.bundles _ l
      (R.moving.twoTerm l (by omega) (by omega))
  have hflf := (splitTorus_moduleWeightProjectors 1 D.inclusion.stack hL).2.2.2.2.2.1
  obtain ⟨E, h₁, h₂, hE, ⟨q⟩⟩ := exists_termwise_dmStackDerivedPullback
    (D.mapToFixed F hF t).left hL hF.1 (-1) 0 C fun l =>
      (hflf _ (R.moving.bundles.locallyFree l) (R.moving.bundles.quasicoherent l)
        (R.moving.bundles.lin l)).1 χ
  exact ⟨E, h₁, h₂, hE, ⟨e ≪≫ κ ≪≫
    (dmStackDerivedPullback (D.mapToFixed F hF t).left hL hF.1).mapIso p.symm ≪≫ q.symm⟩⟩

end HodgeAtoms
