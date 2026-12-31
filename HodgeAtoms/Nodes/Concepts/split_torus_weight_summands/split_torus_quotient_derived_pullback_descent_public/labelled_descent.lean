module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.QuotientDerivedPullbackDescentData
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_automorphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_scheme.api
import HodgeAtoms.Nodes.def.stack_layer.torus_reparametrizations.api
import HodgeAtoms.Nodes.def.stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.group_projection_representable
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import HodgeAtoms.Nodes.def.stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_face_laws
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.unit_transport
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_atlas_derived_restriction_qcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.splitTorusQuotientPullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_joint

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_natural
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_trivial

public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The atlas comparison conjugates the labelled automorphism to a natural
descent datum satisfying the action groupoid laws. -/
theorem splitTorus_quotientDerivedPullbackDescent_of_label {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X)
    : Nonempty (QuotientDerivedPullbackDescentData r Y hY triv Q hQ) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Z := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
  let P := (groupSchemeActionProduct T.X YOver).X
  let W := tripDom (S := S) (G := T.X) YOver.toBase
  let hProd := groupSchemeActionProduct_isDeligneMumford T YOver hY
  let hTriple := groupSchemeActionTriple_isDeligneMumford T YOver hY
  let q : YOver.X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    (coherentStackQuotientAtlas T Q).left
  let p : P.toSchPseudofunctor ⟶ YOver.X.toSchPseudofunctor :=
    groupSchemeActionProjectionPseudofunctor T.X YOver
  let action := trivialDmStackGroupAction T Y
  obtain ⟨label, hl, hh, hc⟩ := quotientLabel_exists_with_laws r Y triv Q
  have hsplit : TauCeti.GroupScheme.IsSplitTorus T := by
    show TauCeti.GroupScheme.IsSplitTorus (splitTorusOver S (ULift.{u} (Fin r)))
    rw [splitTorusOver_def]
    have : AddGroup.FG (ULift.{u} (Fin r) →₀ ℤ) :=
      AddGroup.fg_iff_mul_fg.mpr inferInstance
    exact TauCeti.GroupScheme.isSplitTorus_diagonalizable (S := S)
      ((ULift.{u} (Fin r)) →₀ ℤ)
  have : IsAffineHom T.X.hom :=
    TauCeti.GroupScheme.IsDiagonalizable.isAffineHom
      (TauCeti.GroupScheme.IsSplitTorus.isDiagonalizable hsplit)
  have : Smooth T.X.hom := TauCeti.GroupScheme.IsSplitTorus.smooth hsplit
  have : LocallyOfFinitePresentation T.X.hom :=
    HodgeAtoms.IsSplitTorusOver.locallyOfFinitePresentation
      (HodgeAtoms.IsSplitTorusOver.of_iso_splitTorusOver (Iso.refl T))
  have hq : IsRepresentableWith (HoldsViaSome @Smooth) q :=
    (coherentStackQuotientDiagram T Q Q (𝟙 A.action) hY hY).2.2.1
  have hT_smooth : Smooth T.X.hom := TauCeti.GroupScheme.IsSplitTorus.smooth hsplit
  have hbc : ∀ (Tb : Scheme.{u}) (g : Tb ⟶ S),
      HoldsViaSome @Smooth (yoneda.map (pullback.snd T.X.hom g)) := by
    intro Tb g
    rw [(scheme_agreement _).1]
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback _ _) hT_smooth
  have hProjRep : IsRepresentableWith (HoldsViaSome @Smooth) p :=
    groupSchemeActionProjection_isRepresentableWith T.X YOver (HoldsViaSome @Smooth) hbc
  have hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q) :=
    compositionRepresentableSmooth p q hProjRep hq
  let F : EquivariantQcohDerivedCategory T Q hQ ⥤
      DerivedCategory.{u + 1} (DifferentialStackModules YOver.X) :=
    (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).ι ⋙
      smoothAtlasDerivedRestriction q hq hY
  let e : action.smul = p := trivialDmStackGroupAction_smul_eq_proj T Y
  let κ := smoothDerivedRestrictionComposition p q hq hpq hY hProd
  let θ := smoothDerivedRestrictionAutomorphism hpq hProd label

  have hG : IsRepresentableWith (HoldsViaSome @Smooth) (groupToBase (G := T.X)) :=
    schemeMap_isRepresentableWith T.X.hom (P := @Smooth) hT_smooth
  have hSq : IsRepresentableWith (HoldsViaSome @Smooth) (gSqToS (G := T.X)) :=
    compositionRepresentableSmooth (gSqFst (G := T.X)) (groupToBase (G := T.X))
      (twoFibreProductFst_isRepresentableWith _ _ hG) hG
  let π : W.toSchPseudofunctor ⟶ YOver.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := T.X)) YOver.toBase
  have hπ : IsRepresentableWith (HoldsViaSome @Smooth) π :=
    twoFibreProductSnd_isRepresentableWith (gSqToS (G := T.X)) YOver.toBase hSq
  have hu : IsRepresentableWith (HoldsViaSome @Smooth) (action.unitMap ≫ p) := by
    have he : action.unitMap ≫ p = 𝟙 YOver.X.toSchPseudofunctor := action.unitMap_snd
    rw [he]
    exact stackIdentity_isRepresentableWithSmooth _
  let hκ (E : EquivariantQcohDerivedCategory T Q hQ) : IsIso (κ.app E.obj) :=
    smoothDerivedRestrictionComposition_isIso p q hq hpq hY hProd hProjRep E
  let L := dmStackDerivedPullback p hY hProd
  let α : ∀ E, L.obj (F.obj E) ≅ L.obj (F.obj E) :=
    fun E => asIso (κ.app E.obj) ≪≫ θ.app E.obj ≪≫ (asIso (κ.app E.obj)).symm
  have hα (E : EquivariantQcohDerivedCategory T Q hQ) :
      (α E).hom ≫ κ.app E.obj = κ.app E.obj ≫ θ.hom.app E.obj := by
    simp only [α, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, Iso.app_hom]
  have ht (E : EquivariantQcohDerivedCategory T Q hQ) :
      (α E).hom ≫ κ.app E.obj = κ.app E.obj ≫
        (smoothDerivedRestrictionTwoIso hpq hpq hProd label).hom.app E.obj := by
    rw [smoothDerivedRestrictionTwoIso_eq_automorphism]
    exact hα E
  let B := fun E : EquivariantQcohDerivedCategory T Q hQ =>
    dmStackDerivedPullbackEqualityAppIso action.smul p e hY hProd (F.obj E)
  have hd : action.faceDrop ≫ action.smul = (action.assoc ≫ action.actWhisker) ≫ p :=
    (congrArg (Pseudofunctor.StrongTrans.vcomp action.faceDrop) e).trans
      (trivialAction_actWhisker_snd T Y).symm
  have hC := trivialAction_restriction_cocycle (splitTorusOver S (ULift.{u} (Fin r))) Y
    (coherentStackQuotientAtlas (splitTorusOver S (ULift.{u} (Fin r))) Q).left
    label hc hY hProd hTriple hq hpq hπ e hd
  refine ⟨⟨hq, hpq, F, (splitTorusQuotientPullback_eq r Y hY Q hQ hq).symm, fun E => ⟨?_, α E ≪≫ (B E).symm, hd, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact smoothAtlasDerivedRestriction_preserves_isDmSmallQcoh q hq hY E
  · as_aux_lemma =>
    exact hC E (α E) (ht E) (F.obj E) (α E ≪≫ (B E).symm) rfl HEq.rfl
  · as_aux_lemma =>
    dsimp only
    rw [actionGroupoidUnitIso_eq]
    apply (dmDerivedUnitIso_of_eq hY hProd e action.unitMap_snd action.one_smul
      (F.obj E) (α E)).mpr
    exact smoothDerivedRestriction_face_identity p q hq hpq hY hProd hY E label
      (α E) (ht E) action.unitMap hu hh
  · as_aux_lemma =>
    intro _ E₁ E₂ f
    refine (isEquivariantDerivedHom_iff hY action _ _ (F.map f)).mpr ?_
    exact smoothDerivedRestriction_intertwiner_natural p action.smul e q hq hpq hY hProd
      label α hκ ht f
  · as_aux_lemma =>
    exact quotientDescentMatchesLabel_of_intertwines r Y hY triv Q hQ hq hpq label hl α hκ hα

end HodgeAtoms
