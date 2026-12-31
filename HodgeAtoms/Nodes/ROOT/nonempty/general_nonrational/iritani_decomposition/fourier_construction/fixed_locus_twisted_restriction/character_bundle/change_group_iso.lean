module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.change_group_line.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "L" χ:max => torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm χ
set_option quotPrecheck false in
local notation "P(" X "," A ")" => stackActionQuotientSlicePresentation T X A
set_option quotPrecheck false in
local notation "U(" X "," A ")" => stackActionQuotientSliceStack T X A
set_option quotPrecheck false in

/-- An `eqToIso` inverse component maps under any functor to an `eqToHom`. -/
theorem bigJFixed_characterBundleEqToIso_inv_base {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) (H : D ⥤ Scheme) (y : C) :
    ∃ e, H.map ((eqToIso h).inv.app y) = eqToHom e :=
  ⟨_, by
    have happ : (eqToIso h).inv.app y = eqToHom (Functor.congr_obj h.symm y) := by
      cases h
      rfl
    rw [happ, eqToHom_map]⟩

/-- Total-category comparison for the change-of-group map, transported along its defining
equality. -/
noncomputable def bigJFixed_characterBundleChangeGroupIso (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action) :
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientChangeGroupMap T ρ X A c).left ⋙
        sliceExtensionTotalComparison (stackActionQuotientSliceStack T X A).val ≅
      sliceExtensionTotalComparison
          (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1 ⋙
        Pseudofunctor.CoGrothendieck.map
          (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c) :=
  eqToIso (congrArg (fun M => Pseudofunctor.CoGrothendieck.map M.left ⋙
    sliceExtensionTotalComparison (stackActionQuotientSliceStack T X A).val)
    (stackActionQuotientChangeGroupMap_eq T ρ X A c)) ≪≫
    StackOver.ofSliceMapComparison
      (stackActionQuotientSliceStack T X (A.restrictGroup (yonedaGrp.map ρ))).property.1
      (stackActionQuotientSliceStack T X A).property.1
      (stackActionQuotientSliceStack T X (A.restrictGroup (yonedaGrp.map ρ))).property.2
      (stackActionQuotientSliceStack T X A).property.2
      (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse component of the change-of-group comparison, decomposed. -/
theorem bigJFixed_characterBundleChangeGroupIso_inv_app (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck) :
    (bigJFixed_characterBundleChangeGroupIso ρ X A c).inv.app y =
      (StackOver.ofSliceMapComparison
        (stackActionQuotientSliceStack T X (A.restrictGroup (yonedaGrp.map ρ))).property.1
        (stackActionQuotientSliceStack T X A).property.1
        (stackActionQuotientSliceStack T X (A.restrictGroup (yonedaGrp.map ρ))).property.2
        (stackActionQuotientSliceStack T X A).property.2
        (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c)).inv.app y ≫
        (eqToIso (congrArg (fun M => Pseudofunctor.CoGrothendieck.map M.left ⋙
          sliceExtensionTotalComparison (stackActionQuotientSliceStack T X A).val)
          (stackActionQuotientChangeGroupMap_eq T ρ X A c))).inv.app y := by
  simp only [bigJFixed_characterBundleChangeGroupIso, HodgeAtoms.Stack.natIso_trans_inv_app']

set_option backward.isDefEq.respectTransparency false in
/-- The inverse slice-map comparison for a descent map maps on the base scheme to an
`eqToHom`. -/
theorem bigJFixed_characterBundleSliceMapComparison_inv_base (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ e, (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val ⋙
        Over.forget S).map
        ((StackOver.ofSliceMapComparison
          (stackActionQuotientSliceStack T X (A.restrictGroup (yonedaGrp.map ρ))).property.1
          (stackActionQuotientSliceStack T X A).property.1
          (stackActionQuotientSliceStack T X (A.restrictGroup (yonedaGrp.map ρ))).property.2
          (stackActionQuotientSliceStack T X A).property.2
          (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c)).inv.app y) =
      eqToHom e := by
  let R := A.restrictGroup (yonedaGrp.map ρ)
  let presR := stackActionQuotientSlicePresentation T X R
  let d := torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c
  let totQ : (stackActionQuotientSliceStack T X A).val.CoGrothendieck ⥤ Scheme :=
    Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val ⋙ Over.forget S
  have hDlift := StackOver.ofSliceMapComparison_vertical
    (stackActionQuotientSliceStack T X R).property.1
    (stackActionQuotientSliceStack T X A).property.1
    (stackActionQuotientSliceStack T X R).property.2
    (stackActionQuotientSliceStack T X A).property.2 d y
  haveI := hDlift
  have hdomD := IsHomLift.domain_eq
    (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val)
    (𝟙 ((sliceExtensionTotalComparison presR.1).obj y).base)
    ((StackOver.ofSliceMapComparison
      (stackActionQuotientSliceStack T X R).property.1
      (stackActionQuotientSliceStack T X A).property.1
      (stackActionQuotientSliceStack T X R).property.2
      (stackActionQuotientSliceStack T X A).property.2 d).hom.app y)
  have hcodD := IsHomLift.codomain_eq
    (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val)
    (𝟙 ((sliceExtensionTotalComparison presR.1).obj y).base)
    ((StackOver.ofSliceMapComparison
      (stackActionQuotientSliceStack T X R).property.1
      (stackActionQuotientSliceStack T X A).property.1
      (stackActionQuotientSliceStack T X R).property.2
      (stackActionQuotientSliceStack T X A).property.2 d).hom.app y)
  have hfacD := IsHomLift.fac
    (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val)
    (𝟙 ((sliceExtensionTotalComparison presR.1).obj y).base)
    ((StackOver.ofSliceMapComparison
      (stackActionQuotientSliceStack T X R).property.1
      (stackActionQuotientSliceStack T X A).property.1
      (stackActionQuotientSliceStack T X R).property.2
      (stackActionQuotientSliceStack T X A).property.2 d).hom.app y)
  have hhomD : (Pseudofunctor.CoGrothendieck.forget
        (stackActionQuotientSliceStack T X A).val).map
        ((StackOver.ofSliceMapComparison
          (stackActionQuotientSliceStack T X R).property.1
          (stackActionQuotientSliceStack T X A).property.1
          (stackActionQuotientSliceStack T X R).property.2
          (stackActionQuotientSliceStack T X A).property.2 d).hom.app y) =
      eqToHom (hdomD.trans hcodD.symm) := by
    have h' := congrArg (eqToHom hdomD ≫ · ≫ eqToHom hcodD.symm) hfacD
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp] using h'.symm
  have hinvD : (Pseudofunctor.CoGrothendieck.forget
        (stackActionQuotientSliceStack T X A).val).map
        ((StackOver.ofSliceMapComparison
          (stackActionQuotientSliceStack T X R).property.1
          (stackActionQuotientSliceStack T X A).property.1
          (stackActionQuotientSliceStack T X R).property.2
          (stackActionQuotientSliceStack T X A).property.2 d).inv.app y) =
      eqToHom (hdomD.trans hcodD.symm).symm := by
    have hcomp : (Pseudofunctor.CoGrothendieck.forget
          (stackActionQuotientSliceStack T X A).val).map
          ((StackOver.ofSliceMapComparison
            (stackActionQuotientSliceStack T X R).property.1
            (stackActionQuotientSliceStack T X A).property.1
            (stackActionQuotientSliceStack T X R).property.2
            (stackActionQuotientSliceStack T X A).property.2 d).hom.app y) ≫
        (Pseudofunctor.CoGrothendieck.forget
          (stackActionQuotientSliceStack T X A).val).map
          ((StackOver.ofSliceMapComparison
            (stackActionQuotientSliceStack T X R).property.1
            (stackActionQuotientSliceStack T X A).property.1
            (stackActionQuotientSliceStack T X R).property.2
            (stackActionQuotientSliceStack T X A).property.2 d).inv.app y) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rw [hhomD] at hcomp
    exact (cancel_epi (eqToHom (hdomD.trans hcodD.symm))).mp
      (hcomp.trans (by simp [eqToHom_trans]))
  refine ⟨congrArg (Over.forget S).obj (hdomD.trans hcodD.symm).symm, ?_⟩
  show (Over.forget S).map
      ((Pseudofunctor.CoGrothendieck.forget
        (stackActionQuotientSliceStack T X A).val).map
        ((StackOver.ofSliceMapComparison
          (stackActionQuotientSliceStack T X R).property.1
          (stackActionQuotientSliceStack T X A).property.1
          (stackActionQuotientSliceStack T X R).property.2
          (stackActionQuotientSliceStack T X A).property.2 d).inv.app y)) =
    eqToHom (congrArg (Over.forget S).obj (hdomD.trans hcodD.symm).symm)
  rw [hinvD, eqToHom_map]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse change-of-group comparison maps on the base scheme to an `eqToHom`. -/
theorem bigJFixed_characterBundleChangeGroupIso_base (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (y : (stackActionQuotient T X (A.restrictGroup (yonedaGrp.map ρ))).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ e : (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val ⋙
        Over.forget S).obj
        ((sliceExtensionTotalComparison
            (stackActionQuotientSlicePresentation T X (A.restrictGroup (yonedaGrp.map ρ))).1 ⋙
          Pseudofunctor.CoGrothendieck.map
            (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c)).obj y) =
      (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val ⋙
        Over.forget S).obj
        ((Pseudofunctor.CoGrothendieck.map
            (stackActionQuotientChangeGroupMap T ρ X A c).left ⋙
          sliceExtensionTotalComparison (stackActionQuotientSliceStack T X A).val).obj y),
    (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val ⋙
        Over.forget S).map ((bigJFixed_characterBundleChangeGroupIso ρ X A c).inv.app y) =
      eqToHom e := by
  let R := A.restrictGroup (yonedaGrp.map ρ)
  let d := torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack T X A) A c
  let totQ : (stackActionQuotientSliceStack T X A).val.CoGrothendieck ⥤ Scheme :=
    Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSliceStack T X A).val ⋙ Over.forget S
  obtain ⟨eD, heD⟩ := bigJFixed_characterBundleSliceMapComparison_inv_base ρ X A c y
  have heD' : totQ.map
        ((StackOver.ofSliceMapComparison
          (stackActionQuotientSliceStack T X R).property.1
          (stackActionQuotientSliceStack T X A).property.1
          (stackActionQuotientSliceStack T X R).property.2
          (stackActionQuotientSliceStack T X A).property.2 d).inv.app y) = eqToHom eD := heD
  obtain ⟨eE, heE⟩ := bigJFixed_characterBundleEqToIso_inv_base (congrArg
    (fun M => Pseudofunctor.CoGrothendieck.map M.left ⋙
      sliceExtensionTotalComparison (stackActionQuotientSliceStack T X A).val)
    (stackActionQuotientChangeGroupMap_eq T ρ X A c)) totQ y
  refine ⟨eD.trans eE, ?_⟩
  rw [bigJFixed_characterBundleChangeGroupIso_inv_app, CategoryTheory.Functor.map_comp, heD', heE,
    eqToHom_trans]

/-- An `eqToIso` hom component maps under any functor to an `eqToHom`. -/
theorem bigJFixed_characterBundleEqToIso_hom_base {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) (H : D ⥤ Scheme) (y : C) :
    ∃ e, H.map ((eqToIso h).hom.app y) = eqToHom e :=
  ⟨_, by
    have happ : (eqToIso h).hom.app y = eqToHom (Functor.congr_obj h y) := by
      cases h
      rfl
    rw [happ, eqToHom_map]⟩

/-- If the inverse component of an isomorphism maps under a functor to an `eqToHom`,
so does the hom component. -/
theorem bigJFixed_characterBundleIso_hom_base_of_inv_base {C D : Type*} [Category* C]
    [Category* D] {F G : C ⥤ D} (i : F ≅ G) (H : D ⥤ Scheme) (y : C)
    (h : ∃ e, H.map (i.inv.app y) = eqToHom e) :
    ∃ e, H.map (i.hom.app y) = eqToHom e := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  have hcomp : H.map (i.inv.app y) ≫ H.map (i.hom.app y) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [he] at hcomp
  exact (cancel_epi (eqToHom e)).mp (hcomp.trans (by simp [eqToHom_trans]))

/-- If the hom component of an isomorphism maps under a functor to an `eqToHom`,
so does the inverse component. -/
theorem bigJFixed_characterBundleIso_inv_base_of_hom_base {C D : Type*} [Category* C]
    [Category* D] {F G : C ⥤ D} (i : F ≅ G) (H : D ⥤ Scheme) (y : C)
    (h : ∃ e, H.map (i.hom.app y) = eqToHom e) :
    ∃ e, H.map (i.inv.app y) = eqToHom e := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  have hcomp : H.map (i.hom.app y) ≫ H.map (i.inv.app y) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rw [he] at hcomp
  exact (cancel_epi (eqToHom e)).mp (hcomp.trans (by simp [eqToHom_trans]))


end HodgeAtoms
