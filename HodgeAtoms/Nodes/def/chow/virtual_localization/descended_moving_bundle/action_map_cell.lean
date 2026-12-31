module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labels.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.labelled_translate.api
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.label_arrow.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_aut_scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_fixed_object
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.arrow_unfold.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor.base_unop.api
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.action_section_total

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u v

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {S : Scheme.{u}} {G : Grp (Over S)}

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "J" => (yonedaGrp.obj G).singleObjSection.toFunctor


/-- A morphism in a covariant Grothendieck construction whose base is a group label up to
vertical isomorphisms, with groupoid fibres, is invertible. -/
theorem grothendieck_isIso_of_label
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    [hBgrp : ∀ b, IsGroupoid (B.obj b)]
    {a b : Pseudofunctor.Grothendieck B} (φ : a ⟶ b)
    {d : (Over S)ᵒᵖ} (g : (yonedaGrp.obj G).obj d)
    (e₁ : a.base = (yonedaGrp.obj G).singleObjSection.toFunctor.obj d)
    (e₂ : b.base = (yonedaGrp.obj G).singleObjSection.toFunctor.obj d)
    (h : φ.base ≫ eqToHom e₂ =
      eqToHom e₁ ≫ Stack.singleObjSectionLabel d g) :
    IsIso φ := by
  have heq : φ.base = eqToHom e₁ ≫ Stack.singleObjSectionLabel d g ≫ eqToHom e₂.symm := by
    apply (cancel_mono (eqToHom e₂)).mp
    calc φ.base ≫ eqToHom e₂ = eqToHom e₁ ≫ Stack.singleObjSectionLabel d g := h
      _ = (eqToHom e₁ ≫ Stack.singleObjSectionLabel d g ≫ eqToHom e₂.symm) ≫ eqToHom e₂ := by
          conv_rhs => rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.comp_id]
  haveI : IsIso φ.base := by
    rw [heq]
    haveI := Stack.isIso_singleObjSectionLabel d g
    infer_instance
  exact Stack.groth_isIso_of_isIso_base φ

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the total
functors of the coherent action morphism and of the projection have the same base objects,
lying over the test scheme. -/
theorem coherentActionTranslation_base_eq_left_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S)) :
    (∀ x, ((Pseudofunctor.CoGrothendieck.map (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ⋙
        sliceExtensionTotalComparison ((J).toPseudofunctor.comp B)).obj x).base =
      ((Pseudofunctor.CoGrothendieck.map
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison ((J).toPseudofunctor.comp B)).obj x).base) ∧
    (∀ x, ((Pseudofunctor.CoGrothendieck.map (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ⋙
        sliceExtensionTotalComparison ((J).toPseudofunctor.comp B)).obj x).base.left =
      x.base) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨V, z⟩ := x
    obtain ⟨h, -⟩ := Stack.coherentActionTranslation_app hG hS V z
    rw [h]
    rfl
  · obtain ⟨V, z⟩ := x
    obtain ⟨h, -⟩ := Stack.coherentActionTranslation_app hG hS V z
    rw [show ((Pseudofunctor.CoGrothendieck.map
        (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ⋙
        sliceExtensionTotalComparison ((J).toPseudofunctor.comp B)).obj ⟨V, z⟩).base.left =
      z.snd.1.base.left from congrArg (fun w => w.base.left) h]
    exact z.snd.2

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the base of
the coherent action translation is vertical and its label is the group point. -/
theorem coherentActionTranslation_base_label_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S)) :
    ∀ x, Stack.labelledArrowBase ((Stack.coherentActionTranslation hG hS).hom.app x) =
        eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x) ∧
      Stack.labelledArrowLabel ((Stack.coherentActionTranslation hG hS).hom.app x) =
        (yonedaGrp.obj G).map (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber) := by
  intro x
  obtain ⟨V, z⟩ := x
  obtain ⟨h, h2⟩ := Stack.coherentActionTranslation_app hG hS V z
  have hbase : Stack.labelledArrowBase ((Stack.coherentActionTranslation hG hS).hom.app ⟨V, z⟩) =
      eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 ⟨V, z⟩) := by
    rw [h2, Stack.labelledArrowBase_comp, Stack.labelledArrowBase_map]
    have e1gen : ∀ {X Y : ((J).toPseudofunctor.comp B).CoGrothendieck} (hXY : X = Y),
        (eqToHom hXY).base = eqToHom (congrArg (fun w : ((J).toPseudofunctor.comp B).CoGrothendieck => w.base) hXY) := by
      intro X Y hXY
      cases hXY
      rfl
    have e1 : (eqToHom h).base = eqToHom (congrArg (fun w : ((J).toPseudofunctor.comp B).CoGrothendieck => w.base) h) := e1gen h
    have e2 : Stack.labelledArrowBase (Stack.labelArrow B
        (sliceExtensionActionGroupPoint hG hS V z) z.snd.1.fiber) = 𝟙 _ :=
      HodgeAtoms.labelledArrowBase_labelArrow _ _ _
    rw [e1, e2, Category.comp_id]
  refine ⟨hbase, ?_⟩
  rw [Stack.coherentActionTranslation_label, hbase]


/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: a diagram
isomorphic to a unit-labelled diagram recovers its evaluation diagram under the action
section functor. -/
noncomputable def recoveryIso_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    {D : Type*} [Category D]
    {test : D ⥤ Over S}
    {point : D ⥤ ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}
    {e : Dᵒᵖ ⥤ Pseudofunctor.Grothendieck B}
    {h : e ⋙ Pseudofunctor.Grothendieck.forget B =
      test.op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor}
    (i : (coherentActionUnitLabelledDiagram ⟨B, rfl⟩ hG test e h).val ≅ point) :
    (point.op ⋙ actionSectionFunctor ⟨B, rfl⟩ hG) ≅ e :=
  ((Functor.whiskeringRight _ _ _).obj _).mapIso (NatIso.op i) ≪≫
    eqToIso (unitLabelledDiagram_actionSection ⟨B, rfl⟩ hG test e h)


/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the base of the
recovery isomorphism from a unit-labelled diagram is an equality. -/
theorem verticalIso_base_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    [hBgrp : ∀ b, IsGroupoid (B.obj b)]
    {point : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {test : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      Over S}
    {e₁ : ((groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤
      Pseudofunctor.Grothendieck B}
    {h₁ : e₁ ⋙ Pseudofunctor.Grothendieck.forget B = test.op ⋙ J}
    {i₁ : (coherentActionUnitLabelledDiagram ⟨B, rfl⟩ hG test e₁ h₁).val ≅ point}
    (hsec : actionSectionFunctor ⟨B, rfl⟩ hG = HodgeAtoms.Stack.grothSectionFunctor B J)
    (htestobj : ∀ z, test.obj z = (point.obj z).base)
    (hv₁ : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift (𝟙 (test.obj z)) (i₁.hom.app z)) :
    ∀ x, ∃ h : ((point.op ⋙ HodgeAtoms.Stack.grothSectionFunctor B J).obj (op x)).base = (e₁.obj (op x)).base,
      (((eqToIso (congrArg (fun F => point.op ⋙ F) hsec)).symm ≪≫
        recoveryIso_aux hG i₁).hom.app (op x)).base = eqToHom h := by
  intro x
  have heqToIso : ∀ {C D : Type (u + 1)} [Category C] [Category D] {F G : C ⥤ D} (h : F = G) (x : C),
      ((eqToIso h).symm.hom.app x) = eqToHom (Functor.congr_obj h x).symm := by
    intro C D _ _ F G h x
    simp only [Iso.symm_hom, eqToIso, eqToHom_app]
  have hbase_eqToHom_groth' : ∀ {a b : Pseudofunctor.Grothendieck B} (h : a = b),
      (eqToHom h).base =
        eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
    intro a b h
    cases h
    rfl
  have hmap_eq' : ∀ {a a' : (Over S)ᵒᵖ}
      (F : (Over S)ᵒᵖ ⥤ Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) (e : a = a'),
      F.map (eqToHom e) = eqToHom (congrArg F.obj e) := by
    intro a a' F e
    cases e
    simp
  haveI := hv₁ x
  have hfac := CategoryTheory.IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget _)
    (𝟙 (test.obj x)) (i₁.hom.app x)
  refine ⟨(Functor.congr_obj (Stack.grothSectionFunctor_forget B J)
      (op (point.obj x))).trans
    ((congrArg (fun U => (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
      (htestobj x).symm).trans (Functor.congr_obj h₁ (op x)).symm), ?_⟩
  show (Pseudofunctor.Grothendieck.forget B).map
      (((eqToIso (congrArg (fun F => point.op ⋙ F) hsec)).symm ≪≫
        recoveryIso_aux hG i₁).hom.app (op x)) = eqToHom _
  have h1 : ((eqToIso (congrArg (fun F => point.op ⋙ F) hsec)).symm ≪≫
        recoveryIso_aux hG i₁).hom.app (op x) =
      (eqToIso (congrArg (fun F => point.op ⋙ F) hsec)).symm.hom.app (op x) ≫
        (actionSectionFunctor ⟨B, rfl⟩ hG).map (i₁.hom.app x).op ≫
        eqToHom (Functor.congr_obj
          (unitLabelledDiagram_actionSection ⟨B, rfl⟩ hG test e₁ h₁) (op x)) := by
    simp [recoveryIso_aux]
  have hact := Functor.congr_hom (actionSectionFunctor_forget ⟨B, rfl⟩ hG) (i₁.hom.app x).op
  rw [h1]
  simp only [CategoryTheory.Functor.map_comp]
  rw [show (Pseudofunctor.Grothendieck.forget _).map
      ((actionSectionFunctor ⟨B, rfl⟩ hG).map (i₁.hom.app x).op) =
      ((actionSectionFunctor ⟨B, rfl⟩ hG ⋙
        Pseudofunctor.Grothendieck.forget _).map (i₁.hom.app x).op) from rfl, hact]
  rw [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.op_map, Quiver.Hom.unop_op,
    Pseudofunctor.CoGrothendieck.forget_map]
  simp only [Pseudofunctor.CoGrothendieck.forget_map] at hfac
  rw [hfac, Pseudofunctor.Grothendieck.forget_map, Pseudofunctor.Grothendieck.forget_map,
    heqToIso (congrArg (fun F => point.op ⋙ F) hsec) (op x),
    hbase_eqToHom_groth', hbase_eqToHom_groth', CategoryTheory.op_comp,
    CategoryTheory.op_comp, CategoryTheory.op_id, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, eqToHom_op, eqToHom_op, hmap_eq', hmap_eq',
    CategoryTheory.Functor.map_id]
  simp only [Category.assoc, eqToHom_trans, Category.id_comp, Category.comp_id]

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: from the
two unit-labelled diagrams and their translation, the moved diagram is the coherent translate
of the point diagram in the labelled total category. -/
theorem exists_movedTranslation_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {point moved : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {test : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      Over S}
    (htest : test = point ⋙ Pseudofunctor.CoGrothendieck.forget _)
    (hsnd : ∀ z, z.fiber.snd.1.base = (point.obj z).base)
    {e₁ e₂ : ((groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤
      Pseudofunctor.Grothendieck B}
    {h₁ : e₁ ⋙ Pseudofunctor.Grothendieck.forget B = test.op ⋙ J}
    {h₂ : e₂ ⋙ Pseudofunctor.Grothendieck.forget B = test.op ⋙ J}
    {i₁ : (coherentActionUnitLabelledDiagram ⟨B, rfl⟩ hG test e₁ h₁).val ≅ point}
    {i₂ : (coherentActionUnitLabelledDiagram ⟨B, rfl⟩ hG test e₂ h₂).val ≅ moved}
    {translate : e₁ ⟶ e₂}
    (hv₁ : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift (𝟙 (test.obj z)) (i₁.hom.app z))
    (hv₂ : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift (𝟙 (test.obj z)) (i₂.hom.app z))
    (hlabel : ∀ z, (Pseudofunctor.Grothendieck.forget B).map (translate.app (op z)) ≫
        eqToHom (Functor.congr_obj h₂ (op z)) =
      eqToHom (Functor.congr_obj h₁ (op z)) ≫
        Stack.singleObjSectionLabel (op (test.obj z))
          ((yonedaGrp.obj G).map
            (eqToHom ((congrArg (fun f => f.obj z) htest).trans (hsnd z).symm)).op
            (sliceExtensionActionGroupPoint hG hS z.base z.fiber))) :
    ∃ (hmove : ∀ x, (moved.obj x).base = (point.obj x).base)
      (β : (moved ⋙ Stack.labelledTotalInclusion B J) ≅
        (point ⋙ Stack.labelledTotalInclusion B J)),
      (∀ x, Stack.labelledArrowBase (β.hom.app x) = eqToHom (hmove x)) ∧
      (∀ x, Stack.labelledArrowLabel (β.hom.app x) =
        (yonedaGrp.obj G).map (eqToHom (hmove x)).op
          ((yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
            (sliceExtensionActionGroupPoint hG hS x.base x.fiber))) := by
  haveI hgrp : ∀ b, IsGroupoid (B.obj b) := fun b => action_fiber_isGroupoid ⟨B, rfl⟩ hG b.as
  let SJ := Stack.grothSectionFunctor B J
  let S := Stack.grothSectionFunctor B (unopUnop _)
  have hSff : S.FullyFaithful :=
    (nonempty_grothSectionFunctor_unopUnop_fullyFaithful (B := B)).some
  have hTff : S.rightOp.FullyFaithful := hSff.rightOp
  have hsec : actionSectionFunctor ⟨B, rfl⟩ hG = SJ :=
    actionSectionFunctor_eq_grothSectionFunctor (B := B) hG
  let iso1 : (point.op ⋙ SJ) ≅ e₁ :=
    (eqToIso (congrArg (fun F => point.op ⋙ F) hsec)).symm ≪≫ recoveryIso_aux hG i₁
  let iso2 : (moved.op ⋙ SJ) ≅ e₂ :=
    (eqToIso (congrArg (fun F => moved.op ⋙ F) hsec)).symm ≪≫ recoveryIso_aux hG i₂
  have htestobj : ∀ z, test.obj z = (point.obj z).base :=
    fun z => congrArg (fun f => f.obj z) htest
  have htiso : ∀ z, IsIso (translate.app z) := fun z =>
    grothendieck_isIso_of_label (translate.app z)
      (sliceExtensionActionGroupPoint hG hS z.unop.base z.unop.fiber)
      ((Functor.congr_obj h₁ z).trans
        (congrArg (fun U => (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
          ((congrArg (fun f => f.obj z.unop) htest).trans (hsnd z.unop).symm)))
      ((Functor.congr_obj h₂ z).trans
        (congrArg (fun U => (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
          ((congrArg (fun f => f.obj z.unop) htest).trans (hsnd z.unop).symm)))
      (by
        have h1 : (translate.app z).base ≫ eqToHom (Functor.congr_obj h₂ (op z.unop)) =
            eqToHom (Functor.congr_obj h₁ (op z.unop)) ≫
              Stack.singleObjSectionLabel (op (test.obj z.unop))
                ((yonedaGrp.obj G).map
                  (eqToHom ((congrArg (fun f => f.obj z.unop) htest).trans
                    (hsnd z.unop).symm)).op
                  (sliceExtensionActionGroupPoint hG hS z.unop.base z.unop.fiber)) :=
          hlabel z.unop
        calc (translate.app z).base ≫ eqToHom _
            = ((translate.app z).base ≫
                eqToHom (Functor.congr_obj h₂ (op z.unop))) ≫
              eqToHom (congrArg (fun U => (yonedaGrp.obj G).singleObjSection.toFunctor.obj
                  (op U))
                ((congrArg (fun f => f.obj z.unop) htest).trans (hsnd z.unop).symm)) := by
              rw [← eqToHom_trans, ← Category.assoc]
          _ = eqToHom _ ≫ Stack.singleObjSectionLabel _
                (sliceExtensionActionGroupPoint hG hS z.unop.base z.unop.fiber) := by
              have hgen : ∀ {U V} (euv : U = V)
                  (y : (yonedaGrp.obj G).obj (op V)),
                  Stack.singleObjSectionLabel (op U)
                      ((yonedaGrp.obj G).map (eqToHom euv).op y) ≫
                    eqToHom (congrArg (fun W =>
                      (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op W)) euv) =
                  eqToHom (congrArg (fun W =>
                      (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op W)) euv) ≫
                    Stack.singleObjSectionLabel (op V) y := by
                intro U V euv y
                cases euv
                simp
              rw [h1, Category.assoc,
                hgen ((congrArg (fun f => f.obj z.unop) htest).trans (hsnd z.unop).symm)
                  (sliceExtensionActionGroupPoint hG hS z.unop.base z.unop.fiber),
                ← Category.assoc, eqToHom_trans])
  let tiso : e₁ ≅ e₂ :=
    NatIso.ofComponents (fun z => asIso (translate.app z))
      (fun {x y} f => translate.naturality f)
  let recIso : (point.op ⋙ SJ) ≅ (moved.op ⋙ SJ) := iso1 ≪≫ tiso ≪≫ iso2.symm
  let β' : (moved ⋙ SJ.rightOp) ≅ (point ⋙ SJ.rightOp) :=
    NatIso.ofComponents (fun x => (asIso (recIso.hom.app (op x))).op) (by
      intro x y f
      apply Quiver.Hom.unop_inj
      simp only [Iso.op_hom, CategoryTheory.unop_comp, Functor.rightOp_map, Functor.comp_map,
        asIso_hom, Quiver.Hom.unop_op]
      exact (recIso.hom.naturality f.op).symm)
  have hIT : Stack.labelledTotalInclusion B J ⋙ S.rightOp = SJ.rightOp :=
    Stack.labelledTotalInclusion_comp_labelledTotalToGrothOpp B J
  let β'' : ((moved ⋙ Stack.labelledTotalInclusion B J) ⋙ S.rightOp) ≅
      ((point ⋙ Stack.labelledTotalInclusion B J) ⋙ S.rightOp) :=
    eqToIso (by rw [Functor.assoc, hIT]) ≪≫ β' ≪≫
      (eqToIso (by rw [Functor.assoc, hIT])).symm
  let β : (moved ⋙ Stack.labelledTotalInclusion B J) ≅
      (point ⋙ Stack.labelledTotalInclusion B J) :=
    (hTff.whiskeringRight _).preimageIso β''
  have hβT : ∀ x, S.rightOp.map (β.hom.app x) = β''.hom.app x := fun x =>
    NatTrans.congr_app ((hTff.whiskeringRight _).map_preimage β''.hom) x
  have hβTinv : ∀ x, S.rightOp.map (β.inv.app x) = β''.inv.app x := by
    intro x
    apply (cancel_mono (β''.hom.app x)).mp
    conv_rhs => rw [Iso.inv_hom_id_app]
    rw [← hβT x, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
    exact rfl
  have hbase_eqToHom_del : ∀ {a b : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))}
      (h : a = b), (eqToHom h).base =
        eqToHom (congrArg CategoryTheory.Grothendieck.base h) := by
    intro a b h
    cases h
    rfl
  have hbase_eqToHom_groth : ∀ {a b : Pseudofunctor.Grothendieck B} (h : a = b),
      (eqToHom h).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
    intro a b h
    cases h
    rfl
  have hunop_eqToHom : ∀ {a b : (Pseudofunctor.Grothendieck B)ᵒᵖ} (h : a = b),
      (eqToHom h).unop = eqToHom (congrArg Opposite.unop h.symm) := by
    intro a b h
    cases h
    simp
  have hfib_eq : ∀ {d d'} (h : (yonedaGrp.obj G).singleObjSection.toFunctor.obj d =
      (yonedaGrp.obj G).singleObjSection.toFunctor.obj d'),
      (yonedaGrp.obj G).singleObjFiber (eqToHom h) = 1 := by
    intro d d' h
    cases h
    simp
  have hb1 : ∀ x, ∃ h : ((point.op ⋙ SJ).obj (op x)).base = (e₁.obj (op x)).base,
      (iso1.hom.app (op x)).base = eqToHom h :=
    fun x => verticalIso_base_aux (G := G) (B := B) (hBgrp := hgrp)
      (point := point) (test := test) (e₁ := e₁) (h₁ := h₁) (i₁ := i₁) hG hS hsec htestobj hv₁ x
  have htestobjM : ∀ z, test.obj z = (moved.obj z).base := by
    intro z
    haveI := hv₂ z
    exact (CategoryTheory.IsHomLift.codomain_eq
      (Pseudofunctor.CoGrothendieck.forget ((J).toPseudofunctor.comp B)) (𝟙 (test.obj z)) (i₂.hom.app z)).symm
  have hb2 : ∀ x, ∃ h : ((moved.op ⋙ SJ).obj (op x)).base = (e₂.obj (op x)).base,
      (iso2.hom.app (op x)).base = eqToHom h :=
    fun x => verticalIso_base_aux (G := G) (B := B) (hBgrp := hgrp)
      (point := moved) (test := test) (e₁ := e₂) (h₁ := h₂) (i₁ := i₂) hG hS hsec htestobjM hv₂ x
  have hb2inv : ∀ x, ∃ h : (e₂.obj (op x)).base = ((moved.op ⋙ SJ).obj (op x)).base,
      (iso2.inv.app (op x)).base = eqToHom h := by
    intro x
    obtain ⟨h2eq, hb2'⟩ := hb2 x
    refine ⟨h2eq.symm, ?_⟩
    apply (cancel_mono (eqToHom h2eq)).mp
    have h := congrArg (fun f => f.base) (Iso.inv_hom_id_app iso2 (op x))
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
      Pseudofunctor.Grothendieck.categoryStruct_id_base, hb2'] at h
    rw [h, eqToHom_trans]
    exact (eqToHom_refl _ _).symm
  have hmove : ∀ x, (moved.obj x).base = (point.obj x).base :=
    fun x => (htestobjM x).symm.trans (htestobj x)
  have hβcomp2 : ∀ x, β''.hom.app x =
      eqToHom (Functor.congr_obj (by rw [Functor.assoc, hIT] :
        (moved ⋙ Stack.labelledTotalInclusion B J) ⋙ S.rightOp =
          moved ⋙ SJ.rightOp) x) ≫
        ((iso1.hom ≫ translate ≫ iso2.inv).app (op x)).op ≫
      eqToHom (Functor.congr_obj (by rw [Functor.assoc, hIT] :
        (point ⋙ Stack.labelledTotalInclusion B J) ⋙ S.rightOp =
          point ⋙ SJ.rightOp) x).symm := by
    intro x
    simp [β'', β', recIso, tiso]
  have htransport : ∀ {E : Type (u + 1)} [Category E] {a a' b b' : E} (ea : a = a') (eb : b = b')
      (f : a ⟶ b) (g : a' ⟶ b'), f ≍ g → f = eqToHom ea ≫ g ≫ eqToHom eb.symm := by
    intro E _ a a' b b' ea eb f g h
    subst ea
    subst eb
    rw [eq_of_heq h]
    simp
  have htransport_el : ∀ {a a'} (ea : a = a')
      (f : (yonedaGrp.obj G).obj a) (g : (yonedaGrp.obj G).obj a'), f ≍ g →
      f = (eqToHom (congrArg (yonedaGrp.obj G).obj ea.symm)) g := by
    intro a a' ea f g h
    subst ea
    rw [eq_of_heq h]
    simp
  have hobj1 : ∀ w : ((J).toPseudofunctor.comp B).CoGrothendieck,
      ((Stack.labelledTotalInclusion B J).obj w).base.unop.base.unop = w.base :=
    fun w => congrArg (fun t => t.unop.base.unop)
      (Stack.labelledTotalInclusion_obj_base B J w)
  have hbase_eq : ∀ {x' y' : ((J).toPseudofunctor.comp B).CoGrothendieck}
      (φ : (Stack.labelledTotalInclusion B J).obj x' ⟶
        (Stack.labelledTotalInclusion B J).obj y'),
      Stack.labelledArrowBase φ =
        eqToHom (hobj1 x').symm ≫ φ.base.unop.base.unop ≫ eqToHom (hobj1 y') := by
    intro x' y' φ
    exact htransport (hobj1 x').symm (hobj1 y').symm (Stack.labelledArrowBase φ) φ.base.unop.base.unop (Stack.labelledArrowBase_eq φ)
  have hSeq : S = grothSectionFunctor B (unopUnop _) := rfl
  have hφunop : ∀ x, ∃ (A : ((point ⋙ Stack.labelledTotalInclusion B J).obj x).base.unop =
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (x.fiber.snd.1.base)))
      (Bv : (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (x.fiber.snd.1.base)) =
        ((moved ⋙ Stack.labelledTotalInclusion B J).obj x).base.unop),
      (β.hom.app x).base.unop =
        eqToHom A ≫ Stack.singleObjSectionLabel (op (x.fiber.snd.1.base))
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber) ≫ eqToHom Bv := by
    intro x
    obtain ⟨h1eq, hb1'⟩ := hb1 x
    obtain ⟨h2eq, hb2'⟩ := hb2inv x
    refine ⟨(congrArg Opposite.unop
        (Stack.labelledTotalInclusion_obj_base B J (point.obj x))).trans
      (congrArg (fun U => (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
        (hsnd x).symm),
      (congrArg (fun U => (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
        ((hsnd x).trans (hmove x).symm)).trans
      (congrArg Opposite.unop
        (Stack.labelledTotalInclusion_obj_base B J (moved.obj x))).symm, ?_⟩
    have htbase : (translate.app (op x)).base =
        eqToHom (Functor.congr_obj h₁ (op x)) ≫
          Stack.singleObjSectionLabel (op (test.obj x))
            ((yonedaGrp.obj G).map (eqToHom ((htestobj x).trans (hsnd x).symm)).op
              (sliceExtensionActionGroupPoint hG hS x.base x.fiber)) ≫
          eqToHom (Functor.congr_obj h₂ (op x)).symm := by
      apply (cancel_mono (eqToHom (Functor.congr_obj h₂ (op x)))).mp
      have hl := hlabel x
      simp only [Pseudofunctor.Grothendieck.forget_map] at hl
      rw [hl]
      simp [Category.assoc]
    have htrans : eqToHom (congrArg (fun U =>
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
          ((htestobj x).trans (hsnd x).symm)) ≫
        Stack.singleObjSectionLabel (op (x.fiber.snd.1.base))
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber) ≫
        eqToHom ((congrArg (fun U =>
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
          ((htestobj x).trans (hsnd x).symm)).symm) =
      Stack.singleObjSectionLabel (op (test.obj x))
        ((yonedaGrp.obj G).map (eqToHom ((htestobj x).trans (hsnd x).symm)).op
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber)) := by
      have h := HodgeAtoms.HomotopyFixedFiber.eqToHom_label_transport (yonedaGrp.obj G)
        (congrArg Opposite.op ((htestobj x).trans (hsnd x).symm).symm)
        (congrArg (fun U => (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
          ((htestobj x).trans (hsnd x).symm))
        rfl (sliceExtensionActionGroupPoint hG hS x.base x.fiber)
        ((yonedaGrp.obj G).map (eqToHom ((htestobj x).trans (hsnd x).symm)).op
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber))
        (by rw [← eqToHom_op])
      simpa using h
    have hSunop : S.map (β.hom.app x).op = (β''.hom.app x).unop := by
      have h := congrArg Quiver.Hom.unop (hβT x)
      simpa using h
    have hSbase : (β.hom.app x).base.unop =
        eqToHom (Functor.congr_obj (Stack.grothSectionFunctor_forget B (unopUnop _))
          (op ((point ⋙ Stack.labelledTotalInclusion B J).obj x))).symm ≫
          (S.map (β.hom.app x).op).base ≫
        eqToHom (Functor.congr_obj (Stack.grothSectionFunctor_forget B (unopUnop _))
          (op ((moved ⋙ Stack.labelledTotalInclusion B J).obj x))) := by
      have h := htransport (E := CategoryTheory.Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) (Functor.congr_obj (Stack.grothSectionFunctor_forget B (unopUnop _))
          (op ((point ⋙ Stack.labelledTotalInclusion B J).obj x)))
        (Functor.congr_obj (Stack.grothSectionFunctor_forget B (unopUnop _))
          (op ((moved ⋙ Stack.labelledTotalInclusion B J).obj x)))
        (S.map (β.hom.app x).op).base (β.hom.app x).base.unop
        (Stack.grothSectionFunctor_map_base_unopUnop (P := B) (β.hom.app x)).symm
      rw [h]
      simp
    rw [hSbase, hSunop, hβcomp2 x]
    simp [-eqToHom_op, hb1', htbase, hb2', hunop_eqToHom, hbase_eqToHom_groth]
    rw [← htrans]
    simp
  have hβbase : ∀ x, Stack.labelledArrowBase (β.hom.app x) = eqToHom (hmove x) := by
    intro x
    obtain ⟨A, Bv, hφ⟩ := hφunop x
    rw [hbase_eq, hφ]
    simp [hbase_eqToHom_del,
      show (Stack.singleObjSectionLabel (op (x.fiber.snd.1.base))
        (sliceExtensionActionGroupPoint hG hS x.base x.fiber)).base =
        𝟙 (op (x.fiber.snd.1.base)) from rfl]
  have hgmap2 : ∀ {a a' b b'} (ea : a = a') (eb : b = b')
      (p : a = b) (q : a' = b') (x : (yonedaGrp.obj G).obj a) (y : (yonedaGrp.obj G).obj a'),
      x ≍ y → HEq ((eqToHom (congrArg (yonedaGrp.obj G).obj eb))
        ((yonedaGrp.obj G).map (eqToHom p) x)) ((yonedaGrp.obj G).map (eqToHom q) y) := by
    intro a a' b b' ea eb p q x y hxy
    subst ea
    subst eb
    rw [eq_of_heq hxy]
    exact HEq.rfl
  have hβlabel : ∀ x, Stack.labelledArrowLabel (β.hom.app x) =
      (yonedaGrp.obj G).map (eqToHom (hmove x)).op
        ((yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber)) := by
    intro x
    obtain ⟨A, Bv, hφ⟩ := hφunop x
    have hHEq : HEq (Stack.labelledArrowLabel (β.hom.app x))
        ((yonedaGrp.obj G).singleObjFiber (β.hom.app x).base.unop) :=
      Stack.labelledArrowLabel_eq _
    rw [htransport_el (congrArg CategoryTheory.Grothendieck.base
        (congrArg Opposite.unop
          (Stack.labelledTotalInclusion_obj_base B J (moved.obj x)))).symm _ _ hHEq, hφ]
    simp only [CategoryTheory.Functor.singleObjFiber_comp, hfib_eq, hbase_eqToHom_del,
      CategoryTheory.Grothendieck.comp_base, Category.id_comp, map_one,
      CategoryTheory.Functor.singleObjFiber_mk,
      show (Stack.singleObjSectionLabel (op (x.fiber.snd.1.base))
        (sliceExtensionActionGroupPoint hG hS x.base x.fiber)).base =
        𝟙 (op (x.fiber.snd.1.base)) from rfl,
      CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply,
      mul_one, one_mul]
    simp only [← CategoryTheory.comp_apply, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.op_comp, eqToHom_trans, eqToHom_op]
    exact eq_of_heq (hgmap2 (rfl : ((yonedaGrp.obj G).singleObjSection.toFunctor.obj
        (op (x.fiber.snd.1.base))).base = op (x.fiber.snd.1.base))
      (congrArg CategoryTheory.Grothendieck.base
        (congrArg Opposite.unop
          (Stack.labelledTotalInclusion_obj_base B J (moved.obj x)))) _ _ _ _ (HEq.refl _))
  exact ⟨hmove, β, hβbase, hβlabel⟩

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the base and
label of the inverse translation. -/
theorem betaInv_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {point moved : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {β : (moved ⋙ Stack.labelledTotalInclusion B J) ≅
      (point ⋙ Stack.labelledTotalInclusion B J)}
    {hmove : ∀ x, (moved.obj x).base = (point.obj x).base}
    {hsnd : ∀ x, x.fiber.snd.1.base = (point.obj x).base}
    (hβbase : ∀ x, Stack.labelledArrowBase (β.hom.app x) = eqToHom (hmove x))
    (hβlabel : ∀ x, Stack.labelledArrowLabel (β.hom.app x) =
      (yonedaGrp.obj G).map (eqToHom (hmove x)).op
        ((yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber))) :
    (∀ x, Stack.labelledArrowBase (β.inv.app x) = eqToHom (hmove x).symm) ∧
    (∀ x, Stack.labelledArrowLabel (β.inv.app x) =
      (yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
        ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹)) := by
  have hlabel_id : ∀ {w : ((J).toPseudofunctor.comp B).CoGrothendieck},
      Stack.labelledArrowLabel (𝟙 (Stack.labelledTotalInclusion B J |>.obj w)) = 1 := by
    intro w
    have h := Stack.labelledArrowLabel_map (B := B) (P := yonedaGrp.obj G) (𝟙 w)
    rwa [CategoryTheory.Functor.map_id] at h
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h : Stack.labelledArrowBase (β.hom.app x ≫ β.inv.app x) = 𝟙 _ := by
      rw [Iso.hom_inv_id_app]
      have hmap := congrArg Stack.labelledArrowBase
        (CategoryTheory.Functor.map_id (Stack.labelledTotalInclusion B J) (moved.obj x))
      rw [Stack.labelledArrowBase_map] at hmap
      exact hmap.symm
    rw [Stack.labelledArrowBase_comp, hβbase x] at h
    exact (cancel_epi (eqToHom (hmove x))).mp
      (h.trans (by rw [eqToHom_trans, eqToHom_refl]))
  · have h : Stack.labelledArrowLabel (β.hom.app x ≫ β.inv.app x) = 1 := by
      rw [Iso.hom_inv_id_app]
      exact hlabel_id
    rw [Stack.labelledArrowLabel_comp, hβlabel x, hβbase x] at h
    have h' : (yonedaGrp.obj G).map (eqToHom (hmove x)).op
        (Stack.labelledArrowLabel (β.inv.app x)) =
      (yonedaGrp.obj G).map (eqToHom (hmove x)).op
        ((yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
          ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹)) := by
      rw [map_inv, map_inv]
      exact eq_inv_of_mul_eq_one_right h
    calc Stack.labelledArrowLabel (β.inv.app x)
        = (yonedaGrp.obj G).map (eqToHom (hmove x).symm).op
            ((yonedaGrp.obj G).map (eqToHom (hmove x)).op
              (Stack.labelledArrowLabel (β.inv.app x))) := by
          simp only [← CategoryTheory.comp_apply, ← Functor.map_comp,
            ← CategoryTheory.op_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.op_id,
            CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]
      _ = (yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
            ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹) := by
          rw [h']
          simp only [← CategoryTheory.comp_apply, ← Functor.map_comp,
            ← CategoryTheory.op_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.op_id,
            CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the label of
the inverse coherent action translation is the inverse group point. -/
theorem cohInv_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S)) :
    ∀ x, Stack.labelledArrowLabel ((Stack.coherentActionTranslation hG hS).inv.app x) =
      (sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹ := by
  have hlabel_id : ∀ {w : ((J).toPseudofunctor.comp B).CoGrothendieck},
      Stack.labelledArrowLabel (𝟙 (Stack.labelledTotalInclusion B J |>.obj w)) = 1 := by
    intro w
    have h := Stack.labelledArrowLabel_map (B := B) (P := yonedaGrp.obj G) (𝟙 w)
    rwa [CategoryTheory.Functor.map_id] at h
  have hcohbase : ∀ x, Stack.labelledArrowBase
      ((Stack.coherentActionTranslation hG hS).hom.app x) =
      eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x) :=
    fun x => (coherentActionTranslation_base_label_aux hG hS x).1
  have hcohlabel : ∀ x, Stack.labelledArrowLabel
        ((Stack.coherentActionTranslation hG hS).hom.app x) =
      (yonedaGrp.obj G).map (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
        (sliceExtensionActionGroupPoint hG hS x.base x.fiber) :=
    fun x => (coherentActionTranslation_base_label_aux hG hS x).2
  intro x
  have h : Stack.labelledArrowLabel
      ((Stack.coherentActionTranslation hG hS).hom.app x ≫
        (Stack.coherentActionTranslation hG hS).inv.app x) = 1 := by
    rw [Iso.hom_inv_id_app]
    exact hlabel_id
  rw [Stack.labelledArrowLabel_comp, hcohlabel x, hcohbase x] at h
  have h' : (yonedaGrp.obj G).map
        (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
        (Stack.labelledArrowLabel ((Stack.coherentActionTranslation hG hS).inv.app x)) =
      (yonedaGrp.obj G).map
        (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
        ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹) := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_right h
  calc Stack.labelledArrowLabel ((Stack.coherentActionTranslation hG hS).inv.app x)
      = (yonedaGrp.obj G).map (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x).symm).op
          ((yonedaGrp.obj G).map
            (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
            (Stack.labelledArrowLabel ((Stack.coherentActionTranslation hG hS).inv.app x))) := by
        simp only [← CategoryTheory.comp_apply, ← Functor.map_comp,
          ← CategoryTheory.op_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.op_id,
          CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]
    _ = (sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹ := by
        rw [h']
        simp only [← CategoryTheory.comp_apply, ← Functor.map_comp,
          ← CategoryTheory.op_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.op_id,
          CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the composite
translation with the coherent action translation has trivial hom label. -/
theorem thetaHom_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {moved : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {β : (moved ⋙ Stack.labelledTotalInclusion B J) ≅
      ((Pseudofunctor.CoGrothendieck.map
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison _) ⋙ Stack.labelledTotalInclusion B J)}
    {hmove : ∀ x, (moved.obj x).base =
      ((Pseudofunctor.CoGrothendieck.map
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison _).obj x).base}
    (hsnd : ∀ x, x.fiber.snd.1.base =
      ((Pseudofunctor.CoGrothendieck.map
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison _).obj x).base)
    (hβbase : ∀ x, Stack.labelledArrowBase (β.hom.app x) = eqToHom (hmove x))
    (hβlabel : ∀ x, Stack.labelledArrowLabel (β.hom.app x) =
      (yonedaGrp.obj G).map (eqToHom (hmove x)).op
        ((yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber))) :
    ∀ x, Stack.labelledArrowLabel
      (((Stack.coherentActionTranslation hG hS) ≪≫ β.symm).hom.app x) = 1 := by
  obtain ⟨hβinvbase, hβinvlabel⟩ := betaInv_aux (hsnd := hsnd) hG hS hβbase hβlabel
  have hcohbase : ∀ x, Stack.labelledArrowBase
      ((Stack.coherentActionTranslation hG hS).hom.app x) =
      eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x) :=
    fun x => (coherentActionTranslation_base_label_aux hG hS x).1
  have hcohlabel : ∀ x, Stack.labelledArrowLabel
        ((Stack.coherentActionTranslation hG hS).hom.app x) =
      (yonedaGrp.obj G).map (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
        (sliceExtensionActionGroupPoint hG hS x.base x.fiber) :=
    fun x => (coherentActionTranslation_base_label_aux hG hS x).2
  have htr : ∀ {U : Over S} (e : U = U) (y : (yonedaGrp.obj G).obj (op U)),
      (yonedaGrp.obj G).map (eqToHom e).op y = y := by
    intro U e y
    cases e
    simp
  intro x
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [Stack.labelledArrowLabel_comp, hcohlabel x, hcohbase x, hβinvlabel x, ← map_mul]
  have htr2 : (yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
        ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹) =
      (sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹ :=
    htr (U := ((Pseudofunctor.CoGrothendieck.map
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
      sliceExtensionTotalComparison _).obj x).base) (hsnd x).symm
      ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹)
  rw [htr2, mul_inv_cancel, map_one]

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the label of
the inverse coherent action translation, transported to the projection base. -/
theorem cohInvLabel_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S)) :
    ∀ x, Stack.labelledArrowLabel ((Stack.coherentActionTranslation hG hS).inv.app x) =
      (yonedaGrp.obj G).map
        (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x).symm).op
        ((yonedaGrp.obj G).map (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
          ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹)) := by
  intro x
  rw [cohInv_aux hG hS x]
  simp only [← CategoryTheory.comp_apply, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.op_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.op_id,
    CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the transported
group point times the transported inverse group point is trivial. -/
theorem thetaInvHab_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (hsnd : ∀ x, x.fiber.snd.1.base =
      ((Pseudofunctor.CoGrothendieck.map
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison _).obj x).base) :
    ∀ x, (yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
        (sliceExtensionActionGroupPoint hG hS x.base x.fiber) *
      (yonedaGrp.obj G).map
        (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x).symm).op
        ((yonedaGrp.obj G).map (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
          ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹)) = 1 := by
  have htr : ∀ {U : Over S} (e : U = U) (y : (yonedaGrp.obj G).obj (op U)),
      (yonedaGrp.obj G).map (eqToHom e).op y = y := by
    intro U e y
    cases e
    simp
  intro x
  have e1 : (yonedaGrp.obj G).map
        (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x).symm).op
        ((yonedaGrp.obj G).map (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
          ((sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹)) =
      (sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹ := by
    simp only [← CategoryTheory.comp_apply, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.op_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.op_id,
      CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]
  rw [e1]
  have htr2 : (yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
        (sliceExtensionActionGroupPoint hG hS x.base x.fiber) =
      sliceExtensionActionGroupPoint hG hS x.base x.fiber :=
    htr (U := ((Pseudofunctor.CoGrothendieck.map
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
      sliceExtensionTotalComparison _).obj x).base) (hsnd x).symm
      (sliceExtensionActionGroupPoint hG hS x.base x.fiber)
  rw [htr2, mul_inv_cancel]


/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: a composite
of two labelled arrows whose labels are transported group points with trivial product has
trivial label. -/
theorem label_comp_eq_one_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {x' y' z' : ((J).toPseudofunctor.comp B).CoGrothendieck}
    (φ : (Stack.labelledTotalInclusion B J).obj x' ⟶
      (Stack.labelledTotalInclusion B J).obj y')
    (ψ : (Stack.labelledTotalInclusion B J).obj y' ⟶
      (Stack.labelledTotalInclusion B J).obj z')
    {eφ : x'.base = y'.base} {a : (yonedaGrp.obj G).obj (op y'.base)}
    {eψ : y'.base = z'.base} {b : (yonedaGrp.obj G).obj (op z'.base)}
    (hφbase : Stack.labelledArrowBase φ = eqToHom eφ)
    (hφlabel : Stack.labelledArrowLabel φ = (yonedaGrp.obj G).map (eqToHom eφ).op a)
    (hψlabel : Stack.labelledArrowLabel ψ = (yonedaGrp.obj G).map (eqToHom eψ).op b)
    (hab : a * (yonedaGrp.obj G).map (eqToHom eψ).op b = 1) :
    Stack.labelledArrowLabel (φ ≫ ψ) = 1 := by
  rw [Stack.labelledArrowLabel_comp, hφlabel, hφbase, hψlabel, ← map_mul, hab, map_one]

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the composite
translation with the coherent action translation has trivial inv label. -/
theorem thetaInv_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {moved : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {β : (moved ⋙ Stack.labelledTotalInclusion B J) ≅
      ((Pseudofunctor.CoGrothendieck.map
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison _) ⋙ Stack.labelledTotalInclusion B J)}
    {hmove : ∀ x, (moved.obj x).base =
      ((Pseudofunctor.CoGrothendieck.map
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison _).obj x).base}
    (hsnd : ∀ x, x.fiber.snd.1.base =
      ((Pseudofunctor.CoGrothendieck.map
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison _).obj x).base)
    (hcohbase : ∀ x, Stack.labelledArrowBase
      ((Stack.coherentActionTranslation hG hS).hom.app x) =
      eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x))
    (hcohlabel : ∀ x, Stack.labelledArrowLabel
          ((Stack.coherentActionTranslation hG hS).hom.app x) =
        (yonedaGrp.obj G).map (eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x)).op
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber))
    (hcohinvlabel : ∀ x, Stack.labelledArrowLabel
        ((Stack.coherentActionTranslation hG hS).inv.app x) =
      (sliceExtensionActionGroupPoint hG hS x.base x.fiber)⁻¹)
    (hβbase : ∀ x, Stack.labelledArrowBase (β.hom.app x) = eqToHom (hmove x))
    (hβlabel : ∀ x, Stack.labelledArrowLabel (β.hom.app x) =
      (yonedaGrp.obj G).map (eqToHom (hmove x)).op
        ((yonedaGrp.obj G).map (eqToHom (hsnd x).symm).op
          (sliceExtensionActionGroupPoint hG hS x.base x.fiber))) :
    ∀ x, Stack.labelledArrowLabel
      (((Stack.coherentActionTranslation hG hS) ≪≫ β.symm).inv.app x) = 1 := by
  intro x
  have h := label_comp_eq_one_aux (β.hom.app x) ((Stack.coherentActionTranslation hG hS).inv.app x)
    (hβbase x) (hβlabel x) (cohInvLabel_aux hG hS x) (thetaInvHab_aux hG hS hsnd x)
  exact h



/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: a labelled
arrow with trivial label comes from the restricted total category. -/
theorem dmAction_h1a_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {cohF smulF : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {θhom : ∀ x, (Stack.labelledTotalInclusion B J).obj (cohF.obj x) ⟶
      (Stack.labelledTotalInclusion B J).obj (smulF.obj x)}
    (hθlabel : ∀ x, Stack.labelledArrowLabel (θhom x) = 1) :
    ∀ x, ∃ f : cohF.obj x ⟶ smulF.obj x,
      f.base = Stack.labelledArrowBase (θhom x) ∧
        (Stack.labelledTotalInclusion B J).map f = θhom x := by
  intro x
  exact Stack.exists_labelledTotalInclusion_map_eq_of_label _ (hθlabel x)

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the hom
component of the composite translation lifts the identity on bases. -/
theorem dmAction_h1_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {cohF smulF projF : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {β : (smulF ⋙ Stack.labelledTotalInclusion B J) ≅
      (projF ⋙ Stack.labelledTotalInclusion B J)}
    {hmove : ∀ x, (smulF.obj x).base = (projF.obj x).base}
    {θhom : ∀ x, (Stack.labelledTotalInclusion B J).obj (cohF.obj x) ⟶
      (Stack.labelledTotalInclusion B J).obj (smulF.obj x)}
    (hcoh_eq : ∀ x, (cohF.obj x).base = (projF.obj x).base)
    (hθbase : ∀ x, Stack.labelledArrowBase (θhom x) =
      eqToHom ((hcoh_eq x).trans (hmove x).symm))
    (hθlabel : ∀ x, Stack.labelledArrowLabel (θhom x) = 1)
    (hcoh_left : ∀ x, (cohF.obj x).base.left = x.base) :
    ∀ x, ∃ f : cohF.obj x ⟶ smulF.obj x,
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
        ((J).toPseudofunctor.comp B)).IsHomLift (𝟙 x.base) f ∧
        (Stack.labelledTotalInclusion B J).map f = θhom x := by
  intro x
  obtain ⟨f, hfbase, hfmap⟩ := dmAction_h1a_aux (θhom := θhom) hG hS hθlabel x
  refine ⟨f, ?_, hfmap⟩
  have hfbase' : f.base = eqToHom ((hcoh_eq x).trans (hmove x).symm) :=
    hfbase.trans (hθbase x)
  have ha : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
      ((J).toPseudofunctor.comp B)).obj (cohF.obj x) = x.base :=
    hcoh_left x
  have hb : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
      ((J).toPseudofunctor.comp B)).obj (smulF.obj x) = x.base :=
    ((congrArg Over.left (hmove x)).trans (congrArg Over.left (hcoh_eq x).symm)).trans
      (hcoh_left x)
  apply CategoryTheory.IsHomLift.of_fac'
    (p := HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
      ((J).toPseudofunctor.comp B))
    (𝟙 x.base) f ha hb
  show f.base.left = eqToHom ha ≫ 𝟙 x.base ≫ eqToHom hb.symm
  rw [hfbase', over_eqToHom_left_congr, Category.id_comp, eqToHom_trans]

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the inv
component of the composite translation comes from the restricted total category. -/
theorem dmAction_h2_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {cohF smulF : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {θinv : ∀ x, (Stack.labelledTotalInclusion B J).obj (smulF.obj x) ⟶
      (Stack.labelledTotalInclusion B J).obj (cohF.obj x)}
    (hθinvlabel : ∀ x, Stack.labelledArrowLabel (θinv x) = 1) :
    ∀ x, ∃ f : smulF.obj x ⟶ cohF.obj x,
      (Stack.labelledTotalInclusion B J).map f = θinv x :=
  fun x => ⟨Classical.choose (Stack.exists_labelledTotalInclusion_map_eq_of_label _
      (hθinvlabel x)),
    (Classical.choose_spec (Stack.exists_labelledTotalInclusion_map_eq_of_label _
      (hθinvlabel x))).2⟩

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the second
component of a product point is the projection point. -/
theorem proj_snd_base_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S)) :
    ∀ x : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck,
      x.fiber.snd.1.base =
        ((Pseudofunctor.CoGrothendieck.map
          (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
          sliceExtensionTotalComparison _).obj x).base := by
  intro x
  obtain ⟨V, w⟩ := x
  rfl


/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: from the
moved translation iso, the two components of the composite translation. -/
theorem dmAction_final_aux
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {cohF smulF projF : (groupSchemeActionProduct G.X
        (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X.toSchPseudofunctor.CoGrothendieck ⥤
      ((J).toPseudofunctor.comp B).CoGrothendieck}
    {act : DmStackGroupAction (G := G.X)
      (OnBase (⟨(J).toPseudofunctor.comp B, hG, hS⟩ : FppfSliceStack S)).X
      (OnBase (⟨(J).toPseudofunctor.comp B, hG, hS⟩ : FppfSliceStack S)).toBase}
    {β : (smulF ⋙ Stack.labelledTotalInclusion B J) ≅
      (projF ⋙ Stack.labelledTotalInclusion B J)}
    {hmove : ∀ x, (smulF.obj x).base = (projF.obj x).base}
    {cohIso : (cohF ⋙ Stack.labelledTotalInclusion B J) ≅
      (projF ⋙ Stack.labelledTotalInclusion B J)}
    {θ : (cohF ⋙ Stack.labelledTotalInclusion B J) ≅
      (smulF ⋙ Stack.labelledTotalInclusion B J)}
    (hθhom : ∀ x, θ.hom.app x = cohIso.hom.app x ≫ β.inv.app x)
    (hθinv : ∀ x, θ.inv.app x = β.hom.app x ≫ cohIso.inv.app x)
    (hcoh_eq : ∀ x, (cohF.obj x).base = (projF.obj x).base)
    (hθbase : ∀ x, Stack.labelledArrowBase (θ.hom.app x) =
      eqToHom ((hcoh_eq x).trans (hmove x).symm))
    (hθlabel : ∀ x, Stack.labelledArrowLabel (θ.hom.app x) = 1)
    (hθinvlabel : ∀ x, Stack.labelledArrowLabel (θ.inv.app x) = 1)
    (hcoh_left : ∀ x, (cohF.obj x).base.left = x.base) :
    ∃ θ : (cohF ⋙ Stack.labelledTotalInclusion B J) ≅
        (smulF ⋙ Stack.labelledTotalInclusion B J),
      (∀ x, ∃ f : cohF.obj x ⟶ smulF.obj x,
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
          ((J).toPseudofunctor.comp B)).IsHomLift (𝟙 x.base) f ∧
          (Stack.labelledTotalInclusion B J).map f = θ.hom.app x) ∧
      (∀ x, ∃ f : smulF.obj x ⟶ cohF.obj x,
        (Stack.labelledTotalInclusion B J).map f = θ.inv.app x) := by
  refine ⟨θ, ?_, ?_⟩
  · exact dmAction_h1_aux (B := B) (cohF := cohF) (smulF := smulF) (projF := projF)
      (β := β) (hmove := hmove) (θhom := fun x => θ.hom.app x) hG hS hcoh_eq hθbase hθlabel hcoh_left
  · exact dmAction_h2_aux (B := B) (cohF := cohF) (smulF := smulF)
      (θinv := fun x => θ.inv.app x) hG hS hθinvlabel

/-- The two component lifts give an isomorphism of the action morphisms. -/
theorem nonempty_of_labelled_components
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (X : StackInGroupoids.{u})
    (α β : StackInGroupoids.Hom X (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS).X) :
    let cohF := Pseudofunctor.CoGrothendieck.map α ⋙
      sliceExtensionTotalComparison ((J).toPseudofunctor.comp B)
    let smulF := Pseudofunctor.CoGrothendieck.map β ⋙
      sliceExtensionTotalComparison ((J).toPseudofunctor.comp B)
    (∃ θ : (cohF ⋙ Stack.labelledTotalInclusion B J) ≅
        (smulF ⋙ Stack.labelledTotalInclusion B J),
      (∀ x, ∃ f : cohF.obj x ⟶ smulF.obj x,
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
          ((J).toPseudofunctor.comp B)).IsHomLift (𝟙 x.base) f ∧
          (Stack.labelledTotalInclusion B J).map f = θ.hom.app x) ∧
      (∀ x, ∃ f : smulF.obj x ⟶ cohF.obj x,
        (Stack.labelledTotalInclusion B J).map f = θ.inv.app x)) →
    Nonempty (Cell(X, (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS).X; α, β)) := by
  intro cohF smulF hh
  refine hh.elim fun θ hθ => ?_
  exact ⟨(Stack.exists_strongTransIso_of_faithful (X := X.toSchPseudofunctor)
    (Z := (J).toPseudofunctor.comp B) (Stack.labelledTotalInclusion B J) α β θ hθ.1 hθ.2).choose⟩

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the case of a
coherent action given by its underlying pseudofunctor. -/
theorem dmActionRealizesCoherentAction_nonempty_actionMapCell_aux
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hB : (J).toPseudofunctor.comp B = F)
    (act : DmStackGroupAction (G := G.X)
      (OnBase (⟨F, hG, hS⟩ : FppfSliceStack S)).X (OnBase (⟨F, hG, hS⟩ : FppfSliceStack S)).toBase)
    (h : DmActionRealizesCoherentAction (X := (⟨F, hG, hS⟩ : FppfSliceStack S)) act ⟨B, hB⟩) :
    Nonempty (Cell((groupSchemeActionProduct G.X (OnBase (⟨F, hG, hS⟩ : FppfSliceStack S))).X,
      (OnBase (⟨F, hG, hS⟩ : FppfSliceStack S)).X;
      (coherentActionMorphism ⟨B, hB⟩).left, act.smul)) := by
  subst hB
  refine ((dmActionRealizesCoherentAction_iff act ⟨B, rfl⟩).mp h).elim fun e₁ he =>
    he.elim fun e₂ he => he.elim fun h₁ he => he.elim fun h₂ he =>
    he.elim fun i₁ he => he.elim fun i₂ he => he.elim fun translate ht => ?_
  refine (exists_movedTranslation_aux (G := G) (B := B) hG hS (e₁ := e₁) (e₂ := e₂)
    (h₁ := h₁) (h₂ := h₂) (i₁ := i₁) (i₂ := i₂) (translate := translate)
    rfl (proj_snd_base_aux hG hS) ht.1 ht.2.1 ht.2.2).elim fun hmove hb =>
      hb.elim fun β hβ => ?_
  have hβbase := hβ.1
  have hβlabel := hβ.2
  have hcoh_eq := (coherentActionTranslation_base_eq_left_aux (B := B) hG hS).1
  have hcoh_left := (coherentActionTranslation_base_eq_left_aux (B := B) hG hS).2
  have hcohbase : ∀ x, Stack.labelledArrowBase
      ((Stack.coherentActionTranslation hG hS).hom.app x) =
      eqToHom ((coherentActionTranslation_base_eq_left_aux hG hS).1 x) :=
    fun x => (coherentActionTranslation_base_label_aux hG hS x).1
  have hβinvbase := (betaInv_aux (B := B) (β := β) (hmove := hmove)
    (hsnd := proj_snd_base_aux hG hS) hG hS hβbase hβlabel).1
  have hθbase : ∀ x, Stack.labelledArrowBase
      (((Stack.coherentActionTranslation hG hS) ≪≫ β.symm).hom.app x) =
      eqToHom ((hcoh_eq x).trans (hmove x).symm) := by
    intro x
    show Stack.labelledArrowBase ((Stack.coherentActionTranslation hG hS).hom.app x ≫
      β.inv.app x) = _
    rw [Stack.labelledArrowBase_comp, hcohbase x, hβinvbase x, eqToHom_trans]
  have hθlabel := thetaHom_aux (B := B) (β := β) (hmove := hmove) hG hS (proj_snd_base_aux hG hS) hβbase hβlabel
  have hθinvlabel := thetaInv_aux (B := B) (β := β) (hmove := hmove) hG hS (proj_snd_base_aux hG hS)
    (fun x => (coherentActionTranslation_base_label_aux hG hS x).1)
    (fun x => (coherentActionTranslation_base_label_aux hG hS x).2)
    (cohInv_aux hG hS) hβbase hβlabel
  rw [coherentActionMorphism_left]
  refine nonempty_of_labelled_components (G := G) (B := B) hG hS
    (groupSchemeActionProduct G.X (StackOver.ofSlice ((J).toPseudofunctor.comp B) hG hS)).X
    (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) act.smul ?_
  exact dmAction_final_aux (G := G) (B := B)
    (act := act) (β := β) (hmove := hmove)
    (cohF := (Pseudofunctor.CoGrothendieck.map
      (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ⋙
      sliceExtensionTotalComparison ((J).toPseudofunctor.comp B)))
    (smulF := (Pseudofunctor.CoGrothendieck.map act.smul ⋙
      sliceExtensionTotalComparison ((J).toPseudofunctor.comp B)))
    (projF := (Pseudofunctor.CoGrothendieck.map
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
      sliceExtensionTotalComparison _))
    (cohIso := Stack.coherentActionTranslation hG hS)
    (θ := Stack.coherentActionTranslation hG hS ≪≫ β.symm)
    hG hS (fun x => rfl) (fun x => rfl) hcoh_eq hθbase hθlabel hθinvlabel hcoh_left

end HodgeAtoms
