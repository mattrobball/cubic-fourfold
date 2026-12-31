module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.translation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.points
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.labels
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.action_map_cell

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The action map of a coherent action restricted along a homomorphism of groups is the change of
groups followed by the action map of the original action. -/
theorem exists_restrictGroup_actionMapCell {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G ⟶ T)
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :
    Nonempty (Cell((groupSchemeActionProduct G.X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism (A.restrictGroup (yonedaGrp.map ρ))).left,
      (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X)).vcomp
        (coherentActionMorphism A).left)) := by
  have key : ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S))
      (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F),
      Nonempty (Cell((groupSchemeActionProduct G.X (OnBase (⟨F, hG, hS⟩ : FppfSliceStack S))).X,
        (OnBase (⟨F, hG, hS⟩ : FppfSliceStack S)).X;
        (coherentActionMorphism (X := ⟨F, hG, hS⟩)
          (A.restrictGroup (yonedaGrp.map ρ))).left,
        (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase (⟨F, hG, hS⟩ : FppfSliceStack S))).vcomp
          (coherentActionMorphism (X := ⟨F, hG, hS⟩) A).left)) := by
    intro F hG hS A
    obtain ⟨B, hB⟩ := A
    subst hB
    obtain ⟨t₁, ht₁⟩ := exists_restrictedTranslation ρ hG hS
      (((⟨B, rfl⟩ : CoherentGroupPresheafAction (yonedaGrp.obj T) ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.comp B))).restrictGroup (yonedaGrp.map ρ)) rfl
      (act := coherentActionSliceMorphism hG hS
        (((⟨B, rfl⟩ : CoherentGroupPresheafAction (yonedaGrp.obj T) ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.comp B))).restrictGroup (yonedaGrp.map ρ)))
      (pr := groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS))
      rfl rfl
      (fun V z => (yonedaGrp.map ρ).app (op z.snd.1.base)
        (sliceExtensionActionGroupPoint hG hS V z))
      (fun V z => HEq.rfl)
    let M₁ : LabelledActionMap B
        (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor :=
      ⟨coherentActionSliceMorphism hG hS (((⟨B, rfl⟩ : CoherentGroupPresheafAction (yonedaGrp.obj T) ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.comp B))).restrictGroup (yonedaGrp.map ρ)),
        groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS), t₁,
        fun V z => (yonedaGrp.map ρ).app (op z.snd.1.base)
          (sliceExtensionActionGroupPoint hG hS V z), ht₁⟩
    let M₂ : LabelledActionMap B
        (groupSchemeActionProduct T.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor :=
      ⟨coherentActionSliceMorphism hG hS ⟨B, rfl⟩,
        groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hG hS),
        coherentActionTranslation hG hS,
        fun V z => sliceExtensionActionGroupPoint hG hS V z,
        coherentActionTranslation_app hG hS⟩
    have hq : (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) =
        (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hG hS)) ≫
          (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hG hS)) :=
      (groupSchemeActionProductChangeGroup_snd ρ.hom.hom _).symm
    have hl : LabelsAgree (T := T) (B := B)
        (f₁ := groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS))
        (f₂ := groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hG hS))
        (groupSchemeActionProductChangeGroup ρ.hom.hom
        (StackOver.ofSlice _ hG hS))
        (fun V z => (yonedaGrp.map ρ).app (op z.snd.1.base)
          (sliceExtensionActionGroupPoint hG hS V z) :
          ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
              (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩),
            (yonedaGrp.obj T).obj (op (pointTotal
              (groupSchemeActionProjectionPseudofunctor G.X
                (StackOver.ofSlice _ hG hS)) V z).base))
        (fun V z => sliceExtensionActionGroupPoint hG hS V z :
          ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
              (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩),
            (yonedaGrp.obj T).obj (op (pointTotal
              (groupSchemeActionProjectionPseudofunctor T.X
                (StackOver.ofSlice _ hG hS)) V z).base)) := by
      intro V z b β β' hβ hβ'
      exact sliceExtensionActionGroupPoint_changeGroup ρ ⟨_, hG, hS⟩ z β β' hβ hβ'
    obtain ⟨w, -⟩ := M₁.exists_cell M₂ hq hl
    rw [coherentActionMorphism_left, coherentActionMorphism_left]
    exact ⟨w⟩
  exact key X.property.1 X.property.2 A

/-- An action map which realizes a coherent action is isomorphic to the action map of the coherent
action. -/
theorem DmActionRealizesCoherentAction.nonempty_actionMapCell {S : Scheme.{u}} {G : Grp (Over S)}
    {X : FppfSliceStack S}
    {act : DmStackGroupAction (G := G.X) (OnBase X).X (OnBase X).toBase}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (h : DmActionRealizesCoherentAction act A) :
    Nonempty (Cell((groupSchemeActionProduct G.X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism A).left, act.smul)) :=
  dmActionRealizesCoherentAction_nonempty_actionMapCell_aux X.property.1 X.property.2
    A.restrict act h

end HodgeAtoms
