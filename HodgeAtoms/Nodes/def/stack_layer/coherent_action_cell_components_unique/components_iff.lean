module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.formula
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.prescribed_components
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points

/-!
# The prescribed components in the labelled total category

The components prescribed for the equivariance cell hold exactly if the cell satisfies the identity
in the labelled total category.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- The group component of a point of the action product, as a label over the image of the point
under the projection in the total category. -/
noncomputable abbrev actionPointLabel {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S)) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    (yonedaGrp.obj G).obj (op (pointTotal
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) V z).base) :=
  sliceExtensionActionGroupPoint hG hS V z

/-- The translation at a point is the arrow with the label of the point, in the total category. -/
private theorem coherentActionTranslation_labelArrow {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S)) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    ∃ h : pointTotal (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) V z =
      ⟨(pointTotal
          (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) V z).base,
        (B.map (singleObjSectionLabel (op (pointTotal
          (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) V z).base)
            (actionPointLabel hG hS V z)).toLoc).toFunctor.obj (pointTotal
              (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) V z).fiber⟩,
      (coherentActionTranslation hG hS).hom.app ⟨V, z⟩ =
        (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).map (eqToHom h) ≫
          labelArrow B (actionPointLabel hG hS V z) (pointTotal
            (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) V z).fiber :=
  coherentActionTranslation_app hG hS V z

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {B A : LocallyDiscrete
    (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
  (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid
    (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
  (hSY : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
    (Scheme.fppfTopology.over S))
  (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid
    (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).obj ⟨U⟩))
  (hSX : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).IsStack
    (Scheme.fppfTopology.over S))
  (α : B ⟶ A) (i : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
  (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A) ≅
    sliceExtensionTotalComparison
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) ⋙
      CoGrothendieck.map ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  (vertical : ∀ z, (CoGrothendieck.forget
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A)).IsHomLift
    (𝟙 ((sliceExtensionTotalComparison
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).obj z).base)
    (e.hom.app z))

/-- The prescribed components, for any two maps from the action products. -/
abbrev ComponentsAt
    (aY : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor)
    (aX : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor)
    (cell : aY ≫ i.left ≅ (groupSchemeActionProductMap G.X i).left ≫ aX) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj
      ⟨op V⟩) : Prop :=
  CellComponentsAt α e aY (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY))
    cell V z (actionPointLabel hGY hSY V z)

/-- The labels of a point and of its image agree when they are labels over the same object. -/
private theorem actionPointLabel_productMap_heq (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj
      ⟨op V⟩)
    (h : (pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)) V
        (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z)).base =
      (pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY))
        V z).base) :
    HEq (actionPointLabel hGX hSX V
        (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z))
      (actionPointLabel hGY hSY V z) :=
  sliceExtensionActionGroupPoint_productMap_heq (X := ⟨_, hGX, hSX⟩) (Y := ⟨_, hGY, hSY⟩) i z h

include vertical in
/-- At a point, the prescribed components hold exactly if the cell satisfies the identity in the
labelled total category. -/
theorem componentsAt_iff
    (cell : (coherentActionSliceMorphism hGY hSY ⟨B, rfl⟩ ≫ i.left :
        (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
          (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor) ≅
      (groupSchemeActionProductMap G.X i).left ≫ coherentActionSliceMorphism hGX hSX ⟨A, rfl⟩)
    (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    ComponentsAt hGY hSY hGX hSX α i e (coherentActionSliceMorphism hGY hSY ⟨B, rfl⟩)
        (coherentActionSliceMorphism hGX hSX ⟨A, rfl⟩) cell V z ↔
      EquivarianceCellIdentityAt α e (productMapSndCell hGY hSY hGX hSX i)
        (coherentActionTranslation hGY hSY) (coherentActionTranslation hGX hSX) cell V z :=
  cellComponentsAt_iff α e vertical
    (actY := coherentActionSliceMorphism hGY hSY ⟨B, rfl⟩)
    (prY := groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY))
    (actX := coherentActionSliceMorphism hGX hSX ⟨A, rfl⟩)
    (prX := groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX))
    (j := (groupSchemeActionProductMap G.X i).left)
    (groupSchemeActionProductMap_projections G.X i).2.symm
    (coherentActionTranslation hGY hSY) (coherentActionTranslation hGX hSX) cell V z
    (actionPointLabel hGY hSY V z) (coherentActionTranslation_labelArrow hGY hSY V z)
    (actionPointLabel hGX hSX V
      (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z))
    (coherentActionTranslation_labelArrow hGX hSX V
      (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z))
    (actionPointLabel_productMap_heq hGY hSY hGX hSX i V z)

end HodgeAtoms.Stack
