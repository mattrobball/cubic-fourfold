module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option quotPrecheck false in
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

variable {S : Scheme.{u}} {G : Grp (Over S)} {Y X : FppfSliceStack S}
  (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (α : B.action ⟶ A.action) (i : StackOver.Hom (OnBase Y) (OnBase X))

variable (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
    sliceExtensionTotalComparison Y.val ⋙ CoGrothendieck.map (show Y.val ⟶ X.val from B.restrict ▸ A.restrict ▸
  (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
    (𝟙 ((sliceExtensionTotalComparison Y.val).obj z).base) (e.hom.app z))

/-- The statement for the underlying maps of the two action morphisms. -/
private theorem existsUnique_componentsAt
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
        CoGrothendieck.map
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).obj z).base)
      (e.hom.app z))
    {aY : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor}
    (haY : aY = coherentActionSliceMorphism hGY hSY ⟨B, rfl⟩)
    {aX : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor}
    (haX : aX = coherentActionSliceMorphism hGX hSX ⟨A, rfl⟩) :
    ∃! cell : aY ≫ i.left ≅ (groupSchemeActionProductMap G.X i).left ≫ aX,
      ∀ V z, ComponentsAt hGY hSY hGX hSX α i e aY aX cell V z := by
  subst haY haX
  obtain ⟨cell, h⟩ := exists_equivarianceCellFormula hGY hSY hGX hSX α i e vertical
  refine ⟨cell, fun V z => (componentsAt_iff hGY hSY hGX hSX α i e vertical cell V z).mpr (h V z),
    fun cell' h' => ?_⟩
  exact EquivarianceCellFormula.unique hGY hSY hGX hSX α i e
    (fun V z => (componentsAt_iff hGY hSY hGX hSX α i e vertical cell' V z).mp (h' V z)) h

/-- The statement for stacks given by their underlying pseudofunctors. -/
private theorem existsUnique_hasComponents
    {Y X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Y.obj ⟨U⟩)) (hSY : Y.IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨U⟩)) (hSX : X.IsStack (Scheme.fppfTopology.over S))
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X) (α : B.action ⟶ A.action)
    (i : StackOver.Hom (StackOver.ofSlice Y hGY hSY) (StackOver.ofSlice X hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X ≅
      sliceExtensionTotalComparison Y ⋙ CoGrothendieck.map
        (show Y ⟶ X from B.restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison Y).obj z).base) (e.hom.app z)) :
    ∃! cell, HasCoherentActionCellComponents (Y := ⟨Y, hGY, hSY⟩) (X := ⟨X, hGX, hSX⟩)
      B A α i e cell := by
  obtain ⟨B, hB⟩ := B
  subst hB
  obtain ⟨A, hA⟩ := A
  subst hA
  exact (existsUnique_congr fun cell =>
    hasCoherentActionCellComponents_iff hGY hSY hGX hSX α i e cell).mpr
      (existsUnique_componentsAt hGY hSY hGX hSX α i e vertical
        (coherentActionMorphism_left (X := ⟨_, hGY, hSY⟩) ⟨B, rfl⟩)
        (coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) ⟨A, rfl⟩))

include vertical

/-- The labelled naturality isomorphisms, transported by the chosen comparison, assemble
into a unique invertible modification on the product stack. -/
@[blueprint "coherent_action_cell_components_unique"]
theorem coherentActionCellComponentsUnique :
    ∃! cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor)
      (G := (OnBase X).X.toSchPseudofunctor))
    ((coherentActionMorphism B).left.vcomp i.left)
    ((groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism A).left),
      HasCoherentActionCellComponents B A α i e cell :=
  existsUnique_hasComponents Y.property.1 Y.property.2 X.property.1 X.property.2 B A α i e vertical

end HodgeAtoms.Stack
