module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.equivariance_cell
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points

/-!
# The equivariance cell in the labelled total category

The components prescribed for the equivariance cell of a map of stacks with coherent actions are
expressed by one identity in the labelled total category. There the identity determines the cell,
and the cell exists because both sides have the same group label.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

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

/-- The comparison `pr ≫ i ≅ (1 × i) ≫ pr` of the second projections. -/
noncomputable abbrev productMapSndCell :
    (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY) ≫ i.left :
      (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor) ≅
      (groupSchemeActionProductMap G.X i).left ≫
        groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX) :=
  eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm

/-- The identity that the component of the equivariance cell at a point satisfies in the labelled
total category. -/
abbrev EquivarianceCellFormula
    (cell : (coherentActionSliceMorphism hGY hSY ⟨B, rfl⟩ ≫ i.left :
        (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
          (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor) ≅
      (groupSchemeActionProductMap G.X i).left ≫ coherentActionSliceMorphism hGX hSX ⟨A, rfl⟩) :
    Prop :=
  ∀ (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj
      ⟨op V⟩),
    EquivarianceCellIdentityAt α e (productMapSndCell hGY hSY hGX hSX i)
      (coherentActionTranslation hGY hSY) (coherentActionTranslation hGX hSX) cell V z

include vertical in
/-- The equivariance cell exists. -/
theorem exists_equivarianceCellFormula :
    ∃ cell, EquivarianceCellFormula hGY hSY hGX hSX α i e cell :=
  exists_equivariance_cell α e vertical (productMapSndCell hGY hSY hGX hSX i)
    (coherentActionTranslation hGY hSY) (coherentActionTranslation hGX hSX)
    (fun V z => sliceExtensionActionGroupPoint hGY hSY V z)
    (fun V z => (hasVerticalLabel_iff _ _ _).mpr ⟨coherentActionTranslation_base hGY hSY V z,
      _, coherentActionTranslation_base hGY hSY V z, coherentActionTranslation_label hGY hSY V z⟩)
    (fun V z => sliceExtensionActionGroupPoint hGX hSX V z)
    (fun V z => (hasVerticalLabel_iff _ _ _).mpr ⟨coherentActionTranslation_base hGX hSX V z,
      _, coherentActionTranslation_base hGX hSX V z, coherentActionTranslation_label hGX hSX V z⟩)
    (fun _ z _ β β' hβ hβ' => sliceExtensionActionGroupPoint_productMap
      (X := ⟨_, hGX, hSX⟩) (Y := ⟨_, hGY, hSY⟩) i z β β' hβ hβ')

/-- The identity determines the equivariance cell. -/
theorem EquivarianceCellFormula.unique {cell cell'}
    (h : EquivarianceCellFormula hGY hSY hGX hSX α i e cell)
    (h' : EquivarianceCellFormula hGY hSY hGX hSX α i e cell') : cell = cell' := by
  refine cellTotal_ext (labelledTotalInclusion A (yonedaGrp.obj G).singleObjSection.toFunctor)
    _ _ fun V z => ?_
  exact (cancel_mono ((coherentActionTranslation hGX hSX).hom.app
    ⟨V, ((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z⟩)).mp
      ((h V z).trans (h' V z).symm)

end HodgeAtoms.Stack
