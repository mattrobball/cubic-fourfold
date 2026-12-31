module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w uI vI

/-- Conjugate each map by the chosen representations and take the induced map of
presheaves. The pseudofunctor comparison maps induce equalities of maps of
presheaves, giving an ordinary functor into the chosen full subcategory. -/
@[blueprint "strictify_represented_diagram"]
def strictifyRepresentedDiagram {C : Type u} [Category.{v} C]
    {I : Type uI} [Category.{vI} I] {P : ObjectProperty (Cᵒᵖ ⥤ Type w)}
    (F : LocallyDiscrete I ⥤ᵖ (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}))
    (A : I → P.FullSubcategory)
    (e : ∀ i : I, Bicategory.Equivalence (F.obj ⟨i⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (A i).obj)) :
    I ⥤ P.FullSubcategory where
  obj := A
  map {i j} f := ObjectProperty.homMk
    (homOfStrongTrans ((e i).inv ≫ F.map f.toLoc ≫ (e j).hom))
  map_id i := by
    apply ObjectProperty.hom_ext
    change homOfStrongTrans ((e i).inv ≫ F.map (𝟙 i).toLoc ≫ (e i).hom) = 𝟙 _
    rw [← homOfStrongTrans_functorial.1 (A i).obj]
    apply homOfStrongTrans_functorial.2.2
    calc
      _ ≅ (e i).inv ≫ (𝟙 (F.obj ⟨i⟩) ≫ (e i).hom) :=
        whiskerLeftIso _ (whiskerRightIso (F.mapId ⟨i⟩) _)
      _ ≅ (e i).inv ≫ (e i).hom := whiskerLeftIso _ (Bicategory.leftUnitor _)
      _ ≅ _ := (e i).counit
  map_comp {i j k} f g := by
    apply ObjectProperty.hom_ext
    change homOfStrongTrans ((e i).inv ≫ F.map (f ≫ g).toLoc ≫ (e k).hom) =
      homOfStrongTrans ((e i).inv ≫ F.map f.toLoc ≫ (e j).hom) ≫
        homOfStrongTrans ((e j).inv ≫ F.map g.toLoc ≫ (e k).hom)
    rw [← homOfStrongTrans_functorial.2.1]
    apply homOfStrongTrans_functorial.2.2
    calc
      _ ≅ (e i).inv ≫ ((F.map f.toLoc ≫ F.map g.toLoc) ≫ (e k).hom) :=
        whiskerLeftIso _ (whiskerRightIso (F.mapComp f.toLoc g.toLoc) _)
      _ ≅ (e i).inv ≫ F.map f.toLoc ≫ F.map g.toLoc ≫ (e k).hom :=
        whiskerLeftIso _ (Bicategory.associator _ _ _)
      _ ≅ (e i).inv ≫ F.map f.toLoc ≫ ((e j).hom ≫ (e j).inv) ≫
          F.map g.toLoc ≫ (e k).hom :=
        whiskerLeftIso _ (whiskerLeftIso _ ((Bicategory.leftUnitor _).symm ≪≫
          whiskerRightIso (e j).unit _))
      _ ≅ (e i).inv ≫ F.map f.toLoc ≫ (e j).hom ≫
          (e j).inv ≫ F.map g.toLoc ≫ (e k).hom :=
        whiskerLeftIso _ (whiskerLeftIso _ (Bicategory.associator _ _ _))
      _ ≅ _ :=
        whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫ (Bicategory.associator _ _ _).symm

end HodgeAtoms.Stack
