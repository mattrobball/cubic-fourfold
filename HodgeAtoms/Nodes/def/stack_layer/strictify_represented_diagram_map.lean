module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram

@[expose] public noncomputable section

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w uI vI

/-- Conjugating the components and passing to presheaves gives a natural
transformation of the represented diagrams using the invertible naturality squares. -/
@[blueprint "strictify_represented_diagram_map"]
def strictifyRepresentedDiagramMap {C : Type u} [Category.{v} C]
    {I : Type uI} [Category.{vI} I] {P : ObjectProperty (Cᵒᵖ ⥤ Type w)}
    {F G : LocallyDiscrete I ⥤ᵖ (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1})}
    (component : ∀ i : I, F.obj ⟨i⟩ ⟶ G.obj ⟨i⟩)
    (square : ∀ {i j : I} (f : i ⟶ j),
      F.map f.toLoc ≫ component j ≅ component i ≫ G.map f.toLoc)
    {A B : I → P.FullSubcategory}
    (e : ∀ i : I, Bicategory.Equivalence (F.obj ⟨i⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (A i).obj))
    (d : ∀ i : I, Bicategory.Equivalence (G.obj ⟨i⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B i).obj)) :
    strictifyRepresentedDiagram F A e ⟶ strictifyRepresentedDiagram G B d where
  app i := ObjectProperty.homMk
    (homOfStrongTrans ((e i).inv ≫ component i ≫ (d i).hom))
  naturality {i j} f := by
    apply ObjectProperty.hom_ext
    change homOfStrongTrans ((e i).inv ≫ F.map f.toLoc ≫ (e j).hom) ≫
        homOfStrongTrans ((e j).inv ≫ component j ≫ (d j).hom) =
      homOfStrongTrans ((e i).inv ≫ component i ≫ (d i).hom) ≫
        homOfStrongTrans ((d i).inv ≫ G.map f.toLoc ≫ (d j).hom)
    rw [← homOfStrongTrans_functorial.2.1, ← homOfStrongTrans_functorial.2.1]
    apply homOfStrongTrans_functorial.2.2
    have collapse {X Q R S T U : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
        (a : X ⟶ Q) (b : Q ⟶ R)
        (c : Bicategory.Equivalence R S) (k : R ⟶ T) (l : T ⟶ U) :
        ((a ≫ b ≫ c.hom) ≫ (c.inv ≫ k ≫ l)) ≅ a ≫ (b ≫ k) ≫ l :=
      Bicategory.associator a _ _ ≪≫
        whiskerLeftIso a (Bicategory.associator b _ _) ≪≫
        whiskerLeftIso a (whiskerLeftIso b (Bicategory.associator c.hom c.inv _).symm) ≪≫
        whiskerLeftIso a (whiskerLeftIso b (whiskerRightIso c.unit.symm _ ≪≫
          Bicategory.leftUnitor _)) ≪≫
        whiskerLeftIso a (Bicategory.associator b k l).symm
    exact collapse (e i).inv (F.map f.toLoc) (e j) (component j) (d j).hom ≪≫
      whiskerLeftIso _ (whiskerRightIso (square f) _) ≪≫
      (collapse (e i).inv (component i) (d i) (G.map f.toLoc) (d j).hom).symm

end HodgeAtoms.Stack
