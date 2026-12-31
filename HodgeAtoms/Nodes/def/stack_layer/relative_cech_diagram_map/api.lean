module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram_map
import all HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

theorem relativeCechDiagramMap_app {C : Type u} [Category.{v} C]
    {P : ObjectProperty (Cᵒᵖ ⥤ Type w)}
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}} (f : F ⟶ G) (t : H ⟶ G)
    {A B : SemiSimplexCategoryᵒᵖ → P.FullSubcategory}
    (e : ∀ n, Bicategory.Equivalence ((relativeCechDiagram.{u, v, w, w + 1} f t).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (A n).obj))
    (d : ∀ n, Bicategory.Equivalence ((relativeCechDiagram.{u, v, w, w + 1} (𝟙 G) t).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B n).obj))
    (n : SemiSimplexCategoryᵒᵖ) :
    (relativeCechDiagramMap f t e d).app n =
      ObjectProperty.homMk
        (homOfStrongTrans ((e n).inv ≫
          relativeCechLevelMap.{u, v, w, w + 1} (Fin (n.unop.len + 1)) f t ≫ (d n).hom)) := by
  unfold relativeCechDiagramMap
  rfl

end HodgeAtoms.Stack
