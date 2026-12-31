module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level_map_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram_map

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

set_option maxHeartbeats 400000 in
/-- Transport the levelwise Čech projection through the chosen presheaf representatives. -/
@[blueprint "relative_cech_diagram_map"]
def relativeCechDiagramMap {C : Type u} [Category.{v} C]
    {P : ObjectProperty (Cᵒᵖ ⥤ Type w)}
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}} (f : F ⟶ G) (t : H ⟶ G)
    {A B : SemiSimplexCategoryᵒᵖ → P.FullSubcategory}
    (e : ∀ n, Bicategory.Equivalence ((relativeCechDiagram.{u, v, w, w + 1} f t).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (A n).obj))
    (d : ∀ n, Bicategory.Equivalence ((relativeCechDiagram.{u, v, w, w + 1} (𝟙 G) t).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B n).obj)) :
    strictifyRepresentedDiagram (relativeCechDiagram.{u, v, w, w + 1} f t) A e ⟶
      strictifyRepresentedDiagram (relativeCechDiagram.{u, v, w, w + 1} (𝟙 G) t) B d := by
  let component (n : SemiSimplexCategoryᵒᵖ) :=
    relativeCechLevelMap.{u, v, w, w + 1} (Fin (n.unop.len + 1)) f t
  let square {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :=
    relativeCechLevelMapReindex.{u, v, w, w + 1}
      (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k) f t
  exact strictifyRepresentedDiagramMap (A := A) (B := B) component square e d

end HodgeAtoms.Stack
