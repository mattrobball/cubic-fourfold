module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

@[expose] public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v w w₀ u₀

set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compare the total category of a pseudofunctor with shrunk homs to its original
total category by applying the inverse hom-shrinking functors fibrewise. -/
@[blueprint "shrink_homs_total_comparison"]
def shrinkHomsTotalComparison {C : Type u} [Category.{v} C]
    (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀})
    [∀ T, LocallySmall.{w₀} (Q.obj T)] :
    CoGrothendieck (show LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀} from
        Pseudofunctor.shrinkHoms Q) ⥤ CoGrothendieck Q where
  obj x := ⟨x.base, (ShrinkHoms.inverse (Q.obj ⟨op x.base⟩)).obj x.fiber⟩
  map {x y} f := ⟨f.base, (ShrinkHoms.inverse (Q.obj ⟨op x.base⟩)).map f.fiber⟩
  map_id x := by
    refine CoGrothendieck.Hom.ext _ _ (by rfl) ?_
    simp only [eqToHom_refl, Category.comp_id]
    apply shrinkHoms_inverse_map_functor_map
  map_comp {x y z} f g := by
    refine CoGrothendieck.Hom.ext _ _ (by rfl) ?_
    simp only [eqToHom_refl, Category.comp_id, CoGrothendieck.categoryStruct_comp_fiber,
      Functor.map_comp]
    congr 1
    congr 1
    · apply shrinkHoms_inverse_map_functor_map
    · apply shrinkHoms_inverse_map_functor_map

end HodgeAtoms.Stack
