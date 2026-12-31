module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api

public section

open CategoryTheory Opposite Bicategory Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe vc uc v u

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition carries fibre arrows to fibre arrows over the image point. -/
theorem coGrothendieckPrecomp_ι {C D : Type*} [Category* C] [Category* D]
    (K : C ⥤ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) (c : C)
    {x y : P.obj ⟨op (K.obj c)⟩} (f : x ⟶ y) :
    (coGrothendieckPrecomp K P).map ((ι (K.op.toPseudofunctor.comp P) c).map f) =
      (ι P (K.obj c)).map f := by
  let b := (ι (K.op.toPseudofunctor.comp P) c).obj y
  have h := Hom.congr ((coGrothendieckPrecomp K P).map_id b)
  rw [coGrothendieckPrecomp_map_fiber, categoryStruct_id_fiber, categoryStruct_id_fiber] at h
  refine Hom.ext _ _ (K.map_id c) ?_
  rw [coGrothendieckPrecomp_map_fiber, ι_map_fiber, ι_map_fiber, Category.assoc]
  exact congrArg (f ≫ ·) h

set_option backward.isDefEq.respectTransparency false in
/-- On a single fibre the total comparison is induced by inclusion of the base fibre. -/
theorem totalStackComparison_ι {C : Type uc} [Category.{vc} C]
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
    (P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{v, u}) (T : C)
    {a b : (totalStack P).obj ⟨op T⟩} (f : a ⟶ b) :
    (totalStackComparison P).map ((ι (totalStack P) T).map f) =
      (coGrothendieckPrecomp (ι X T) P).map f := by
  let y := (ι (totalStack P) T).obj b
  have h := totalStackComparison_factor P (𝟙 y)
  rw [CategoryTheory.Functor.map_id, categoryStruct_id_fiber] at h
  rw [totalStackComparison_factor, ι_map_fiber, CategoryTheory.Functor.map_comp, Category.assoc]
  exact (congrArg ((coGrothendieckPrecomp (ι X T) P).map f ≫ ·) h.symm).trans
    (Category.comp_id _)

end HodgeAtoms.Stack
