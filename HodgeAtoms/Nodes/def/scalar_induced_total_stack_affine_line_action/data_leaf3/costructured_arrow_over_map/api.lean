module

import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map

public section

universe uA vA uB vB uC vC

open CategoryTheory

namespace HodgeAtoms.Stack

/-- If `F` is an equivalence of categories, then `costructuredArrowOverMap F h q` is an
equivalence of slice categories. -/
theorem costructuredArrowOverMap_isEquivalence {A : Type uA} [Category.{vA} A]
    {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    {pA : A ⥤ C} {pB : B ⥤ C} (F : A ⥤ B) (h : F ⋙ pB = pA) (q : C)
    [F.IsEquivalence] :
    (costructuredArrowOverMap F h q).IsEquivalence := by
  unfold costructuredArrowOverMap
  let _ : IsIso (𝟙 q : (𝟭 C).obj q ⟶ q) := inferInstance
  exact CostructuredArrow.isEquivalenceMap₂ _ _

/-- The functor on markings uses the equality of projections and the identity at the target. -/
theorem costructuredArrowOverMap_def {A : Type uA} [Category.{vA} A]
    {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    {pA : A ⥤ C} {pB : B ⥤ C} (F : A ⥤ B) (h : F ⋙ pB = pA) (q : C) :
    costructuredArrowOverMap F h q =
      CostructuredArrow.map₂ (F := F) (G := 𝟭 C)
        (eqToHom (Eq.trans h (Eq.symm (Functor.comp_id pA)))) (𝟙 q) := by
  rfl

/-- The marked object induced by `costructuredArrowOverMap F h q` has underlying object
`F.obj x.left`. -/
theorem costructuredArrowOverMap_obj_left {A : Type uA} [Category.{vA} A]
    {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    {pA : A ⥤ C} {pB : B ⥤ C} (F : A ⥤ B) (h : F ⋙ pB = pA) (q : C)
    (x : CostructuredArrow pA q) :
    ((costructuredArrowOverMap F h q).obj x).left = F.obj x.left := by
  rw [costructuredArrowOverMap_def]
  exact CostructuredArrow.map₂_obj_left _ _ x

/-- The marked morphism induced by `costructuredArrowOverMap F h q` has underlying morphism
`F.map φ.left`, up to heterogeneous equality of morphism types. -/
theorem costructuredArrowOverMap_map_left {A : Type uA} [Category.{vA} A]
    {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    {pA : A ⥤ C} {pB : B ⥤ C} (F : A ⥤ B) (h : F ⋙ pB = pA) (q : C)
    {x y : CostructuredArrow pA q} (φ : x ⟶ y) :
    HEq ((costructuredArrowOverMap F h q).map φ).left (F.map φ.left) := by
  show HEq ((CostructuredArrow.map₂ (F := F) (G := 𝟭 C)
      (eqToHom (Eq.trans h (Eq.symm (Functor.comp_id pA)))) (𝟙 q)).map φ).left
    (F.map φ.left)
  exact heq_of_eq (CostructuredArrow.map₂_map_left _ _ φ)

/-- The marking of the object induced by `costructuredArrowOverMap F h q` is the transport of
`x.hom` along the equality of projections. -/
theorem costructuredArrowOverMap_obj_hom {A : Type uA} [Category.{vA} A]
    {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    {pA : A ⥤ C} {pB : B ⥤ C} (F : A ⥤ B) (h : F ⋙ pB = pA) (q : C)
    (x : CostructuredArrow pA q) :
    ((costructuredArrowOverMap F h q).obj x).hom =
      eqToHom (congrArg pB.obj (costructuredArrowOverMap_obj_left F h q x)) ≫
        ((eqToHom (Eq.trans h (Eq.symm (Functor.comp_id pA)))).app x.left ≫
          (x.hom ≫ 𝟙 q)) := by
  have h1 := CostructuredArrow.map₂_obj_hom
    (β := eqToHom (Eq.trans h (Eq.symm (Functor.comp_id pA)))) (α := (𝟙 q)) x
  have h2 : eqToHom (congrArg pB.obj (costructuredArrowOverMap_obj_left F h q x)) = 𝟙 _ :=
    congrArg eqToHom (proof_irrel (congrArg pB.obj
      (costructuredArrowOverMap_obj_left F h q x)) rfl)
  rw [h2]
  exact h1.trans (CategoryTheory.Category.id_comp _).symm

end HodgeAtoms.Stack
