module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.functor_square
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.functor_square
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory A'] (G₁ : A ⥤ B) (G₂ : B ⥤ B') (G₃ : A ⥤ A') (G₄ : A' ⥤ B')
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₃.Additive] [PreservesFiniteLimits G₃] [PreservesFiniteColimits G₃]

/-- Read a chart roof in module homology after changing the dual model
and applying the arrow back to the original stack. -/
theorem markedRoofHomology (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄)
    {P P' Q : DerivedCategory A} (c : P ≅ P') (d : P ⟶ Q)
    {M : B} (y : M ⟶ (DerivedCategory.homologyFunctor B 1).obj (G₁.mapDerivedCategory.obj P')) :
    let H := DerivedCategory.homologyFunctor A 1
    let H' := DerivedCategory.homologyFunctor A' 1
    let H₁ := DerivedCategory.homologyFunctor B 1
    (G₂.map y ≫ homologySquare G₁ G₂ G₃ G₄ σ P') ≫
        G₄.map (H'.map (G₃.mapDerivedCategory.map c.inv) ≫
          (G₃.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app P ≫ G₃.map (H.map d)) =
      G₂.map (y ≫ H₁.map (G₁.mapDerivedCategory.map (c.inv ≫ d)) ≫
        (G₁.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q) ≫ σ.hom.app (H.obj Q) := by
  intro H H' H₁
  have hn := (G₃.mapDerivedCategoryCompHomologyFunctorIso 1).hom.naturality d
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  have he : H'.map (G₃.mapDerivedCategory.map c.inv) ≫
      (G₃.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app P ≫ G₃.map (H.map d) =
      H'.map (G₃.mapDerivedCategory.map (c.inv ≫ d)) ≫
        (G₃.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q := by
    rw [G₃.mapDerivedCategory.map_comp, H'.map_comp, Category.assoc, hn]
  rw [he, G₄.map_comp, Category.assoc, ← Category.assoc (homologySquare _ _ _ _ _ _),
    ← homologySquare_naturality]
  unfold homologySquare
  simp only [Functor.map_comp, Category.assoc]
  erw [← G₄.map_comp, Iso.inv_hom_id_app, G₄.map_id (G₃.obj (H.obj Q)), Category.comp_id]

end HodgeAtoms.Stack
