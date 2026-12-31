module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory MonoidalClosed

/-- Compatible evaluations determine the map on internal Hom coefficients. -/
theorem coefficientSquare_of_evaluation
    {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    {A B J J' K K' L L' : C}
    (e : A ≅ B) (j : J ⟶ K) (j' : J' ⟶ K') (v : J ⟶ J') (w : K ⟶ K')
    (f : A ⊗ L ⟶ J) (f' : A ⊗ L' ⟶ J') (u : L ⟶ L')
    (c : L ⟶ (ihom B).obj K) (c' : L' ⟶ (ihom B).obj K')
    (hc : (e.hom ⊗ₘ c) ≫ (ihom.ev B).app K = f ≫ j)
    (hc' : (e.hom ⊗ₘ c') ≫ (ihom.ev B).app K' = f' ≫ j')
    (hu : (𝟙 A ⊗ₘ u) ≫ f' = f ≫ v) (hw : v ≫ j' = j ≫ w) :
    u ≫ c' = c ≫ (ihom B).map w := by
  apply uncurry_injective
  apply (cancel_epi (e.hom ▷ L)).mp
  have eval (d : L ⟶ (ihom B).obj K') :
      e.hom ▷ L ≫ uncurry d = (e.hom ⊗ₘ d) ≫ (ihom.ev B).app K' := by
    rw [uncurry_eq, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.id_comp]
  have h₁ : e.hom ⊗ₘ (u ≫ c') = (𝟙 A ⊗ₘ u) ≫ (e.hom ⊗ₘ c') := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : e.hom ⊗ₘ (c ≫ (ihom B).map w) = (e.hom ⊗ₘ c) ≫ (𝟙 B ⊗ₘ (ihom B).map w) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [eval, eval, h₁, h₂, Category.assoc, hc', ← Category.assoc, hu, Category.assoc,
    hw, Category.assoc (e.hom ⊗ₘ c), id_tensorHom, ihom.ev_naturality,
    ← Category.assoc (e.hom ⊗ₘ c), hc, Category.assoc]

end HodgeAtoms.Stack
