module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe w v u

/-- Two invertible squares in a bicategory, one over the other, paste to an invertible outer square,
also after its top and bottom are replaced by isomorphic morphisms. -/
theorem exists_pasted_cell {C : Type u} [Bicategory.{w, v} C] {W₁ W F Z₁ Z X : C}
    {q : W₁ ⟶ W} {pW : W ⟶ F} {f : F ⟶ X} {i : W ⟶ Z} {pZ : Z ⟶ X} {i₁ : W₁ ⟶ Z₁} {p : Z₁ ⟶ Z}
    {pW₁ : W₁ ⟶ F} {pZ₁ : Z₁ ⟶ X} (α : q ≫ pW ≅ pW₁) (β : p ≫ pZ ≅ pZ₁)
    (cell : pW ≫ f ≅ i ≫ pZ) (sq : q ≫ i ≅ i₁ ≫ p) :
    ∃ c : pW₁ ≫ f ≅ i₁ ≫ pZ₁, c.hom = (α.inv ▷ f) ≫ (α_ q pW f).hom ≫ (q ◁ cell.hom) ≫
      (α_ q i pZ).inv ≫ (sq.hom ▷ pZ) ≫ (α_ i₁ p pZ).hom ≫ (i₁ ◁ β.hom) :=
  ⟨Bicategory.whiskerRightIso α.symm f ≪≫ α_ q pW f ≪≫ Bicategory.whiskerLeftIso q cell ≪≫
    (α_ q i pZ).symm ≪≫ Bicategory.whiskerRightIso sq pZ ≪≫ α_ i₁ p pZ ≪≫
      Bicategory.whiskerLeftIso i₁ β, by simp⟩

end HodgeAtoms
