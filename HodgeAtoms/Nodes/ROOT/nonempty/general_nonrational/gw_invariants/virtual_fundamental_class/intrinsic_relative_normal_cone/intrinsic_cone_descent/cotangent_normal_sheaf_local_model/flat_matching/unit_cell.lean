module
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack
theorem cartesianLift_unit_coherence {C : Type*} [Bicategory C]
    {Z X Y W S E : C} (x : Z ⟶ X) (y : Z ⟶ W) (g : X ⟶ Y) (f : Y ⟶ S)
    (f' : X ⟶ S) (c : W ⟶ S) (b : W ⟶ W) (u : b ≅ 𝟙 W)
    (l : Z ⟶ E) (p : E ⟶ Y) (q : E ⟶ W)
    (e : g ≫ f ≅ f' ≫ 𝟙 S) (t : x ≫ f' ≅ y ≫ c)
    (d : p ≫ f ≅ q ≫ c) (a : l ≫ p ≅ x ≫ g) (r : l ≫ q ≅ y ≫ b) :
    let ep := Bicategory.whiskerRightIso u c ≪≫ (λ_ c) ≪≫ (ρ_ c).symm
    a.hom ▷ f ≫ ((α_ x g f).hom ≫ x ◁ e.hom ≫ (α_ x f' (𝟙 S)).inv ≫
      t.hom ▷ (𝟙 S) ≫ (α_ y c (𝟙 S)).hom ≫ y ◁ ep.inv ≫ (α_ y b c).inv) =
      (α_ l p f).hom ≫ l ◁ d.hom ≫ (α_ l q c).inv ≫ r.hom ▷ c →
    a.hom ▷ f ≫ ((α_ x g f) ≪≫ Bicategory.whiskerLeftIso x (e ≪≫ ρ_ f') ≪≫ t).hom =
      (α_ l p f).hom ≫ l ◁ d.hom ≫ (α_ l q c).inv ≫
        (r ≪≫ Bicategory.whiskerLeftIso y u ≪≫ ρ_ y).hom ▷ c := by
  intro ep h
  have h' := congrArg (fun m => m ≫ (y ◁ u.hom ≫ (ρ_ y).hom) ▷ c) h
  simpa [ep] using h'
end HodgeAtoms.Stack
