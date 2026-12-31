module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- Restricting a chart square and then postcomposing gives the
square of the corresponding postcomposed arrows. -/
theorem bigJFixed_restrict_turn {B : Type*} [Bicategory B] {U V W Y X Z : B}
    (w : V ⟶ U) {k : U ⟶ W} {k' : V ⟶ W} (D : w ≫ k ≅ k')
    {b : U ⟶ Y} {b' : V ⟶ Y} (T : w ≫ b ≅ b')
    (a : W ⟶ X) (g : Y ⟶ X) (f : X ⟶ Z)
    (s : k ≫ a ≅ b ≫ g) (s' : k' ≫ a ≅ b' ≫ g)
    (h : (α_ w k a) ≪≫ whiskerLeftIso w s ≪≫ (α_ w b g).symm ≪≫
      whiskerRightIso T g = whiskerRightIso D a ≪≫ s') :
    w ◁ ((α_ k a f).inv ≫ s.hom ▷ f ≫ (α_ b g f).hom) ≫
        (α_ w b (g ≫ f)).inv ≫ T.hom ▷ (g ≫ f) =
      ((α_ w k (a ≫ f)).inv ≫ D.hom ▷ (a ≫ f)) ≫
        (α_ k' a f).inv ≫ s'.hom ▷ f ≫ (α_ b' g f).hom := by
  calc
    _ = (α_ w k (a ≫ f)).inv ≫ (α_ (w ≫ k) a f).inv ≫
          ((α_ w k a) ≪≫ whiskerLeftIso w s ≪≫ (α_ w b g).symm ≪≫
            whiskerRightIso T g).hom ▷ f ≫ (α_ b' g f).hom := by
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    _ = _ := by
      rw [h, Iso.trans_hom, whiskerRightIso_hom]
      bicategory

end HodgeAtoms.Stack
