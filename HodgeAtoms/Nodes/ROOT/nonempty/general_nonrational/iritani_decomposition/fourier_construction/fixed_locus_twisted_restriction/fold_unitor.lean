module

public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory
open scoped Bicategory

/-- The unitors identify a square pasted with the identity on its source with the original
square. This gives the compatibility needed to transport the lifted presentation. -/
theorem bigJFixed_fold_unitor {C : Type*} [Bicategory C] {X S Y T : C}
    {f : X ⟶ S} {j : Y ⟶ T} {g : Y ⟶ X} {h : T ⟶ S} (e : g ≫ f ≅ j ≫ h) :
    whiskerRightIso (λ_ g) f ≪≫ e =
      ((α_ (𝟙 Y) g f) ≪≫ whiskerLeftIso (𝟙 Y) e ≪≫ (α_ (𝟙 Y) j h).symm ≪≫
        whiskerRightIso ((λ_ j) ≪≫ (ρ_ j).symm) h ≪≫ (α_ j (𝟙 T) h)) ≪≫
          whiskerLeftIso j (λ_ h) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

end HodgeAtoms.Stack
