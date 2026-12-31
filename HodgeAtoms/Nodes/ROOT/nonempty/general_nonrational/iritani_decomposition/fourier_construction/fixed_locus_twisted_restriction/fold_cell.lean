module

public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory
open scoped Bicategory

/-- Reducing the final identity leg of an atlas paste to the given comparison
commutes with transporting by the left unitor. -/
theorem bigJFixed_fold_cell {C : Type*} [Bicategory C] {U V W X Y : C}
    {a : U ⟶ X} {b : V ⟶ Y} {c : W ⟶ Y} {g : Y ⟶ X}
    {i : W ⟶ V} {r : V ⟶ U} {p z : W ⟶ U}
    (I : i ≫ b ≅ c ≫ 𝟙 Y) (R : r ≫ a ≅ b ≫ g) (P : p ≫ a ≅ c ≫ g)
    (T : i ≫ b ≅ c) (D : i ≫ r ≅ p)
    (hT : T ≪≫ (ρ_ c).symm = I)
    (hD : (α_ i r a) ≪≫ whiskerLeftIso i R ≪≫ (α_ i b g).symm ≪≫ whiskerRightIso T g =
      whiskerRightIso D a ≪≫ P)
    (s : z ≅ i ≫ r) :
    (((((whiskerRightIso s a ≪≫ (α_ i r a)) ≪≫ whiskerLeftIso i R) ≪≫ (α_ i b g).symm) ≪≫
      whiskerRightIso I g) ≪≫ (α_ c (𝟙 Y) g)) ≪≫ whiskerLeftIso c (λ_ g) =
        whiskerRightIso (s ≪≫ D) a ≪≫ P := by
  subst I
  calc
    _ = whiskerRightIso s a ≪≫ (α_ i r a) ≪≫ whiskerLeftIso i R ≪≫
        (α_ i b g).symm ≪≫ whiskerRightIso T g := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    _ = _ := by
      rw [hD]
      apply Iso.ext
      simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]

end HodgeAtoms.Stack
