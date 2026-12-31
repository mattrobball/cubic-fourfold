module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack
/-- A pasted comparison for a two-fibre product remains compatible
after restriction followed by a change of chart coordinate. -/
theorem bigJFixed_cover_paste {B : Type*} [Bicategory B] {U V Z X Y S : B}
    (p : V ⟶ U) (r : U ⟶ Z) (P : Z ⟶ X) (Q : Z ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    {x : U ⟶ X} {y : U ⟶ Y} {w : V ⟶ Y}
    (e : P ≫ f ≅ Q ≫ g) (ex : r ≫ P ≅ x) (es : r ≫ Q ≅ y) (c : y ≫ g ≅ x ≫ f)
    (d : w ≅ p ≫ y)
    (h : whiskerRightIso ex f ≪≫ c.symm =
      (α_ r P f) ≪≫ whiskerLeftIso r e ≪≫ (α_ r Q g).symm ≪≫ whiskerRightIso es g) :
    whiskerRightIso ((α_ p r P) ≪≫ whiskerLeftIso p ex) f ≪≫
      (whiskerRightIso d g ≪≫ (α_ p y g) ≪≫ whiskerLeftIso p c ≪≫ (α_ p x f).symm).symm =
      (α_ (p ≫ r) P f) ≪≫ whiskerLeftIso (p ≫ r) e ≪≫ (α_ (p ≫ r) Q g).symm ≪≫
        whiskerRightIso ((α_ p r Q) ≪≫ whiskerLeftIso p es ≪≫ d.symm) g := by
  apply Iso.ext
  calc
    _ = (whiskerRightIso (α_ p r P) f ≪≫ (α_ p (r ≫ P) f) ≪≫
        whiskerLeftIso p (whiskerRightIso ex f ≪≫ c.symm) ≪≫
        (α_ p y g).symm ≪≫ whiskerRightIso d.symm g).hom := by
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory
    _ = _ := by
      rw [h]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory

end HodgeAtoms.Stack
