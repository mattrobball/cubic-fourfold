module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- The comparison of the two markings induces the compatible cell
of the two chart squares over their common target. -/
theorem markedChartCell {𝓑 : Type*} [Bicategory 𝓑] {u z w x b p : 𝓑}
    (g : z ⟶ x) (h : w ⟶ x) (e : z ⟶ w) (a : g ≅ e ≫ h)
    (f : x ⟶ b) (l : u ⟶ z) (i : u ⟶ p) (k : p ⟶ b)
    (d : i ≫ k ≅ l ≫ g ≫ f) :
    let r := Bicategory.whiskerRightIso a f ≪≫ (α_ e h f)
    let s := Bicategory.whiskerLeftIso l a ≪≫ (α_ l e h).symm
    let t := d ≪≫ Bicategory.whiskerLeftIso l r ≪≫ (α_ l e (h ≫ f)).symm
    Bicategory.whiskerRightIso s f ≪≫ ((α_ (l ≫ e) h f) ≪≫ t.symm) =
      (α_ l g f) ≪≫ d.symm := by
  intro r s t
  have H : Bicategory.whiskerRightIso s f ≪≫ (α_ (l ≫ e) h f) =
      (α_ l g f) ≪≫ Bicategory.whiskerLeftIso l r ≪≫ (α_ l e (h ≫ f)).symm := by
    apply Iso.ext
    simp only [r, s, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Iso.symm_hom]
    bicategory
  rw [← Iso.trans_assoc, H]
  simp [t, Iso.trans_assoc]

end HodgeAtoms.Stack
