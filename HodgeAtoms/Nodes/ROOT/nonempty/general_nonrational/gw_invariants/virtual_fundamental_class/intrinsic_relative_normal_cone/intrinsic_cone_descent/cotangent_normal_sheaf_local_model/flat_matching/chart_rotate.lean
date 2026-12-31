module
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack
/-- Rotate a compatible square of atlas maps from the identity on the base
to the identity on the source. -/
theorem chartRotate_coherence {C : Type*} [Bicategory C]
    {Z X Y W S E : C} (x : Z ⟶ X) (y : Z ⟶ W) (g : X ⟶ Y) (f : Y ⟶ S)
    (f' : X ⟶ S) (c : W ⟶ S) (b : W ⟶ W) (u : b ≅ 𝟙 W)
    (l : Z ⟶ E) (p : E ⟶ Y) (q : E ⟶ W)
    (e : g ≫ f ≅ f') (t : y ≫ c ≅ x ≫ f')
    (d : q ≫ c ≅ p ≫ f) (a : l ≫ p ≅ x ≫ g) (r : y ≫ b ≅ l ≫ q)
    (z : Z ⟶ Z) (v : z ≅ 𝟙 Z) (s : l ≫ q ≅ z ≫ y)
    (hr : r ≪≫ s ≪≫ whiskerRightIso v y ≪≫ λ_ y = whiskerLeftIso y u ≪≫ ρ_ y) :
    let ep := whiskerRightIso u c ≪≫ λ_ c ≪≫ (ρ_ c).symm
    let ez := whiskerRightIso v x ≪≫ λ_ x ≪≫ (ρ_ x).symm
    whiskerRightIso a f ≪≫ α_ x g f ≪≫ whiskerLeftIso x (e ≪≫ (ρ_ f').symm) ≪≫
      (α_ x f' (𝟙 S)).symm ≪≫ whiskerRightIso t.symm (𝟙 S) ≪≫
      α_ y c (𝟙 S) ≪≫ whiskerLeftIso y ep.symm ≪≫ (α_ y b c).symm ≪≫
      whiskerRightIso r c =
      α_ l p f ≪≫ whiskerLeftIso l d.symm ≪≫ (α_ l q c).symm →
    whiskerRightIso ez f' ≪≫ α_ x (𝟙 X) f' ≪≫ whiskerLeftIso x (λ_ f' ≪≫ e.symm) ≪≫
      (α_ x g f).symm ≪≫ whiskerRightIso a.symm f ≪≫
      α_ l p f ≪≫ whiskerLeftIso l d.symm ≪≫ (α_ l q c).symm ≪≫
      whiskerRightIso s c =
      α_ z x f' ≪≫ whiskerLeftIso z t.symm ≪≫ (α_ z y c).symm := by
  intro ep ez h
  apply Iso.ext
  have hh := congrArg Iso.hom h
  have hu := congrArg Iso.hom hr
  have hc := congrArg (fun m => m ▷ c) hu
  simp at hc
  dsimp only [Iso.trans_hom] at hh ⊢
  rw [← Category.assoc (l ◁ᵢ d.symm).hom, ← Category.assoc (α_ l p f).hom, ← hh]
  apply (cancel_mono ((whiskerRightIso v y ≪≫ λ_ y) ▷ᵢ c).hom).mp
  simp [ez, ep, hc]
  rw [associator_naturality_left_assoc v.hom x, associator_naturality_left_assoc v.hom y,
    Iso.inv_hom_id_assoc, whisker_exchange_assoc, leftUnitor_naturality]
end HodgeAtoms.Stack
