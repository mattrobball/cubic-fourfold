module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory CategoryTheory.Bicategory
namespace HodgeAtoms.Stack

/-- Cancelling a marking equivalence and composing back recovers the original chart cell. -/
theorem markedChartCellPasting {B : Type*} [Bicategory B] {X Y Z W : B}
    (e : Y ≌ X) (g : Z ⟶ X) (l : W ⟶ Y) (k : W ⟶ Z) (α : l ≫ e.hom ≅ k ≫ g) :
    let β : k ≫ g ≫ e.inv ≅ l :=
      (α_ k g e.inv).symm ≪≫ whiskerRightIso α.symm e.inv ≪≫
        (α_ l e.hom e.inv) ≪≫ whiskerLeftIso l e.unit.symm ≪≫ (ρ_ l)
    let θ := (α_ g e.inv e.hom) ≪≫ whiskerLeftIso g e.counit ≪≫ (ρ_ g)
    whiskerRightIso β e.hom ≪≫ α = (α_ k (g ≫ e.inv) e.hom) ≪≫ whiskerLeftIso k θ := by
  intro β θ
  have hu : e.unit.inv ▷ e.hom = (α_ e.hom e.inv e.hom).hom ≫
      e.hom ◁ e.counit.hom ≫ (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by
    apply (cancel_epi (e.unit.hom ▷ e.hom)).mp
    have ht := e.left_triangle_hom
    calc
      _ = (λ_ e.hom).hom ≫ (ρ_ e.hom).inv ≫ (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by simp
      _ = leftZigzag e.unit.hom e.counit.hom ≫ (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by
        rw [ht, Category.assoc]
      _ = _ := by unfold leftZigzag; bicategory
  apply Iso.ext
  simp only [β, θ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, whisker_assoc l e.unit.inv, hu]
  have hn : α.inv ▷ (e.inv ≫ e.hom) ≫ (l ≫ e.hom) ◁ e.counit.hom ≫
      (ρ_ (l ≫ e.hom)).hom ≫ α.hom = (k ≫ g) ◁ e.counit.hom ≫ (ρ_ (k ≫ g)).hom := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc]
    simp
  calc
    _ = (α_ k g e.inv).inv ▷ e.hom ≫ (α_ (k ≫ g) e.inv e.hom).hom ≫
        α.inv ▷ (e.inv ≫ e.hom) ≫ (l ≫ e.hom) ◁ e.counit.hom ≫
          (ρ_ (l ≫ e.hom)).hom ≫ α.hom := by bicategory
    _ = _ := by rw [hn]; bicategory
end HodgeAtoms.Stack
