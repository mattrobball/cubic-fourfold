module

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

/-- Adjust a comparison cell along a split projection to prescribe its value at the section. -/
theorem exists_unit_normalized_cell {B : Type*} [Bicategory B] {a b c : B} (w : a ⟶ b)
    (q : b ⟶ a) (i : a ⟶ c) (E : w ≫ q = 𝟙 a) {j : b ⟶ c} (θ : q ≫ i ≅ j)
    (target : w ≫ q ≫ i ≅ w ≫ j) :
    ∃ θ' : q ≫ i ≅ j, Bicategory.whiskerLeftIso w θ' = target := by
  let δ := target ≪≫ (Bicategory.whiskerLeftIso w θ).symm
  let e : w ≫ q ≫ i ≅ i :=
    (Bicategory.associator w q i).symm ≪≫ Bicategory.whiskerRightIso (eqToIso E) i ≪≫
      Bicategory.leftUnitor i
  have key : ∀ g : i ⟶ i, w ◁ q ◁ g ≫ e.hom = e.hom ≫ g := by
    intro g
    have h1 : (w ≫ q) ◁ g ≫ (eqToIso E).hom ▷ i = (eqToIso E).hom ▷ i ≫ 𝟙 a ◁ g :=
      Bicategory.whisker_exchange _ _
    have h2 : w ◁ q ◁ g ≫ (Bicategory.associator w q i).inv =
        (Bicategory.associator w q i).inv ≫ (w ≫ q) ◁ g := by
      simp
    have h3 : 𝟙 a ◁ g ≫ (Bicategory.leftUnitor i).hom = (Bicategory.leftUnitor i).hom ≫ g := by
      simp
    change w ◁ q ◁ g ≫ (Bicategory.associator w q i).inv ≫ (eqToIso E).hom ▷ i ≫
      (Bicategory.leftUnitor i).hom = ((Bicategory.associator w q i).inv ≫ (eqToIso E).hom ▷ i ≫
      (Bicategory.leftUnitor i).hom) ≫ g
    rw [reassoc_of% h2, reassoc_of% h1, h3]
    simp only [Category.assoc]
  let g := e.symm ≪≫ δ ≪≫ e
  refine ⟨Bicategory.whiskerLeftIso q g ≪≫ θ, Iso.ext ?_⟩
  change w ◁ (q ◁ g.hom ≫ θ.hom) = _
  rw [Bicategory.whiskerLeft_comp]
  have hg : w ◁ q ◁ g.hom = δ.hom := by
    rw [← cancel_mono e.hom]
    refine (key _).trans ?_
    simp [g]
  rw [hg]
  simp [δ]

end HodgeAtoms
