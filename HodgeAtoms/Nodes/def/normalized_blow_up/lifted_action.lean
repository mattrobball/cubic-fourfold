module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Lifting an action along a morphism with unique lifts
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- Let `G` act on `Z` and let `p : X ⟶ Z`. Suppose that the action composed with `p` lifts to a
morphism `s : G ⊗ X ⟶ X`, that the identity is the only lift of `p` along `p`, and that the double
action `(G ⊗ G) ⊗ X ⟶ Z` has at most one lift along `p`. Then `s` is an action for which `p` is
equivariant. -/
theorem exists_modObj_of_unique_lift {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G X Z : C} [MonObj G] [ModObj G Z] (p : X ⟶ Z) (s : G ⊗ X ⟶ X)
    (hs : s ≫ p = (G ◁ p) ≫ γ[G, Z])
    (h1 : ∀ f : X ⟶ X, f ≫ p = p → f = 𝟙 X)
    (h2 : ∀ f g : (G ⊗ G) ⊗ X ⟶ X, f ≫ p = (μ[G] ▷ X) ≫ (G ◁ p) ≫ γ[G, Z] →
      g ≫ p = (μ[G] ▷ X) ≫ (G ◁ p) ≫ γ[G, Z] → f = g) :
    ∃ act : ModObj G X, act.smul = s ∧ IsModHom G p := by
  let act : ModObj G X :=
    { smul := s
      one_smul := by
        change (η[G] ▷ X) ≫ s = (λ_ X).hom
        have h0 : (η[G] ▷ Z) ≫ γ[G, Z] = (λ_ Z).hom := ModObj.one_smul (M := G) Z
        rw [← cancel_epi (λ_ X).inv, Iso.inv_hom_id]
        apply h1
        rw [Category.assoc, Category.assoc, hs, ← whisker_exchange_assoc, h0,
          leftUnitor_naturality, Iso.inv_hom_id_assoc]
      mul_smul := by
        change (μ[G] ▷ X) ≫ s = (α_ G G X).hom ≫ (G ◁ s) ≫ s
        have h0 : (μ[G] ▷ Z) ≫ γ[G, Z] = (α_ G G Z).hom ≫ (G ◁ γ[G, Z]) ≫ γ[G, Z] :=
          ModObj.mul_smul (M := G) Z
        apply h2
        · rw [Category.assoc, hs]
        · simp only [Category.assoc, hs]
          rw [← whisker_exchange_assoc, h0, ← MonoidalCategory.whiskerLeft_comp_assoc, hs]
          simp }
  exact ⟨act, rfl, ⟨hs⟩⟩

end HodgeAtoms
