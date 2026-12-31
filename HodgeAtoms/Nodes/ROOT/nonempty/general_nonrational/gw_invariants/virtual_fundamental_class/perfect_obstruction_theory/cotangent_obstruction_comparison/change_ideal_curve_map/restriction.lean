module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits

/-- Forget the closed-fibre endomorphism once its compatibility forces it to be the identity. -/
theorem pullbackMap_of_identityRestriction
    {C : Type*} [Category* C] {X X₁ X₂ T T₁ T₂ Y : C}
    (j₁ : X ⟶ X₁) (j₂ : X ⟶ X₂) (π : X ⟶ T) (π₁ : X₁ ⟶ T₁) (π₂ : X₂ ⟶ T₂)
    (a : T ⟶ T) (a' : T₁ ⟶ T₂) (f : X ⟶ Y)
    {P : ∀ c : X ⟶ X, c ≫ π = π ≫ a → Prop}
    {Q : ∀ c' : X₁ ⟶ X₂, c' ≫ π₂ = π₁ ≫ a' → Prop}
    (hid : ∀ c w, P c w → c = 𝟙 X)
    (hpb : ∀ c' w, Q c' w → IsPullback c' π₁ π₂ a')
    (h : ∃ (c : X ⟶ X) (c' : X₁ ⟶ X₂) (_ : j₁ ≫ c' = c ≫ j₂)
      (w : c ≫ π = π ≫ a) (w' : c' ≫ π₂ = π₁ ≫ a') (_ : c ≫ f = f),
      P c w ∧ Q c' w') :
    ∃ (c' : X₁ ⟶ X₂) (sq : IsPullback c' π₁ π₂ a'), j₁ ≫ c' = j₂ ∧ Q c' sq.w := by
  obtain ⟨c, c', hj, w, w', _, hc, hc'⟩ := h
  exact ⟨c', hpb c' w' hc', hj.trans ((congrArg (fun u => u ≫ j₂)
    (hid c w hc)).trans (Category.id_comp j₂)), hc'⟩

end HodgeAtoms.Stack
