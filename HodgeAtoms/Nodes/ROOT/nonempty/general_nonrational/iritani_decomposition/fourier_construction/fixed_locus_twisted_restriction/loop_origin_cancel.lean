module
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Groupoid
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- A comparison of two charts over a common base has the prescribed action
on an arbitrary test if it has that action at the common marked origin. -/
theorem bigJFixed_loop_origin_cancel {C M : Type*} [Groupoid C] [Groupoid M]
    (p : C ⥤ M) {x₁ x₂ y₁ y₂ s₁ s₂ o : C} {r₁ r₂ z : M}
    (i₁ : y₁ ⟶ x₁) (i₂ : y₂ ⟶ x₂) (γ : y₁ ⟶ y₂) (γ' : s₁ ⟶ s₂)
    (a₁ : p.obj y₁ ⟶ r₁) (a₂ : p.obj y₂ ⟶ r₂) (b₁ : p.obj s₁ ⟶ r₁) (b₂ : p.obj s₂ ⟶ r₂)
    (β : r₁ ⟶ r₂) (ha : a₁ ≫ β = p.map γ ≫ a₂) (hb : b₁ ≫ β = p.map γ' ≫ b₂)
    (K₁ : r₁ ⟶ z) (K₂ : r₂ ⟶ z)
    (j₁ : s₁ ⟶ o) (j₂ : s₂ ⟶ o) (η : o ⟶ o) (A : p.obj o ⟶ z) (δ : z ⟶ z)
    (he₁ : b₁ ≫ K₁ = p.map j₁ ≫ A) (he₂ : b₂ ≫ K₂ = p.map j₂ ≫ A)
    (hj : γ' ≫ j₂ = j₁ ≫ η) (hη : A ≫ δ = p.map η ≫ A)
    (F₁ : p.obj x₁ ⟶ z) (F₂ : p.obj x₂ ⟶ z)
    (h₁ : p.map i₁ ≫ F₁ = a₁ ≫ K₁) (h₂ : p.map i₂ ≫ F₂ = a₂ ≫ K₂) :
    F₁ ≫ δ = p.map (inv i₁ ≫ γ ≫ i₂) ≫ F₂ := by
  have h : K₁ ≫ δ = β ≫ K₂ := by
    apply (cancel_epi b₁).mp
    rw [← Category.assoc,he₁,Category.assoc,hη,← Category.assoc b₁,hb,
      Category.assoc,he₂,← Category.assoc,← p.map_comp,← hj,p.map_comp,Category.assoc]
  apply (cancel_epi (p.map i₁)).mp
  rw [← Category.assoc,h₁,Category.assoc,h,← Category.assoc,ha,Category.assoc,
    ← h₂,← Category.assoc (p.map i₁),← p.map_comp,IsIso.hom_inv_id_assoc,p.map_comp,Category.assoc]
end HodgeAtoms.Stack
