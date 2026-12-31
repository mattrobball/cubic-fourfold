module

public import Mathlib.CategoryTheory.Comma.Over.Basic

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Lam

variable {T : C} {g : T ⟶ S} {ι : Type*} {X : ι → C} {w : ∀ i, X i ⟶ S}
  (φ : ∀ i, Over.mk (w i) ⟶ Over.mk g)

lemma fac_w {Y : C} {i : ι} {f : Y ⟶ X i} {q : Y ⟶ T} (hf : f ≫ (φ i).left = q) :
    f ≫ w i = q ≫ g := by
  have := Over.w (φ i)
  simp only [Over.mk_hom] at this
  rw [← hf, Category.assoc, this]

end Lam

end HodgeAtoms.Stack
