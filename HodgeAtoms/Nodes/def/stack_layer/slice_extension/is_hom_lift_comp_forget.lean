module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Functor

noncomputable section

universe w w' v₁ u₁

namespace HodgeAtoms.Stack
variable {C : Type u₁} [Category.{v₁} C] {S : C}


section OverForget

variable {𝒳 : Type*} [Category 𝒳] (p : 𝒳 ⥤ Over S)
lemma isHomLift_comp_forget {a b : 𝒳} (f : p.obj a ⟶ p.obj b) (φ : a ⟶ b)
    (hφ : IsHomLift p f φ) : IsHomLift (p ⋙ Over.forget S) f.left φ := by
  have : f = p.map φ := IsHomLift.eq_of_isHomLift p f φ
  subst this
  exact CategoryTheory.IsHomLift.map (p ⋙ Over.forget S) φ

end OverForget

end HodgeAtoms.Stack
