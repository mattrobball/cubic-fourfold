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


/-! ### Step 0: Cartesian morphisms over a slice stay Cartesian over the base -/

section OverForget

variable {𝒳 : Type*} [Category 𝒳] (p : 𝒳 ⥤ Over S)
lemma isHomLift_of_comp_forget {a b : 𝒳} (f : p.obj a ⟶ p.obj b) (φ : a ⟶ b)
    (hφ : IsHomLift (p ⋙ Over.forget S) f.left φ) : IsHomLift p f φ := by
  have h : f.left = (p.map φ).left := IsHomLift.eq_of_isHomLift (p := p ⋙ Over.forget S) f.left φ
  have : f = p.map φ := Over.OverMorphism.ext h
  subst this
  infer_instance

end OverForget

end HodgeAtoms.Stack
