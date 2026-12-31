module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

variable {B : Type*} [Bicategory B] {F₀ F₁ F₂ G H : B}


/-- Cancel the common intermediate chart in two comparisons through the same
embedded refinement. -/
def ambientSpanCompose (e₀ : F₀ ≌ G) (e₁ : F₁ ≌ G) (e₂ : F₂ ≌ G) :
    (e₀.hom ≫ e₁.inv) ≫ (e₁.hom ≫ e₂.inv) ≅ e₀.hom ≫ e₂.inv :=
  associator e₀.hom e₁.inv (e₁.hom ≫ e₂.inv) ≪≫
    whiskerLeftIso e₀.hom (
      (associator e₁.inv e₁.hom e₂.inv).symm ≪≫
      whiskerRightIso e₁.counit e₂.inv ≪≫ leftUnitor e₂.inv)





end HodgeAtoms.Stack
