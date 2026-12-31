module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

variable {B : Type*} [Bicategory B] {F₀ F₁ F₂ G H : B}



/-- Take the mate of the compositor on an inverse leg of the ambient span. -/
noncomputable def ambientSpanLegMate {F F' G G' : B} (e : F ≌ G) (e' : F' ≌ G')
    (k : F' ⟶ F) (l : G' ⟶ G) (cell : e'.inv ≫ k ≅ l ≫ e.inv) :
    k ≫ e.hom ≅ e'.hom ≫ l := by
  let mate := (Bicategory.mateEquiv e'.adj e.adj).symm cell.hom
  haveI : IsIso mate := by
    dsimp only [mate]
    simp only [Bicategory.mateEquiv_symm_apply, Adjunction.homEquiv₁_symm_apply,
      Adjunction.homEquiv₂_symm_apply, Bicategory.Equivalence.adj]
    infer_instance
  exact asIso mate




end HodgeAtoms.Stack
