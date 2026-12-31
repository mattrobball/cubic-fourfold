module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

variable {B : Type*} [Bicategory B] {F₀ F₁ F₂ G H : B}

/-- Replace both inverse legs of a quotient span, using a mate on the first leg. -/
def ambientSpanChange (e₀ : F₀ ≌ G) (e₁ : F₁ ≌ G) (e₀' : F₀ ≌ G) (e₁' : F₁ ≌ G)
    (a₀ : e₀.inv ≅ e₀'.inv) (a₁ : e₁.inv ≅ e₁'.inv) :
    e₀.hom ≫ e₁.inv ≅ e₀'.hom ≫ e₁'.inv :=
  let mate := (conjugateIsoEquiv e₀'.adj e₀.adj).symm a₀.symm
  whiskerRightIso mate e₁.inv ≪≫ whiskerLeftIso e₀'.hom a₁






end HodgeAtoms.Stack
