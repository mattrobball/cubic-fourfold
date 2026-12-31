module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_span_pasting_public.ambientSpanLegMate

public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

variable {B : Type*} [Bicategory B] {F₀ F₁ F₂ G H : B}




/-- Compare two spans after base change of their legs and cancellation at the
common refinement. The first inverse-leg compositor enters through its mate. -/
noncomputable def ambientSpanBaseChange {F₀' F₁' : B} (e₀ : F₀ ≌ G) (e₁ : F₁ ≌ G)
    (e₀' : F₀' ≌ H) (e₁' : F₁' ≌ H) (k₀ : F₀' ⟶ F₀) (k₁ : F₁' ⟶ F₁) (l : H ⟶ G)
    (c₀ : e₀'.inv ≫ k₀ ≅ l ≫ e₀.inv) (c₁ : e₁'.inv ≫ k₁ ≅ l ≫ e₁.inv) :
    k₀ ≫ (e₀.hom ≫ e₁.inv) ≅ (e₀'.hom ≫ e₁'.inv) ≫ k₁ :=
  (associator k₀ e₀.hom e₁.inv).symm ≪≫
    whiskerRightIso (ambientSpanLegMate e₀ e₀' k₀ l c₀) e₁.inv ≪≫
    associator e₀'.hom l e₁.inv ≪≫ whiskerLeftIso e₀'.hom c₁.symm ≪≫
    (associator e₀'.hom e₁'.inv k₁).symm



end HodgeAtoms.Stack
