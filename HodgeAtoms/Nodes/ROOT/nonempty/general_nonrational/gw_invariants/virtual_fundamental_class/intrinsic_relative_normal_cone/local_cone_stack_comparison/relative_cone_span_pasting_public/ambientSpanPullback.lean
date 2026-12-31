module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_span_pasting_public.ambientSpanBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_span_pasting_public.mapAmbientEquivalence

public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

variable {B : Type*} [Bicategory B] {F₀ F₁ F₂ G H : B}






/-- The base-change cell of an ambient span with the pullback compositor inserted. -/
noncomputable def ambientSpanPullback {C : Type*} [Bicategory C] (P : B ⥤ᵖ C)
    {L₀ L₁ M : C} (e₀ : F₀ ≌ G) (e₁ : F₁ ≌ G) (d₀ : L₀ ≌ M) (d₁ : L₁ ≌ M)
    (k₀ : L₀ ⟶ P.obj F₀) (k₁ : L₁ ⟶ P.obj F₁) (l : M ⟶ P.obj G)
    (c₀ : d₀.inv ≫ k₀ ≅ l ≫ P.map e₀.inv) (c₁ : d₁.inv ≫ k₁ ≅ l ≫ P.map e₁.inv) :
    k₀ ≫ P.map (e₀.hom ≫ e₁.inv) ≅ (d₀.hom ≫ d₁.inv) ≫ k₁ :=
  whiskerLeftIso k₀ (P.mapComp e₀.hom e₁.inv) ≪≫
    ambientSpanBaseChange (mapAmbientEquivalence P e₀) (mapAmbientEquivalence P e₁) d₀ d₁ k₀ k₁ l c₀ c₁

end HodgeAtoms.Stack
