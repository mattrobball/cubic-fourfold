module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_hom_lift_comp_forget
public import Mathlib.CategoryTheory.Comma.Over.Basic

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Functor

noncomputable section

universe w w' v₁ u₁

namespace HodgeAtoms.Stack
variable {C : Type u₁} [Category.{v₁} C] {S : C}


section OverForget

variable {𝒳 : Type*} [Category 𝒳] (p : 𝒳 ⥤ Over S)
lemma isStronglyCartesian_comp_forget {a b : 𝒳} (φ : a ⟶ b) [IsStronglyCartesian p (p.map φ) φ] :
    IsStronglyCartesian (p ⋙ Over.forget S) (p.map φ).left φ where
  toIsHomLift := isHomLift_comp_forget p (p.map φ) φ inferInstance
  universal_property' {a'} g φ' hφ' := by
    have h1 : (p.map φ').left = g ≫ (p.map φ).left :=
      (IsHomLift.eq_of_isHomLift (p := p ⋙ Over.forget S) (g ≫ (p.map φ).left) φ').symm
    let g' : p.obj a' ⟶ p.obj a := Over.homMk g (by
      have w1 := Over.w (p.map φ')
      have w2 := Over.w (p.map φ)
      rw [← w1, h1, Category.assoc, w2])
    have hf : p.map φ' = g' ≫ p.map φ :=
      Over.OverMorphism.ext (by simpa [g'] using h1)
    have : IsHomLift p (p.map φ') φ' := inferInstance
    refine ⟨IsStronglyCartesian.map p (p.map φ) φ hf φ', ⟨?_, by simp⟩, ?_⟩
    · exact isHomLift_comp_forget p g' _ inferInstance
    · rintro χ ⟨hχ, hχφ⟩
      have hl : (p.map χ).left = g :=
        (IsHomLift.eq_of_isHomLift (p := p ⋙ Over.forget S) g χ).symm
      have : p.map χ = g' := by ext; simpa [g'] using hl
      have : IsHomLift p g' χ := this ▸ inferInstance
      exact IsStronglyCartesian.map_uniq p (p.map φ) φ hf φ' χ hχφ

end OverForget

end HodgeAtoms.Stack
