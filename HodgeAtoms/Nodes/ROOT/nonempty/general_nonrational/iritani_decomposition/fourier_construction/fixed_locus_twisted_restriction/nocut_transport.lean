module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Transfer invariance of the relative boundary to the pulled ambient
triangle, and invariance of the connecting arrow back to the new presentation.
The comparisons need only agree on the universal inclusion. -/
theorem bigJFixed_nocut_transport {A B X Y Z K S : C} {a : A ⟶ B} {α : B ⟶ K}
    {t : K ⟶ Z} {δ : Z ⟶ A⟦(1 : ℤ)⟧} (ht : Triangle.mk a (α ≫ t) δ ∈ distTriang C)
    {b : B ⟶ S} {c : S ⟶ A⟦(1 : ℤ)⟧} (hu : Triangle.mk a b c ∈ distTriang C)
    (P : Retract X A) (R : Retract Y B)
    (ha : a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a)
    (hc : R.r ≫ R.i ≫ b = b → c ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = c)
    (ψ : Y ⟶ K) (hψ : α = R.r ≫ ψ) :
    Triangle.mk (P.i ≫ a ≫ R.r) (ψ ≫ t) (δ ≫ P.r⟦(1 : ℤ)⟧') ∈ distTriang C := by
  obtain ⟨s,hs,hs'⟩ := complete_distinguished_triangle_morphism _ _ ht hu (𝟙 _) (𝟙 _) (by simp)
  change Z ⟶ S at s
  change (α ≫ t) ≫ s = 𝟙 _ ≫ b at hs
  change δ ≫ (𝟙 A)⟦(1 : ℤ)⟧' = s ≫ c at hs'
  rw [Category.id_comp] at hs
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hs'
  have hb : R.r ≫ R.i ≫ b = b := by
    rw [← hs, hψ]
    simp only [Category.assoc, R.retract_assoc]
  let N : Retract Z Z := ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩
  have h₃ : (α ≫ t) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ α ≫ t := by
    simp only [N, hψ, Category.assoc, R.retract_assoc, Category.comp_id]
  have hd : δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ := by
    rw [hs', Category.assoc, hc hb]
    simp [N]
  have h₄ := bigJFixed_retract_triangle ht P R N ha h₃ hd
  simpa only [N, hψ, Category.assoc, R.retract_assoc, Category.comp_id, Category.id_comp] using h₄

end HodgeAtoms.Stack
