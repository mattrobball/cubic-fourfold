module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Invariance of both absolute arrows passes to any distinguished triangle
with the same transitivity map, by the two exact Hom sequences. -/
theorem bigJFixed_series_domain {A B G D : C}
    {a : A ⟶ G} {t : G ⟶ D} {b : D ⟶ A⟦(1 : ℤ)⟧}
    {p : B ⟶ G} {m : D ⟶ B⟦(1 : ℤ)⟧}
    (h : Triangle.mk a t b ∈ distTriang C) (h' : Triangle.mk p t m ∈ distTriang C)
    (l : G ⟶ G) (u : D ⟶ D)
    (ha : 𝟙 _ ≫ a = a ≫ l) (ht : l ≫ t = t ≫ u)
    (hb : u ≫ b = b ≫ (𝟙 A)⟦(1 : ℤ)⟧') :
    p ≫ l = p ∧ t ≫ u = l ≫ t ∧ u ≫ m = m := by
  obtain ⟨r,hr⟩ : ∃ r, p = r ≫ a :=
    Triangle.coyoneda_exact₂ _ h p (comp_distTriang_mor_zero₁₂ _ h')
  obtain ⟨s,hs⟩ : ∃ s, m = b ≫ s :=
    Triangle.yoneda_exact₃ _ h m (comp_distTriang_mor_zero₂₃ _ h')
  refine ⟨?_,ht.symm,?_⟩
  · rw [hr,Category.assoc,← ha,Category.id_comp]
  · rw [hs,← Category.assoc,hb,CategoryTheory.Functor.map_id,Category.comp_id]

end HodgeAtoms.Stack
