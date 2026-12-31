module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two consecutive morphisms of triangles compose to zero if the middle triangle
is distinguished and the second component of the first morphism and the third
component of the second morphism vanish. -/
theorem bigJFixed_triangle_vanish {L T R : Triangle C} (hT : T ∈ distTriang C)
    (f : L ⟶ T) (g : T ⟶ R) (hf : f.hom₂ = 0) (hg : g.hom₃ = 0) : f ≫ g = 0 := by
  apply Triangle.hom_ext
  · change f.hom₁ ≫ g.hom₁ = 0
    apply (shiftFunctor C (1 : ℤ)).map_injective
    have h : f.hom₁ ≫ T.mor₁ = 0 := by rw [← f.comm₁, hf, comp_zero]
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₁ T hT (f.hom₁⟦(1 : ℤ)⟧')
      (by rw [← Functor.map_comp, h, Functor.map_zero])
    rw [Functor.map_comp, hk, Category.assoc, g.comm₃, hg, zero_comp, comp_zero, Functor.map_zero]
  · change f.hom₂ ≫ g.hom₂ = 0
    rw [hf, zero_comp]
  · change f.hom₃ ≫ g.hom₃ = 0
    rw [hg, comp_zero]

end HodgeAtoms.Stack
