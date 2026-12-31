module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms.Stack

universe u v w

public section

/-- Factor a morphism out of the middle term of a distinguished triangle through the second
morphism when the middle term is a retract of a finite biproduct of objects with no morphisms
to the target. -/
theorem affineObstruction_triangle_factor
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [hC : Pretriangulated C]
    {T : Triangle C} (hT : T ∈ distinguishedTriangles) {Z : C}
    {I : Type w} [Finite I] (F : I → C) [HasBiproduct F]
    (s : T.obj₁ ⟶ ⨁ F) (r : (⨁ F) ⟶ T.obj₁) (hr : s ≫ r = 𝟙 T.obj₁)
    (hF : ∀ i, Subsingleton (F i ⟶ Z)) :
    Function.Surjective (fun g : T.obj₃ ⟶ Z => T.mor₂ ≫ g) := by
  intro f
  have hzero : r ≫ T.mor₁ ≫ f = 0 := by
    refine CategoryTheory.Limits.biproduct.hom_ext' (f := F) _ _ ?_
    intro i
    exact Subsingleton.elim _ _
  have hmor₁ : T.mor₁ ≫ f = 0 := by
    have h := congrArg (fun g : (⨁ F) ⟶ Z => s ≫ g) hzero
    rw [CategoryTheory.Limits.comp_zero] at h
    rw [← Category.assoc, hr, Category.id_comp] at h
    exact h
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f hmor₁
  exact ⟨g, hg.symm⟩

end

end HodgeAtoms.Stack
