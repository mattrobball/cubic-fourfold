module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]
variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Compatible projectors on the second and third vertices lift in both
directions to a distinguished triangle on the projected arrow. -/
theorem bigJFixed_triangle_lift {A B Z X Y : C} {a : A ⟶ B} {b : B ⟶ Z}
    {δ : Z ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk a b δ ∈ distTriang C)
    (P : Retract X B) (Q : Retract Y Z) (hb : b ≫ Q.r ≫ Q.i = P.r ≫ P.i ≫ b) :
    ∃ (W : C) (u : W ⟶ X) (w : Y ⟶ W⟦(1 : ℤ)⟧),
      let L := Triangle.mk u (P.i ≫ b ≫ Q.r) w
      L ∈ distTriang C ∧ ∃ (f : L ⟶ Triangle.mk a b δ) (p : Triangle.mk a b δ ⟶ L),
        f.hom₂ = P.i ∧ f.hom₃ = Q.i ∧ p.hom₂ = P.r ∧ p.hom₃ = Q.r := by
  obtain ⟨D, u, v, ht⟩ := distinguished_cocone_triangle₁ (P.i ≫ b ≫ Q.r)
  have hi : (P.i ≫ b ≫ Q.r) ≫ Q.i = P.i ≫ b := by
    simp only [Category.assoc, hb, P.retract_assoc]
  have hr : b ≫ Q.r = P.r ≫ P.i ≫ b ≫ Q.r := by
    rw [← Category.assoc P.i, ← Category.assoc, ← hb, Category.assoc, Category.assoc,
      Q.retract, Category.comp_id]
  obtain ⟨f, hf, hf'⟩ := complete_distinguished_triangle_morphism₁ _ _ ht h P.i Q.i hi
  obtain ⟨p, hp, hp'⟩ := complete_distinguished_triangle_morphism₁ _ _ h ht P.r Q.r hr
  exact ⟨D, u, v, ht, Triangle.homMk _ _ f P.i Q.i hf hi hf',
    Triangle.homMk _ _ p P.r Q.r hp hr hp', rfl, rfl, rfl, rfl⟩

end HodgeAtoms.Stack
