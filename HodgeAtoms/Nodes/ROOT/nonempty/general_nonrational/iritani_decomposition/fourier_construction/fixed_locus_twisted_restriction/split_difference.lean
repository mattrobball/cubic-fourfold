module
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Retract
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
/-- Splitting the second projector preserves separation and changes
equivariance of the differences into equivariance of the actions. -/
theorem bigJFixed_split_difference {C : Type*} [Category* C] [Preadditive C] {X Y R : C}
    (a π : X ⟶ X) (b q : Y ⟶ Y) (o : X ⟶ Y)
    (P : Retract R Y) (hq : P.r ≫ P.i = q)
    (ha : π ≫ (a - 𝟙 _) = 0 ∧ (a - 𝟙 _) ≫ π = 0 ∧ IsIso (a - 𝟙 _ + π) ∧ π ≫ π = π)
    (hb : q ≫ (b - 𝟙 _) = 0 ∧ (b - 𝟙 _) ≫ q = 0 ∧ IsIso (b - 𝟙 _ + q) ∧ q ≫ q = q)
    (ho : (a - 𝟙 _) ≫ o = o ≫ (b - 𝟙 _)) :
    π ≫ (a - 𝟙 _) = 0 ∧ (a - 𝟙 _) ≫ π = 0 ∧ IsIso (a - 𝟙 _ + π) ∧ π ≫ π = π ∧
    P.i ≫ (b - 𝟙 _) = 0 ∧ (b - 𝟙 _) ≫ P.r = 0 ∧ IsIso (b - 𝟙 _ + P.r ≫ P.i) ∧
    a ≫ o = o ≫ b := by
  subst q
  refine ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,?_,?_,hb.2.2.1,?_⟩
  · simpa only [← Category.assoc, P.retract, Category.id_comp, comp_zero] using
      congrArg (P.i ≫ ·) hb.1
  · simpa only [Category.assoc, P.retract, Category.comp_id, zero_comp] using
      congrArg (· ≫ P.r) hb.2.1
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id] at ho
    exact sub_left_inj.mp ho
end HodgeAtoms.Stack
