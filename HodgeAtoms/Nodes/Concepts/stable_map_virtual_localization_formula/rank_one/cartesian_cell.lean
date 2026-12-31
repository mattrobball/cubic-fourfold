module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

/-!
# The cell of a 2-Cartesian square
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A 2-Cartesian square of stacks has an invertible 2-cell between its two composites. -/
theorem exists_cell_of_isTwoCartesian {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) :
    ∃ (e : (top ≫ right : A.toSchPseudofunctor ⟶ D.toSchPseudofunctor) ≅ left ≫ bottom)
      (sq : TwoCartesianSquare right bottom), sq.apex = A.toSchPseudofunctor ∧
        HEq sq.fst top ∧ HEq sq.snd left ∧ HEq sq.comm e := by
  obtain ⟨sq, h₁, h₂, h₃⟩ := h
  have key : ∀ (F : SchPseudofunctor.{u}) (hF : sq.apex = F) (t : F ⟶ B.toSchPseudofunctor)
      (l : F ⟶ C.toSchPseudofunctor), HEq sq.fst t → HEq sq.snd l →
      ∃ e : t ≫ right ≅ l ≫ bottom, HEq sq.comm e := by
    rintro F rfl t l ht hl
    obtain rfl := eq_of_heq ht
    obtain rfl := eq_of_heq hl
    exact ⟨sq.comm, HEq.rfl⟩
  obtain ⟨e, he⟩ := key _ h₁ top left h₂ h₃
  exact ⟨e, sq, h₁, h₂, h₃, he⟩

end HodgeAtoms
