module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Logic.Function.Iterate

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- An arrow that intertwines two endomorphisms intertwines their iterated
squares. -/
theorem bigJFixed_iterate_square_comm {C : Type*} [Category* C] {X Y : C} {a : X ⟶ X}
    {b : Y ⟶ Y} {f : X ⟶ Y} (h : a ≫ f = f ≫ b) (N : ℕ) :
    (fun v : X ⟶ X => v ≫ v)^[N] a ≫ f = f ≫ (fun v : Y ⟶ Y => v ≫ v)^[N] b := by
  induction N generalizing a b with
  | zero => exact h
  | succ N ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (by rw [Category.assoc, h, ← Category.assoc, h, Category.assoc])

/-- A functor sends the iterated square of an endomorphism to the iterated
square of its image. -/
theorem bigJFixed_iterate_square_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X : C} (a : X ⟶ X) (N : ℕ) :
    F.map ((fun v : X ⟶ X => v ≫ v)^[N] a) =
      (fun v : F.obj X ⟶ F.obj X => v ≫ v)^[N] (F.map a) := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Functor.map_comp]

end HodgeAtoms.Stack
