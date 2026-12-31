module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso

public section

namespace HodgeAtoms.Stack

open CategoryTheory

universe u

/-- A functor carries a commuting source isomorphism to the corresponding
commuting comparison after postcomposition. -/
theorem functorMapSourceComparison
    {C D : Type u} [Category C] [Category D]
    (F : C ⥤ D) {X Y Z W : C}
    (e : Iso X Y) (f : Y ⟶ Z) (g : X ⟶ Z)
    (h : e.hom ≫ f = g) (k : Z ⟶ W) :
    F.map e.hom ≫ F.map (f ≫ k) = F.map (g ≫ k) := by
  rw [← Functor.map_comp, ← Category.assoc, h]

end HodgeAtoms.Stack
