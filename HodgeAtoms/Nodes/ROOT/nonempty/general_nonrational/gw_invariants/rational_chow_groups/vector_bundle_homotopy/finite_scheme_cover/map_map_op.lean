module

public import Mathlib.AlgebraicGeometry.Restrict

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Restricting twice is restricting along the composite. -/
theorem map_map_op (F : Scheme.{u}ᵒᵖ ⥤ Type u) {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C)
    (m : F.obj (op C)) : F.map g.op (F.map f.op m) = F.map (g ≫ f).op m := by
  rw [op_comp, F.map_comp]; rfl

end HodgeAtoms.Stack
