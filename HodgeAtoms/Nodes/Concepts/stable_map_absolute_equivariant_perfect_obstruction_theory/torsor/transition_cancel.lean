module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Category.Basic
public section
open CategoryTheory
namespace HodgeAtoms

/-- Cancel the comparison of the final vertices after the two path calculations. -/
theorem dmTransitionVertexCancel {C : Type*} [Category* C]
    {a b u v w y A W : C} {i : b ⟶ a} {j : v ⟶ u} {k : y ⟶ w}
    {f : a ⟶ A} {s : w ⟶ W} {r : a ⟶ w} {h' : u ⟶ b} {e : v ⟶ y} {α : W ⟶ A}
    {z : v ⟶ A} (hf : f = r ≫ s ≫ α)
    (left : j ≫ h' ≫ i ≫ f = z) (right : z = e ≫ k ≫ s ≫ α)
    [IsIso s] [IsIso α] : j ≫ h' ≫ i ≫ r = e ≫ k := by
  rw [← cancel_mono (s ≫ α)]
  simp only [Category.assoc]
  rw [← hf, left, right]
end HodgeAtoms
