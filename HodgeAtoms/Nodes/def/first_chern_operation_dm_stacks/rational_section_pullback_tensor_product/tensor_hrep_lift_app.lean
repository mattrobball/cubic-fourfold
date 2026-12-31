module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.RingTransport

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe w

/-- The first and second components of a cartesian lift of sheaf morphisms, evaluated at a
section, are the evaluations of the two morphisms. -/
theorem tensor_hrep_lift_app_apply {C : Type w} [Category.{w} C]
    {J : GrothendieckTopology C} [CartesianMonoidalCategory (Sheaf J (Type w))]
    {T X Y : Sheaf J (Type w)} (f : T ⟶ X) (g : T ⟶ Y) (W : Cᵒᵖ) (z : T.obj.obj W) :
    (CartesianMonoidalCategory.fst X Y).hom.app W
        ((CartesianMonoidalCategory.lift f g).hom.app W z) = f.hom.app W z ∧
      (CartesianMonoidalCategory.snd X Y).hom.app W
        ((CartesianMonoidalCategory.lift f g).hom.app W z) = g.hom.app W z := by
  constructor
  · have h := congrArg (fun φ => φ.hom.app W z) (CartesianMonoidalCategory.lift_fst f g)
    rw [Stacks.CategoryTheory.Sheaf.comp_hom_app_apply] at h
    exact h
  · have h := congrArg (fun φ => φ.hom.app W z) (CartesianMonoidalCategory.lift_snd f g)
    rw [Stacks.CategoryTheory.Sheaf.comp_hom_app_apply] at h
    exact h

end HodgeAtoms.Stack
