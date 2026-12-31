module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack

/-! # The stack of marked curves has groupoid values -/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every morphism between families of marked prestable curves of genus zero over a scheme, as
objects of the stack of marked curves, is an isomorphism. -/
theorem markedCurveStack_isGroupoid (n : ℕ) (T : Scheme.{u}ᵒᵖ) :
    IsGroupoid ((markedCurveStack.{u} n).obj ⟨T⟩) := by
  change IsGroupoid (ShrinkHoms ((markedCurveFamilies n).obj ⟨op T.unop⟩))
  have : IsGroupoid ((markedCurveFamilies n).obj ⟨op T.unop⟩) := by
    change IsGroupoid (ObjectProperty.FullSubcategory
      (fun X : Core (MarkedCurveFamily T.unop n) => X.of.GenusZero))
    exact isGroupoid_of_reflects_iso (ObjectProperty.ι _)
  exact isGroupoid_of_reflects_iso (ShrinkHoms.inverse _)

end HodgeAtoms.Stack
