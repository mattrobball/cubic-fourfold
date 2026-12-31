module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The curve of a pulled-back marked map is the base change of the original curve. -/
theorem markedMapPull_exists_isPullback_curve {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {A B : Over S} (a : B ⟶ A) (X : MarkedMapObject sY A.hom n) :
    ∃ r : ((markedMapPull sY n a).obj X).of.obj.curve.total ⟶ X.of.obj.curve.total,
      IsPullback r ((markedMapPull sY n a).obj X).of.obj.curve.toBase
        X.of.obj.curve.toBase a.left := by
  have h : ((markedMapPull sY n a).obj X).of.obj.curve = X.of.obj.curve.pullback a.left := by
    rfl
  rw [h]
  exact ⟨pullback.fst _ _, IsPullback.of_hasPullback _ _⟩

end HodgeAtoms.Stack
