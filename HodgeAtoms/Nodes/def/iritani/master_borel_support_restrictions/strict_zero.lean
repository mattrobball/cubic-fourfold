module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import StacksFrontier.AlgebraicGeometry.Spaces.InfiniteFibreContractedPiece
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingFamilyClosedPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A regular section on an open of a smooth complex scheme is zero if its value
at every complex point of the open is zero. -/
theorem regularSection_zero_of_evaluate {Y : Over S} [Smooth Y.hom]
    (U : Y.left.Opens) (q : Γ(Y.left, U))
    (hq : ∀ y : ComplexPoint Y, y.underlying ∈ U → Point.evaluate U q y = 0) :
    q = 0 := by
  have : AlgebraicGeometry.IsReduced Y.left := Scheme.Hom.isReduced_of_smooth Y.hom
  have : JacobsonSpace Y.left :=
    Stacks.AlgebraicGeometry.jacobsonSpace_of_locallyOfFiniteType_over_field Y.hom
  apply eq_zero_of_basicOpen_eq_bot
  refine eq_bot_iff.mpr ?_
  intro y hy
  obtain ⟨x, hx, hclosed⟩ :=
    Stacks.AlgebraicGeometry.exists_isClosed_singleton_mem_of_isLocallyClosed
      («S» := (Y.left.basicOpen q : Set Y.left)) ⟨y, hy⟩ (Y.left.basicOpen q).isOpen.isLocallyClosed
  let z : ComplexPoint Y := Over.homMk (pointOfClosedPoint Y.hom x hclosed)
    (pointOfClosedPoint_comp Y.hom x hclosed)
  have hz : z.underlying = x :=
    pointOfClosedPoint_apply Y.hom x hclosed (IsLocalRing.closedPoint ℂ)
  have hzB : z.underlying ∈ Y.left.basicOpen q := by rw [hz]; exact hx
  have hzU := Y.left.basicOpen_le q hzB
  exact False.elim (((Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero q z hzU).mp hzB)
    (hq z hzU))

end HodgeAtoms
