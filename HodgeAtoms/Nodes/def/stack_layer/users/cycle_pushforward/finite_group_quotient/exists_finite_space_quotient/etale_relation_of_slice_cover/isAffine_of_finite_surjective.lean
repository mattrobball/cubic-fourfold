module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import StacksFrontier.AlgebraicGeometry.Limits.AffineFromFiniteSurjective

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme admitting a finite surjective map from an affine scheme is affine
(Stacks Project, Limits, Lemma 32.11.1, Tag 01ZT). -/
@[blueprint "isAffine_of_finite_surjective"]
theorem isAffine_of_finite_surjective {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsFinite g] [Surjective g] [IsAffine X] : IsAffine Y :=
  Stacks.AffineFromFiniteSurjective.isAffine_of_finite_surjective g

end HodgeAtoms.Stack
