module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
import StacksFrontier.AlgebraicGeometry.Intersection.MovingLemma.FiniteProjectionFlat
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FiniteProjectionDeRhamInjective

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A finite surjective morphism between integral schemes smooth over a field is flat, and
locally free of constant positive degree. -/
theorem finiteLocallyFree_of_finite_surjective {K : Type u} [Field K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    [Smooth sX] [Smooth sY] [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [Surjective f] :
    Flat f ∧ ∃ d : ℕ, 0 < d ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d := by
  have hf : Flat f := Stacks.AlgebraicGeometry.flat_of_locallyQuasiFinite_of_isRegular K sY f
    (Stacks.AlgebraicGeometry.isRegular_of_smooth_over_field sX)
    (Stacks.AlgebraicGeometry.isRegular_of_smooth_over_field sY)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  exact ⟨hf, Stacks.WeilDeRham.exists_pos_isFiniteLocallyFreeOfRank_of_isFinite_flat f⟩

end HodgeAtoms.Stack
