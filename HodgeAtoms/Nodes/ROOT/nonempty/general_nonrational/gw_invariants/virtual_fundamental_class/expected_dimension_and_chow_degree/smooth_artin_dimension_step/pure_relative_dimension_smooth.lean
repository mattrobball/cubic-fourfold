module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.Topology.KrullDimension.Local
public import StacksFrontier.Topology.Dimension.Krull
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import Mathlib.AlgebraicGeometry.Fiber

/-! # Local dimension along a smooth morphism of pure relative dimension -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The two library versions of the local Krull dimension of a space at a point agree. -/
theorem stacksKrullDimAt_eq_tauCeti {X : Type*} [TopologicalSpace X] (x : X) :
    Stacks.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt X x := by
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun ⟨U, hUo, hxU⟩ => ?_
    exact iInf_le_of_le ⟨U, hxU, hUo⟩ le_rfl
  · refine le_iInf fun ⟨U, hxU, hUo⟩ => ?_
    exact iInf_le_of_le ⟨U, hUo, hxU⟩ le_rfl

/-- For a smooth morphism of pure relative dimension `r` between locally Noetherian schemes, the
local dimension of the source at a point is the local dimension of the target plus `r`. -/
theorem krullDimAt_eq_add_of_smooth_of_pureRelativeDimension {V W : Scheme.{u}}
    [IsLocallyNoetherian V] [IsLocallyNoetherian W] (β : V ⟶ W) [Smooth β] (r : ℕ)
    [PureRelativeDimension r β] (x : V) :
    TauCeti.topologicalKrullDimAt V x =
      TauCeti.topologicalKrullDimAt W (β x) + ((r : ℕ∞) : WithBot ℕ∞) := by
  have h1 :=
    Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_add_topologicalKrullDimAt_fiber_of_smooth β x
  rw [stacksKrullDimAt_eq_tauCeti, stacksKrullDimAt_eq_tauCeti, stacksKrullDimAt_eq_tauCeti] at h1
  rw [h1]
  let _ := β.fiberOverSpecResidueField (β x)
  have _ : LocallyOfFiniteType (β.fiber (β x) ↘ Spec (W.residueField (β x))) :=
    inferInstanceAs (LocallyOfFiniteType (β.fiberToSpecResidueField (β x)))
  exact congrArg (_ + ·) (topologicalKrullDimAt_eq_of_isPureDimensional
    (W.residueField (β x)) (PureRelativeDimension.isPureDimensional_fiber β (β x)) _)

end HodgeAtoms.Stack
