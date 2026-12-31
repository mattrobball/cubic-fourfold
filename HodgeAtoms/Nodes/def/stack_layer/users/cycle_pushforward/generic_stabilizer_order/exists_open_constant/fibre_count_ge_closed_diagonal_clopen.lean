module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The diagonal of a finite, formally unramified morphism locally of finite presentation is
both open and closed. -/
@[blueprint "fibre_count_ge_closed_diagonal_clopen"]
theorem fibre_count_ge_closed_diagonal_clopen {I T : Scheme.{u}} (p : I ⟶ T)
    [IsFinite p] [FormallyUnramified p] [LocallyOfFinitePresentation p] :
    IsOpenImmersion (Limits.pullback.diagonal p) ∧
      IsClosedImmersion (Limits.pullback.diagonal p) := by
  constructor <;> infer_instance

end HodgeAtoms.Stack.IntegralSubstack
