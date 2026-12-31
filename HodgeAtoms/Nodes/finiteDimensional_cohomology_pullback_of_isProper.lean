module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

public section

universe u

open TauCeti AlgebraicGeometry Scheme.Modules CategoryTheory

namespace HodgeAtoms

/-- The degree-`i` cohomology of the pullback of a finitely presented sheaf of modules
to a proper scheme over a field is finite-dimensional.

This is the finite-dimensionality hypothesis for the additivity of the degree of a line bundle
over a union of closed subschemes applied to the cover by the irreducible components of a
proper curve (`step (iv)` of `seidel_fixed_pointwise`). -/
@[blueprint "finiteDimensional_cohomology_pullback_of_isProper"]
theorem finiteDimensional_cohomology_pullback_of_isProper {k : Type u} [Field k]
    {Y X : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (M : X.Modules) [M.IsFinitePresentation] (f : Y ⟶ X) (i : ℕ) :
    FiniteDimensional k (Cohomology ((pullback f).obj M) i) :=
  finite_cohomology_of_isProper k ((pullback f).obj M) i

end HodgeAtoms
