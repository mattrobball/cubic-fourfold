module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
/-- The total space of a prestable family over an integral scheme is reduced. -/
theorem isReduced_total_of_prestableFamily {X S : Scheme.{0}} (f : X ⟶ S) [PrestableFamily f]
    [AlgebraicGeometry.IsIntegral S] : AlgebraicGeometry.IsReduced X := by
  have hn := (inferInstance : PrestableFamily f).atWorstNodalOfRelativeDimensionOne
  haveI : AlgebraicGeometry.GeometricallyReduced f := hn.geometricallyReduced
  haveI : Flat f := ((atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField f).1 hn).1
  haveI : Finite (irreducibleComponents S) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  exact AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents f
end HodgeAtoms
