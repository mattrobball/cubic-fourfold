module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.Topology.KrullDimension

import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.fiber_dimension_locally_constant

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The locus of geometrically integral fibers of Krull dimension `d` is open. -/
@[blueprint "proper_flat_integral_fiber_dimension_locus"]
theorem properFlat_integralFiberDimension_locus {S X : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (d : ℕ) :
    IsOpen {s : S | GeometricallyIntegral (f.fiberToSpecResidueField s) ∧
      topologicalKrullDim ↥(f.fiber s) = d} := by
  exact (properFlat_geometricallyIntegralFiber_locus f).inter
    ((properFlat_fiberDimension_locallyConstant f).isOpen_fiber d)

end HodgeAtoms
