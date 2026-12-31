module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.LocallyConstant.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyConstant

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The Krull dimension of the fibers of a proper flat finitely presented morphism
is locally constant. -/
@[blueprint "proper_flat_fiber_dimension_locally_constant"]
theorem properFlat_fiberDimension_locallyConstant {S X : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    IsLocallyConstant fun s : S ↦ topologicalKrullDim ↥(f.fiber s) := by
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  exact Stacks.AlgebraicGeometry.isLocallyConstant_fiberDimension f hfp

end HodgeAtoms
