module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import StacksFrontier.Topology.Dimension.Krull

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms

universe u

/-- A prestable family is flat, locally of finite presentation and proper, and every fibre
has local dimension at most one at every point of the source. -/
theorem nodalEtaleHyps {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f] :
    Flat f ∧ LocallyOfFinitePresentation f ∧ IsProper f ∧
      ∀ x : C, Stacks.topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ 1 :=
  ⟨inferInstance, inferInstance, inferInstance, fun x =>
    (Stacks.topologicalKrullDimAt_le_topologicalKrullDim (f.asFiber x)).trans
      (TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le (f x))⟩

end HodgeAtoms
