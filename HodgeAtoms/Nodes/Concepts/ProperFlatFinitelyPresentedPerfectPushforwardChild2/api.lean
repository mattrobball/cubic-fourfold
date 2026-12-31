module

public import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
import all HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.Defs

public section

open AlgebraicGeometry

namespace HodgeAtoms.Nodes.Concepts

universe u d

/-- The perfectness predicate on scheme modules agrees with the predicate
used by the unbounded perfect pushforward theorem. -/
theorem schemeDerivedIsPerfect_iff_stacks {X : Scheme.{u}} [hD : HasDerivedCategory.{d} X.Modules]
    (K : DerivedCategory X.Modules) :
    schemeDerivedIsPerfect K ↔
      @Stacks.Cohomology.PerfectComplexes.IsPerfect X.toRingedSpace hD K :=
  Iff.rfl

end HodgeAtoms.Nodes.Concepts
