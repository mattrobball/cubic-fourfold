module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry

universe u₁ u₂

/-- Equation lemma: `StableMapVirtualClassWithDegree Y d n β z` is
`IsVirtualFundamentalClass Y n β z`. -/
theorem StableMapVirtualClassWithDegree_eq
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X) :
    StableMapVirtualClassWithDegree.{u₁, u₂} Y d n β z =
      IsVirtualFundamentalClass Y n β z := by
  rfl

end HodgeAtoms.Stack
