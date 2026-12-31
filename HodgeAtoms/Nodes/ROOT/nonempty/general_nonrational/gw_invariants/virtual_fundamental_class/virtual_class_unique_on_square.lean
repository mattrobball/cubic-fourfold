module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_slice_clauses

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.slice_comparison

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u₁ u₂

/-- On one fixed comparison square, the stable-map virtual-class specification has at most one
solution: two rational Chow degree families whose slice clauses
[`StableMapSliceClauses`] hold on the same maps are equal. -/
@[blueprint "stable_map_virtual_class_unique_on_square"]
theorem IsVirtualFundamentalClassOnSlice_unique
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    {z z' : RationalChowDegreeFamily (stableMapDMRealization Y n β).X}
    (hz : StableMapSliceClauses Y d n β z p q)
    (hz' : StableMapSliceClauses Y d n β z' p q) :
    z = z' := by
  exact StableMapSliceClauses.eq_of_iso_squares Y d n β p p q q (Iso.refl _) hz hz'

end HodgeAtoms.Stack
