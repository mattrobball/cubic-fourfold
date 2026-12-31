module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_slice_clauses
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_slice_clauses

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u₁ u₂

/-- Unfolding equation for the stable-map slice clauses as the corresponding instance of
`IsVirtualFundamentalClassOnSlice` on the canonical two-fibre-product square. -/
theorem StableMapSliceClauses_def
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X)
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B) :
    StableMapSliceClauses Y d n β z p q ↔
      IsVirtualFundamentalClassOnSlice Y d n β (stableMapDMRealization Y n β) p q
        (TauCeti.Stack.twoFiberProduct.fst p q)
        (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) z :=
  Iff.rfl

end HodgeAtoms.Stack
