module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Specialize the inhabited stable-range specification to nonzero degree. -/
abbrev actualStabilizationWithSpec
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) :=
  actualStabilizationStableRangeSpec Y n β (Or.inl hβ)

section

attribute [local instance] degreeStableMapProperty_isClosed

/-- The four components used by the last-marking comparison, represented by the
subtype specified by `actualStabilizationWithSpec`. -/
@[blueprint "HodgeAtoms.Stack.ActualStabilizationData"]
def ActualStabilizationData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) : Type 1 :=
  Subtype (actualStabilizationWithSpec Y n β hβ).1

end

end HodgeAtoms.Stack
