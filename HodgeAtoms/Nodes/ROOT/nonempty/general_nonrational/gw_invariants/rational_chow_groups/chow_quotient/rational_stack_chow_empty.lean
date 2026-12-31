module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient

@[expose] public section

open TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The rational Chow group of a stack in groupoids with no points vanishes in every degree. -/
@[blueprint "rational_stack_chow_empty"]
theorem rationalChowGroup_subsingleton_of_isEmpty
    (X : StackInGroupoids.{u}) (k : ℤ) [IsEmpty (StackPoints X)] :
    Subsingleton (rationalChowGroup X k) := by
  have : Subsingleton (cyclesOfDimension X k) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    apply Function.locallyFinsuppWithin.ext
    intro x
    exact isEmptyElim x
  have : Subsingleton (ChowGroup X k) := ChowGroup.cycleClass_surjective.subsingleton
  change Subsingleton (ℚ ⊗[ℤ] ChowGroup X k)
  infer_instance

end HodgeAtoms.Stack
