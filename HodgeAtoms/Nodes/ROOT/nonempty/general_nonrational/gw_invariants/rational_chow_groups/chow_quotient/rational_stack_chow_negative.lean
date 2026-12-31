module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient

@[expose] public section

open TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The rational Chow group of a stack in groupoids vanishes in negative degrees. -/
@[blueprint "rational_stack_chow_negative"]
theorem rationalChowGroup_subsingleton_of_neg
    (X : StackInGroupoids.{u}) (k : ℤ) (hk : k < 0) :
    Subsingleton (rationalChowGroup X k) := by
  have : Subsingleton (cyclesOfDimension X k) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have eq_zero (c : cyclesOfDimension X k) : c.val = 0 := by
      apply Function.locallyFinsuppWithin.ext
      intro x
      by_contra hx
      obtain ⟨m, _, hm⟩ := (Function.locallyFinsuppWithin.mem_supported.mp c.property) hx
      exact (not_lt_of_ge (hm ▸ Int.natCast_nonneg m)) hk
    exact (eq_zero a).trans (eq_zero b).symm
  have : Subsingleton (ChowGroup X k) := ChowGroup.cycleClass_surjective.subsingleton
  change Subsingleton (ℚ ⊗[ℤ] ChowGroup X k)
  infer_instance

end HodgeAtoms.Stack
