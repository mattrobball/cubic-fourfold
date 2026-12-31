module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle_exists_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The image in rational Chow of the fundamental cycle of a closed substack. -/
@[blueprint "dm_closed_substack_fundamental_chow_class"]
def closedSubstackFundamentalChowClass {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (d : ℤ) : rationalChowGroup X.X d :=
  let α := (closedSubstackFundamentalCycle_existsUnique X hX W d).exists.choose
  (rationalChowQuotientComparison X hX d).exists.choose (Submodule.Quotient.mk α)

end HodgeAtoms.Stack
