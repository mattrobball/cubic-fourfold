module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A rational Chow class is the fundamental class in degree `n` when it is the image of the
fundamental cycle of the whole stack. Coefficients are the generic stalk lengths on étale
atlases, not 1: on `Spec k[ε]/(ε²)` the unique component has coefficient 2. -/
@[blueprint "HodgeAtoms.Stack.IsFundamentalRationalClass"]
noncomputable def IsFundamentalRationalClass {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (n : ℤ) (c : rationalChowGroup X.X n) : Prop :=
  ∃ W : ClosedSubstack X.X,
    IsIso (ClosedSubstack.inclusionOver X W).left ∧
    IsClosedSubstackFundamentalCycle X hX W n
      ((closedSubstackFundamentalCycle_existsUnique X hX W n).exists.choose) ∧
    c = closedSubstackFundamentalChowClass X hX W n

end HodgeAtoms.Stack
