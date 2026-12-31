module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.def.stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.stack_top_is_closed_substack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

@[blueprint "def.ordinary_fundamental_class_of_smooth_dm_stack_in_rational_chow"]
def ordinaryFundamentalClass {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (D : ℤ)
    (hDM : IsDeligneMumford X.X)
    (hSeparated : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFiniteType : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (_hSmooth : SmoothAlgebraicStackOfDimension X D) :
    rationalChowGroup X.X D :=
  closedSubstackFundamentalChowClass X ⟨hDM, hSeparated, hFiniteType⟩
    (Classical.choose (top_isClosedSubstack X.X)) D

end HodgeAtoms.Stack
