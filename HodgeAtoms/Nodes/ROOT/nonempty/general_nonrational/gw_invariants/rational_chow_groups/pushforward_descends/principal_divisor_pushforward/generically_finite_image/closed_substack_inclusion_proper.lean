module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_lft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_closed

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The inclusion of a closed substack of a separated finite-type Deligne–Mumford stack over a
scheme `B` is a proper morphism of separated finite-type Deligne–Mumford stacks over `B`. -/
@[blueprint "generically_finite_image.closed_substack_inclusion_proper"]
theorem closedSubstack_inclusionOver_isProper {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : ClosedSubstack X.X)
    (hZ : IsDeligneMumford (Z.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.toStackOver X)) :
    IsProperMorphismDMStacks hZ hX (Z.inclusionOver X) := by
  refine ⟨?qc, ?lft, ?diag, ?closed⟩
  case qc =>
    exact closedSubstack_inclusionOver_qc hX Z hZ
  case lft =>
    exact closedSubstack_inclusionOver_lft hX Z hZ
  case diag =>
    exact closedSubstack_inclusionOver_diagonal hX Z hZ
  case closed =>
    exact closedSubstack_inclusionOver_closed hX Z hZ

end HodgeAtoms.Stack
