module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_lft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Any morphism over `B` from a proper Deligne–Mumford stack `X` over `B` to a separated
Deligne–Mumford stack `Y` of finite type over `B` is a proper morphism of Deligne–Mumford stacks. -/
@[blueprint "proper_dm_stack_hom_is_proper"]
theorem properDMStack_hom_isProper {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hXproper : dmFiniteTypeProperStacks.IsProperStack X)
    (p : StackOver.Hom X Y) :
    IsProperMorphismDMStacks hX hY p := by
  exact ⟨properDMStack_hom_isProper_qc hX hY hXproper p,
    properDMStack_hom_isProper_lft hX hY hXproper p,
    properDMStack_hom_isProper_sep hX hY hXproper p,
    properDMStack_hom_isProper_closed hX hY hXproper p⟩

end HodgeAtoms.Stack
