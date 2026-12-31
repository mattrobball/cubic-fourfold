module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The stable-map stack `M_{0,n}(Y, β)` is Deligne–Mumford, separated and of finite type. -/
@[blueprint "stable_map_dm_separated_finite_type"]
theorem stableMapDMRealization_dm (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    IsDeligneMumford (stableMapDMRealization Y n β).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (stableMapDMRealization Y n β) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (stableMapDMRealization Y n β) := by
  obtain ⟨_, _, hMft, hMdm, hMsep, _⟩ := stableMapDMRealization_properties.{0} Y n β
  exact ⟨hMdm, hMsep, hMft⟩

end HodgeAtoms.Stack
