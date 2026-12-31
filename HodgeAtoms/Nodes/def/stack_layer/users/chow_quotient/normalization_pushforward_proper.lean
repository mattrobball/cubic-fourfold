module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

/-!
# The normalization of an integral closed substack is proper over the ambient stack

New-layer restatement (stacks over a separated Noetherian base scheme `B`, any universe `u`) of the old
`normalization_pushforward_proper` (stated there over `Spec ℂ` at universe 0; nothing in it uses
the complex numbers). The base is separated and Noetherian because normalization data read function fields on
the selected coarse spaces, which ask for it.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- For a separated finite-type Deligne–Mumford stack `X` over a separated Noetherian scheme `B`, an integral
closed substack `W` of `X` and a normalization datum `ν : S ⟶ W`, the composite of `ν` with the
inclusion `W ⟶ X`, a morphism over `B`, is proper. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_pushforward_proper"]
theorem normalization_pushforward_proper {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (ν : normalizationDatum X W) :
    IsProperMorphismDMStacks (X := ν.source) (Y := X)
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
      ⟨W.isDeligneMumford, W.isSeparated, W.isFiniteType⟩
      (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) := by
  exact dmStackProperComposition
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
    (closedSubstack_inherits_stack_properties X W)
    ⟨W.isDeligneMumford, W.isSeparated, W.isFiniteType⟩
    ν.nu (ClosedSubstack.inclusionOver X W.W)
    (normalization_morphism_proper X W ν)
    (closed_inclusion_proper X W)

end HodgeAtoms.Stack
