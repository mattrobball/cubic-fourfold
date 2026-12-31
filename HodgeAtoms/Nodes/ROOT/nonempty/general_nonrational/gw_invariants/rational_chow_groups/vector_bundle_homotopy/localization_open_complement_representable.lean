module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.closed_substack_avoidance_open_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.full_subcategory_open_base_change_representation

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The inclusion of the substack defined by field-point avoidance of `Z₀` is a
representable open immersion. Over a test scheme, the representing scheme is the open
complement of the closed subscheme obtained by pulling back `Z₀`. -/
@[blueprint "localization_open_complement_representable"]
theorem chowLocalizationOpenComplementRepresentable
    {B : Scheme.{u}} (X : StackOver B) (Z₀ : ClosedSubstack X.X) :
    representableOpenImmersion X.X.toSchPseudofunctor
      (Z₀.openComplement X).1.X.toSchPseudofunctor (Z₀.openComplement X).2.left := by
  unfold representableOpenImmersion
  refine ⟨(Z₀.openComplement X).1.X.isGroupoid, X.X.isGroupoid, ?_⟩
  intro T t
  have hclosed := Z₀.isClosedImmersion
  obtain ⟨R, hR⟩ := hclosed.2.2 T t
  obtain ⟨V, hV⟩ := @closedSubstackAvoidanceOpenFactor _ X Z₀ _ t
    Z₀.isClosedUnderMapObj R hR
  let P := Z₀.openComplementObjects X.X
  obtain ⟨R', e, hopen⟩ := fullSubcategoryOpenBaseChangeRepresentation
    P t V hV
  exact ⟨R', V.toScheme, e, hopen⟩

end HodgeAtoms.Stack
