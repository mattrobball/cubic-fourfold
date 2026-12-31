module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_pure_dim_zero
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representable open immersion of stacks is flat and has pure relative dimension zero
in the senses defined using étale atlases after base change by schemes. -/
@[blueprint "representable_open_immersion_flat_pure_zero"]
theorem representableOpenImmersion_flat_pure_zero {X Y : SchPseudofunctor.{u}}
    (f : Y.StrongTrans X)
    (h : representableOpenImmersion X Y f) :
    IsFlatMorphismDMStacks f ∧ IsPureRelativeDimensionDMStacks f 0 := by
  exact ⟨representableOpenImmersion_flat f h,
    representableOpenImmersion_pure_dim_zero f h⟩

end HodgeAtoms.Stack
