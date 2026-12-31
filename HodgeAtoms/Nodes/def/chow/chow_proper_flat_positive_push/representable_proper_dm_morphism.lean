module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact.qc_stack_hom_intrinsic
import HodgeAtoms.Nodes.def.chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_lft
import HodgeAtoms.Nodes.def.chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_relative_diagonal
import HodgeAtoms.Nodes.def.chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed

@[expose] public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u
/-- Representable proper morphisms satisfy the intrinsic properness conditions. -/
@[blueprint "representable_proper_dm_morphism"]
theorem representableProperDM_morphism {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsProperStack f.left) :
    IsProperMorphismDMStacks hX hY f := by
  have hrep : IsRepresentableWith IsProperHom f.left :=
    IsProperStack.iff_representable f.left |>.mp hf
  have hqc : dmFiniteTypeProperStacks.IsQuasiCompactStackHom f.left := by
    change IsRepresentableWith IsQuasiCompactHom f.left
    rcases hrep with ⟨hF, hG, hbase⟩
    refine ⟨hF, hG, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hbase T t
    exact ⟨R, hR.2.1.1⟩
  exact ⟨isQuasiCompactStackHom_intrinsicallyRelativelyQuasiCompact hX hY f hqc,
    representableProperDM_morphism_lft hX hY f.left hf,
    representableProperDM_morphism_relativeDiagonal hX hY f hf,
    representableProperDM_morphism_closed hX hY f hf⟩
end HodgeAtoms.Stack
