module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A reduced inverse-image component admits a generic length, measured on an étale atlas
of the inverse image. -/
@[blueprint "dm_stack_inverse_image_length_exists"]
theorem inverse_image_length_exists
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z) :
    ∃ m : ℚ, HasFlatPullbackLength f V Z m := by
  obtain ⟨A, hA, p, hpE, hpS⟩ := inverse_image_atlas_exists hX hY f V Z hZ
  obtain ⟨a, ha, hgen⟩ := atlas_generic_point hX hY f V Z hZ A p hpE hpS
  refine ⟨((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ),
    (HasFlatPullbackLength_iff f V Z _).mpr ⟨hZ, A, hA, p, hpE, hpS, a, ha, hgen, rfl⟩⟩

end HodgeAtoms.Stack
