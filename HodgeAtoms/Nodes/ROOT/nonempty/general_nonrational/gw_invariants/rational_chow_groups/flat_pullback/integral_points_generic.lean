module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dense_field_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.field_stack_generic_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The points space of an integral closed substack has a generic point: some point
whose closure is all of the points space. -/
@[blueprint "dm_stack_integral_points_generic"]
theorem integral_points_generic {B : Scheme.{u}} {X : StackOver B}
    (Z : IntegralClosedSubstack X) :
    ∃ η : dmFiniteTypeProperStacks.points Z.W.toStack,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) η Set.univ := by
  classical
  obtain ⟨K, hK, hrest⟩ := exists_dense_field_substack Z
  letI : Field K := hK
  obtain ⟨Y, hDM, hSeparated, hFiniteType, hIrreducible, φ, hφContinuous, hφDense⟩ := hrest
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  have hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y := ⟨hDM, hSeparated, hFiniteType⟩
  obtain ⟨η, hη⟩ := field_stack_generic_point Y hY hIrreducible
  have hImageClosure : closure (φ '' (Set.univ : Set (dmFiniteTypeProperStacks.points Y.X))) =
      Set.univ := by
    rw [Set.image_univ]
    exact hφDense.closure_range
  have hηImage : IsGenericPoint (φ η) (Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) := by
    rw [← hImageClosure]
    exact hη.image hφContinuous
  exact ⟨φ η, hηImage⟩

end HodgeAtoms.Stack
