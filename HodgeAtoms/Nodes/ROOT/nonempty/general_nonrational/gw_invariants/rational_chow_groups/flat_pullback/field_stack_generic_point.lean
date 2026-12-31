module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An irreducible separated finite-type Deligne–Mumford stack over a field has a generic point. -/
@[blueprint "dm_stack_integral_points_generic.field_stack_generic_point"]
theorem field_stack_generic_point {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology Y.X
    IrreducibleSpace (dmFiniteTypeProperStacks.points Y.X) →
      ∃ η : dmFiniteTypeProperStacks.points Y.X,
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Y.X) η Set.univ := by
  intro hIrr
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : IrreducibleSpace (dmFiniteTypeProperStacks.points Y.X) := hIrr
  have hQS : QuasiSober (dmFiniteTypeProperStacks.points Y.X) :=
    stackPoints_quasiSober Y hY
  have hUniv : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points Y.X)) :=
    IrreducibleSpace.isIrreducible_univ (dmFiniteTypeProperStacks.points Y.X)
  obtain ⟨η, hη⟩ := hQS.sober hUniv isClosed_univ
  exact ⟨η, hη⟩

end HodgeAtoms.Stack
