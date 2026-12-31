module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A finite-type algebraic stack over a Noetherian scheme has a Noetherian point space. -/
@[blueprint "dm_closed_substack_points_noetherian"]
theorem closedSubstack_points_noetherian
    {B : Scheme.{u}} [IsNoetherian B] {X : StackOver B}
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    TopologicalSpace.NoetherianSpace (dmFiniteTypeProperStacks.points X.X) := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  rcases hX with ⟨hAlg, A, hqc, hLft⟩
  let f := X.str ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
  have hfLft : LocallyOfFiniteType f := by
    change LocallyOfFiniteType
      (X.str ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
    exact hLft
  have hAcompact : CompactSpace A.U := by
    have hfcompact : IsCompact (f ⁻¹' (Set.univ : Set B)) := by
      change IsCompact
        ((X.str ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) ⁻¹'
          (Set.univ : Set B))
      exact hqc.isCompact_preimage Set.univ isOpen_univ isCompact_univ
    simpa [← isCompact_univ_iff] using hfcompact
  letI : IsLocallyNoetherian B := inferInstance
  letI : LocallyOfFiniteType f := hfLft
  have hAlocal : IsLocallyNoetherian A.U :=
    LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace A.U := hAcompact
  letI : IsLocallyNoetherian A.U := hAlocal
  letI : IsNoetherian A.U := ⟨⟩
  obtain ⟨hcont, _, hsurj⟩ := points_atlas_and_space_agreement.2 A
  exact TopologicalSpace.noetherianSpace_of_surjective
    (dmFiniteTypeProperStacks.pointOfScheme X.X A.U A.map) hcont hsurj

end HodgeAtoms.Stack
