module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {B : Scheme.{u}} {X : StackOver B}

/-- A closed subset of a separated finite type DM stack is the range of a closed inclusion. -/
theorem exists_closedSubstack_with_point_range (hX : IsSeparatedDMFiniteType X)
    (C : Set (StackPoints X.X)) (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology X.X) C) :
    ∃ Z : ClosedSubstack X.X, Set.range (stackPointsMap (Z.inclusionOver X).left) = C := by
  obtain ⟨Z, hz⟩ := exists_closedSubstack_of_isClosed X hX C hC
  refine ⟨Z, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨⟨S, hs, y⟩⟩, rfl⟩
    erw [stackPointsMap_mk]
    exact (hz ⟨S, hs, y.obj⟩).mp y.property
  · obtain ⟨⟨S, hs, y⟩⟩ := x
    intro h
    exact ⟨Quot.mk _ ⟨S, hs, ⟨y, (hz ⟨S, hs, y⟩).mpr h⟩⟩, by erw [stackPointsMap_mk]; rfl⟩

/-- On points the complementary open has precisely the complementary image. -/
theorem range_openComplement_eq (X : StackOver B) (Z : ClosedSubstack X.X) :
    Set.range (stackPointsMap (Z.openComplement X).2.left) =
      (Set.range (stackPointsMap (Z.inclusionOver X).left))ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨⟨S, hs, y⟩⟩, rfl⟩ ⟨⟨⟨T, ht, z⟩⟩, he⟩
    erw [stackPointsMap_mk, stackPointsMap_mk] at he
    have hz := Z.mem_of_points_eq ⟨S, hs, y.obj⟩ ⟨T, ht, z.obj⟩ he.symm z.property
    obtain ⟨R, hR, ⟨e⟩⟩ := hs
    let : Field R := hR.toField
    let := Z.isClosedUnderMapObj
    exact y.property R e.inv (Z.objects.map_obj hz e.inv.op.toLoc)
  · obtain ⟨⟨S, hs, y⟩⟩ := x
    intro hx
    have h : ¬ Z.objects.prop ⟨op S⟩ y := fun h =>
      hx ⟨Quot.mk _ ⟨S, hs, ⟨y, h⟩⟩, by erw [stackPointsMap_mk]; rfl⟩
    obtain ⟨w, hw⟩ := Z.openComplement_fieldPoint X ⟨S, hs, y⟩ h
    refine ⟨Quot.mk _ ⟨S, hs, w⟩, ?_⟩
    erw [stackPointsMap_mk]
    exact congrArg (fun a => (Quot.mk _ ⟨S, hs, a⟩ : StackPoints X.X)) hw

end HodgeAtoms.Stack
