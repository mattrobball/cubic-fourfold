module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_irreducible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On a closed irreducible subset `T` of the point space of a Deligne–Mumford stack `Y`, separated
and of finite type over `B`, there is an integral closed substack `V` of `Y` (the reduced induced
structure) whose field points are exactly the field points of `Y` with class in `T`. -/
@[blueprint "reduced_image.exists_integral_closed_substack"]
theorem exists_integralClosedSubstack_of_isClosed_of_isIrreducible {B : Scheme.{u}} (Y : StackOver B)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (T : Set (dmFiniteTypeProperStacks.points Y.X))
    (hTclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Y.X) T)
    (hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology Y.X) T) :
    ∃ V : IntegralClosedSubstack Y, ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ T := by
  obtain ⟨W, hW, hatlas, hred, d, hdim⟩ :=
    closedSubstack_atlas_reduced_dimension Y hY T hTclosed hTirr
  have hirr := closedSubstack_points_irreducible Y hY T hTclosed hTirr W hW
  exact ⟨{ isSeparated := hY.2.1
           isFiniteType := hY.2.2
           isDeligneMumford := hY.1
           W := W
           irreducible := hirr
           etaleAtlas_exists := hatlas
           etaleAtlases_reduced := hred
           dimension := d
           dimension_eq_atlas := hdim }, hW⟩

end HodgeAtoms.Stack
