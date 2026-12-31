module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

/-- A morphism from an integral closed substack factors through a closed substack
as soon as it maps a generic point into the latter's point space. -/
theorem IntegralClosedSubstack.map_mem_of_genericPoint
    {B : Scheme.{u}} {X : StackOver B} (D : IntegralClosedSubstack X)
    {Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom D.W.toStack Y)
    (Z : ClosedSubstack Y) (η : dmFiniteTypeProperStacks.points D.W.toStack)
    (hη : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack) η Set.univ)
    (hmem : stackPointsMap f η ∈ Set.range Z.pointsMap)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : D.W.toStack.toSchPseudofunctor.obj T) :
    Z.objects.prop T ((f.app T).toFunctor.obj x) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
    dmFiniteTypeProperStacks.pointsTopology Y
  obtain ⟨g, hg, hgmk⟩ := exists_continuous_points_map_mk f
  have hg' : g = stackPointsMap f := by
    funext p
    induction p using Quot.ind with
    | _ a => exact (hgmk a).trans (stackPointsMap_mk f a.S a.isSpecOfField a.x).symm
  subst g
  refine IntegralClosedSubstack.map_mem_of_fieldPoints D f Z (fun a => ?_) T x
  let p : dmFiniteTypeProperStacks.points D.W.toStack := Quot.mk _ a
  have hm : stackPointsMap f p ∈ Set.range Z.pointsMap :=
    ((hη.specializes (Set.mem_univ p)).map hg).mem_closed Z.pointsMap_isClosed_range hmem
  obtain ⟨b, hb⟩ := hm
  induction b using Quot.ind with
  | _ b =>
    refine Z.mem_of_points_eq ⟨a.S, a.isSpecOfField, (f.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩ ?_ b.x.property
    exact (stackPointsMap_mk f a.S a.isSpecOfField a.x).symm.trans
      (hb.symm.trans (Z.pointsMap_mk b.S b.isSpecOfField b.x))

end HodgeAtoms.Stack
