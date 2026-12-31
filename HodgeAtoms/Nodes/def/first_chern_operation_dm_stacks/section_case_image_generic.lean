module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A closed immersion identifying two closed substacks fibrewise carries a generic point
of the first to a generic point of the image of the second. -/
theorem section_case_genericPoint_of_section_image
    {B : Scheme.{u}} {X Y : StackOver B}
    (s : StackInGroupoids.Hom Y.X X.X) (hs : IsClosedImmersion s)
    (W : ClosedSubstack Y.X) (V : ClosedSubstack X.X)
    (r : StackInGroupoids.Hom W.toStack V.toStack)
    (hr : r.IsFiberwiseEquiv)
    (e : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (r.vcomp (V.inclusionOver X).left) ((W.inclusionOver Y).left.vcomp s))
    (η : dmFiniteTypeProperStacks.points W.toStack)
    (hη : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.toStack) η Set.univ) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (stackPointsMap s (W.pointsMap η)) (Set.range V.pointsMap) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have hcomm : V.pointsMap ∘ stackPointsMap r = stackPointsMap s ∘ W.pointsMap := by
    rw [← ClosedSubstack.stackPointsMap_inclusionOver X V,
      ← ClosedSubstack.stackPointsMap_inclusionOver Y W]
    exact (stackPointsMap_comp_of_iso r (V.inclusionOver X).left _ e).trans
      (stackPointsMap_comp_of_iso (W.inclusionOver Y).left s ((W.inclusionOver Y).left.vcomp s) (Iso.refl _)).symm
  have hsurj : Function.Surjective (stackPointsMap r) := by
    intro p
    induction p using Quot.ind with
    | _ a =>
      let F := (r.app ⟨op a.S⟩).toFunctor
      have : F.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff r).mp hr a.S
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, F.objPreimage a.x⟩, ?_⟩
      refine (stackPointsMap_mk r a.S a.isSpecOfField (F.objPreimage a.x)).trans ?_
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (V.toStack.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso
        (F.objObjPreimageIso a.x)
  have hc : Continuous (stackPointsMap s ∘ W.pointsMap) :=
    (stackPointsMap_isEmbedding_of_isClosedImmersion s hs).continuous.comp
      (ClosedSubstack.pointsMap_embedding W).continuous
  have him := hη.image hc
  have hrange : (stackPointsMap s ∘ W.pointsMap) '' Set.univ = Set.range V.pointsMap := by
    rw [Set.image_univ, ← hcomm, Set.range_comp, hsurj.range_eq, Set.image_univ]
  rw [hrange, (ClosedSubstack.pointsMap_isClosed_range V).closure_eq] at him
  exact him

end HodgeAtoms.Stack
