module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# Morphisms with dense image on points compose
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `W`, `V`, `U` be integral closed substacks of stacks `X`, `Y`, `Z` over `B`, and `r : W ⟶ V`,
`s : V ⟶ U` morphisms over `B`, each with dense image on point spaces. Then the composite has dense
image on point spaces. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.dense_image_comp"]
theorem denseImage_comp {B : Scheme.{u}} {X Y Z : StackOver B}
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y) (U : IntegralClosedSubstack Z)
    (r : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (s : StackOver.Hom (V.W.toStackOver Y) (U.W.toStackOver Z))
    (hr : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hs : @Dense (dmFiniteTypeProperStacks.points U.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology U.W.toStack)
      {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points U.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (s.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    @Dense (dmFiniteTypeProperStacks.points U.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology U.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points U.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (s.left.app ⟨op a.S⟩).toFunctor.obj
            ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩)} := by
  obtain ⟨f, hf, hv⟩ := stackPoints_map_continuous
    (X := V.W.toStack) (Y := U.W.toStack) s.left
  let tV := dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let tU := dmFiniteTypeProperStacks.pointsTopology U.W.toStack
  have hfr : DenseRange f := hs.mono (by
    rintro y ⟨a, rfl⟩
    exact ⟨_, hv a⟩)
  refine (hfr.dense_image hf hr).mono ?_
  rintro y ⟨x, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, hv ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩⟩

end HodgeAtoms.Stack
