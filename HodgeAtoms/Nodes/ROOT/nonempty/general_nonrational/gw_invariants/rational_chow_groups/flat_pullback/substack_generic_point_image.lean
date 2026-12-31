module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A point `y` of `|X|` is a scheme-witnessed image of a generic point of a closed substack
`W` of `X` if there exist a scheme `T`, a morphism `t : T → W`, and a point `x : T` whose
image in `|W|` is a generic point of `|W|` and whose image in `|X|` under `T → W → X`
equals `y`. -/
@[blueprint "dm_stack_substack_generic_point_image"]
def IsSubstackGenericPointImage (X : StackInGroupoids.{u})
    (W : ClosedSubstack X) (y : dmFiniteTypeProperStacks.points X) : Prop :=
  let P : X.toSchPseudofunctor.ObjectProperty := W.objects
  letI : P.IsClosedUnderMapObj := W.isClosedUnderMapObj
  ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.toStack) (x : T),
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme W.toStack T t x) Set.univ ∧
    dmFiniteTypeProperStacks.pointOfScheme X T (t.vcomp P.ι) x = y

end HodgeAtoms.Stack
