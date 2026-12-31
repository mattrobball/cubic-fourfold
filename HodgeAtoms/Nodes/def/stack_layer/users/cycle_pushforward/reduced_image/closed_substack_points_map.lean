module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map on point spaces induced by the inclusion of a closed substack `V` of a stack in
groupoids `Y`: on representatives it sends a field point `(S, x)` of `V` to the field point
`(S, x.obj)` of `Y`. -/
@[blueprint "reduced_image.substack_points_map"]
def ClosedSubstack.pointsMap {Y : StackInGroupoids.{u}} (V : ClosedSubstack Y) :
    dmFiniteTypeProperStacks.points V.toStack → dmFiniteTypeProperStacks.points Y :=
  letI : (V.objects : Y.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    V.isClosedUnderMapObj
  Quot.map (fun a => ⟨a.S, a.isSpecOfField, a.x.obj⟩) (by
    rintro _ _ ⟨L, hL, i, j, ⟨e⟩⟩
    exact ⟨L, hL, i, j,
      ⟨((Pseudofunctor.ObjectProperty.ι V.objects).app ⟨op L⟩).toFunctor.mapIso e⟩⟩)

end HodgeAtoms.Stack
