module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialGroupPresheafSliceAction

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false





/-- Given an fppf stack in groupoids `Y` on the scheme slice over `S`, extend its trivial
strict `T`-action along the scheme stack over `S` to a `DmStackGroupAction` on
`StackOver.ofSlice Y`. -/
def trivialDmStackGroupAction {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)) :
    DmStackGroupAction (S := S) (G := T.X)
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase :=
  sliceExtensionDmStackGroupAction Y.property.1 Y.property.2
    (trivialGroupPresheafSliceAction (yonedaGrp.obj T) Y.val)


end HodgeAtoms
