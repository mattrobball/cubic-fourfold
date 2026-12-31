module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map from a smooth atlas scheme to the base of the stack. This abbreviation lets
instance search match the map when a proof writes out the evaluation at the identity. -/
@[blueprint "def.stack_layer.stack_over.atlas_str"]
abbrev StackOver.atlasStr {B : Scheme.{u}} (X : StackOver B)
    (A : SmoothAtlas X.X.toSchPseudofunctor) : A.U ⟶ B :=
  X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))

end HodgeAtoms.Stack
