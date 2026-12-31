module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme

/-! # The topology on the points of a stack

The topology on `|X|` for a stack in groupoids `X` over all schemes: the finest topology making
`U → |X|` continuous for every scheme `U` and every morphism of stacks `h_U ⟶ X`
(Stacks Project, tag 04XL).
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The topology on the set `|X|` of points of a stack in groupoids `X`: the finest topology for
which, for every scheme `U` and every morphism of stacks `p : h_U ⟶ X`, the map
`StackPoints.ofScheme p : U → |X|` is continuous (`U` with its Zariski topology). -/
@[blueprint "def.chow.stack_points_topology"]
noncomputable instance StackPoints.instTopologicalSpace (X : StackInGroupoids.{u}) :
    TopologicalSpace (StackPoints X) :=
  ⨆ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X),
    TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance

end HodgeAtoms.Stack
