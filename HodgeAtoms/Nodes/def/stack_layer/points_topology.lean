module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The topology on the set `|F|` of points of a presheaf of sets `F` on all schemes: the finest
topology for which, for every scheme `U` and every morphism `u : h_U ⟶ F`, the map `|U| → |F|`,
`y ↦ |u| (schemePoint U y)`, is continuous (`|U|` with its Zariski topology). -/
@[blueprint "def.stack_layer.points_topology"]
noncomputable instance Points.instTopologicalSpace (F : SchemePresheaf.{u}) : TopologicalSpace (Points F) :=
  ⨆ (U : Scheme.{u}) (u : yoneda.obj U ⟶ F),
    TopologicalSpace.coinduced (fun y : U => Points.map u (schemePoint U y)) inferInstance

end HodgeAtoms.Stack
