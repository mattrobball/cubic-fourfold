module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A morphism `q : F ⟶ h_T` from a presheaf of sets on all schemes to the representable presheaf
of a scheme `T` is universally closed when, for every scheme `T'` and every morphism of schemes
`s : T' ⟶ T`, the map of spaces of points `|F ×_{h_T} h_{T'}| → |h_{T'}|` induced by the second
projection of the fibre product of presheaves is a closed map. -/
@[blueprint "def.stack_layer.universally_closed_space_hom"]
def IsUniversallyClosedHom : BaseHomProperty.{u} := fun _ _ q =>
  ∀ (T' : Scheme.{u}) (s : T' ⟶ _),
    IsClosedMap (Points.map (pullback.snd q (yoneda.map s)))

end HodgeAtoms.Stack
