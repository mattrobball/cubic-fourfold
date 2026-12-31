module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A morphism `q : F ⟶ h_T` from a presheaf of sets on all schemes to the representable presheaf
of a scheme `T` is quasi-compact when, for every affine scheme `V` and every morphism of schemes
`s : V ⟶ T`, the space of points `|F ×_{h_T} h_V|` of the fibre product of presheaves is compact. -/
@[blueprint "def.stack_layer.quasi_compact_space_hom"]
def IsQuasiCompactHom : BaseHomProperty.{u} := fun _ _ q =>
  ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ _),
    CompactSpace (Points (pullback q (yoneda.map s)))

end HodgeAtoms.Stack
