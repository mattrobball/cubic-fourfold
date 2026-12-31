module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.Topology.KrullDimension.Local
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The presheaf `X` on all schemes (in practice an algebraic space) has dimension `b` at the
point `x ∈ |X|`, measured on an étale neighbourhood: for some étale presentation `a : h_U ⟶ X` and
some point `v` of `U` whose image under `|a|` is `x`, the local Krull dimension of `U` at `v` is
`b`. (This is not the dimension of the space `|X|`, which differs for algebraic spaces that are
not decent.) -/
@[blueprint "def.stack_layer.space_dimension_at_point"]
def HasSpaceDimensionAt (X : SchemePresheaf.{u}) (x : Points X) (b : ℕ) : Prop :=
  ∃ (π : EtalePresentation X) (v : π.U), Points.map π.a (schemePoint π.U v) = x ∧
    TauCeti.topologicalKrullDimAt π.U v = ((b : ℕ∞) : WithBot ℕ∞)

end HodgeAtoms.Stack
