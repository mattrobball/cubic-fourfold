module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import HodgeAtoms.Nodes.def.stack_layer.points.basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The point of `|h_U|` given by a point `u` of a scheme `U`: the class of the field-valued point
`(Spec κ(u), Spec κ(u) ⟶ U)` of the functor of points `h_U`. -/
@[blueprint "def.stack_layer.scheme_point"]
noncomputable def schemePoint (U : Scheme.{u}) (u : U) : Points (yoneda.obj U) :=
  Points.mk ⟨Spec (U.residueField u), ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    U.fromSpecResidueField u⟩

end HodgeAtoms.Stack
