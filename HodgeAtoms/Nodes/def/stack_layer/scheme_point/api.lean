module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import all HodgeAtoms.Nodes.«def».stack_layer.scheme_point

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The scheme point is represented by the canonical map from its residue spectrum. -/
theorem schemePoint_eq (U : Scheme.{u}) (x : U) :
    schemePoint U x = Points.mk ⟨Spec (U.residueField x),
      IsSpecOfField.ofSpec (U.residueField x) (Field.toIsField _), U.fromSpecResidueField x⟩ :=
  by rfl

end HodgeAtoms.Stack
