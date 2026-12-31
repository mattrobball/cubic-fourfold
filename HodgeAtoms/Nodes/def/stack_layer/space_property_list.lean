module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The nine properties of morphisms `F ⟶ h_T` from presheaves on all schemes to representable
presheaves: `HoldsViaSome` of smooth, surjective, flat, locally of finite presentation and locally
of finite type; separated; quasi-compact; universally closed; proper. -/
@[blueprint "def.stack_layer.space_property_list"]
def IsSpaceProperty (P : BaseHomProperty.{u}) : Prop :=
  P = HoldsViaSome @Smooth ∨ P = HoldsViaSome @Surjective ∨ P = HoldsViaSome @Flat ∨
  P = HoldsViaSome @LocallyOfFinitePresentation ∨ P = HoldsViaSome @LocallyOfFiniteType ∨
  P = IsSeparatedHom ∨ P = IsQuasiCompactHom ∨ P = IsUniversallyClosedHom ∨ P = IsProperHom

end HodgeAtoms.Stack
