module

public import HodgeAtoms.Nodes.«def».stack_layer.space_property_list
import all HodgeAtoms.Nodes.«def».stack_layer.space_property_list

public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Membership in the space property list is equality to one of its nine entries. -/
theorem isSpaceProperty_iff {P : BaseHomProperty.{u}} :
    IsSpaceProperty P ↔
      P = HoldsViaSome @Smooth ∨ P = HoldsViaSome @Surjective ∨ P = HoldsViaSome @Flat ∨
      P = HoldsViaSome @LocallyOfFinitePresentation ∨ P = HoldsViaSome @LocallyOfFiniteType ∨
      P = IsSeparatedHom ∨ P = IsQuasiCompactHom ∨ P = IsUniversallyClosedHom ∨ P = IsProperHom :=
  Iff.rfl

/-- Smoothness on some étale presentation belongs to the space property list. -/
theorem IsSpaceProperty.smooth : IsSpaceProperty (HoldsViaSome.{u} @Smooth) :=
  isSpaceProperty_iff.mpr (Or.inl rfl)

end HodgeAtoms.Stack
