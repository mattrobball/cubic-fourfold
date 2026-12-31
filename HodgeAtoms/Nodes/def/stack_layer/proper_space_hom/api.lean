module

public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
import all HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Properness is separatedness, finite type, and universal closedness. -/
theorem isProperHom_iff {F : SchemePresheaf.{u}} {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) :
    IsProperHom q ↔ IsSeparatedHom q ∧
      (IsQuasiCompactHom q ∧ HoldsViaSome @LocallyOfFiniteType q) ∧ IsUniversallyClosedHom q :=
  Iff.rfl

end HodgeAtoms.Stack
