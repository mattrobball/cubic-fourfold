module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A morphism `q : F ⟶ h_T` from a presheaf of sets on all schemes to the representable presheaf
of a scheme `T` is proper when it is separated, of finite type (quasi-compact, and locally of finite
type read on some étale presentation of `F`) and universally closed. -/
@[blueprint "def.stack_layer.proper_space_hom"]
def IsProperHom : BaseHomProperty.{u} := fun _ _ q =>
  IsSeparatedHom q ∧ (IsQuasiCompactHom q ∧ HoldsViaSome @LocallyOfFiniteType q) ∧
    IsUniversallyClosedHom q

end HodgeAtoms.Stack
