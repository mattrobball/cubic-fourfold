module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# The full iso-comma product over an algebraic stack is represented

For an algebraic stack `X` and two maps `a`, `b : h_T → X`, the full 2-fibre product
`h_T ×_{a, X, b} h_T` is represented by an algebraic space. Its two projections to `h_T` vary
independently; this is the full product, rather than the relative isomorphism presheaf.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic stack `X` and two maps `a`, `b` from the stack of a scheme `T` to `X`, the
full 2-fibre product of these maps is represented by an algebraic space. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.iso_comma_representation"]
theorem quotientStackByGroupScheme_isoCommaRep (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X) (T : Scheme.{u})
    (a b : StackInGroupoids.Hom (schemeStack T) X) : Nonempty (SpaceRep a b) := by
  rcases (hX.diagonal T a).2.2 T b with ⟨R, _⟩
  exact ⟨R⟩

end HodgeAtoms.Stack
