module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The selected dense affine open of the coarse space of an integral closed substack over a
field is finite type over the field, hence admits a structure morphism to `Spec k` that is
locally of finite type. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.selected_affine_open_finite_type"]
theorem selectedAffineOpenFiniteType {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k))) (W : IntegralClosedSubstack X) :
    ∃ s : (selectedCoarseDenseAffineOpen X W).2.2.1 ⟶ Spec (CommRingCat.of k),
      LocallyOfFiniteType s := by
  exact ⟨yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
      (selectedCoarseDenseAffineOpen X W).1.hom.hom),
    coarseDenseAffine_locallyOfFiniteType X W⟩

end HodgeAtoms.Stack
