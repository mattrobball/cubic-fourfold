module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algspace_closed_subspace_closed_part
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algspace_closed_subspace_inherits_decent

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A closed subset of the point space of a decent algebraic space is the point space of a
decent closed subspace (Stacks Project, Properties of Spaces, Lemma 66.12.3, and Decent Spaces,
Lemma 68.5.3). -/
@[blueprint "decent_algspace_closed_subspace"]
theorem decentAlgSpace_closedSubspace_exists {M : AlgSpace.{u}}
    (hDecent : decentAlgebraicSpace M) (T : Set (Points M.obj)) (hT : IsClosed T) :
    ∃ (Z : AlgSpace.{u}) (i : Z.obj ⟶ M.obj),
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion i ∧
      decentAlgebraicSpace Z ∧
      ∃ e : Points Z.obj ≃ₜ T,
        ∀ z, ((e z : T) : Points M.obj) = Points.map i z := by
  obtain ⟨Z, i, hi, ⟨e, he⟩⟩ :=
    decentAlgSpace_closedSubspace_closedPart T hT
  exact ⟨Z, i, hi,
    decentAlgSpace_closedSubspace_inheritsDecent hDecent i hi, e, he⟩

end HodgeAtoms.Stack
