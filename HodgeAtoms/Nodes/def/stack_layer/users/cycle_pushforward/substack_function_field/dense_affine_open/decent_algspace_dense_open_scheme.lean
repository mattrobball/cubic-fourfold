module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.Irreducible
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algspace_nonempty_open_scheme
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.points_open_embedding_dense_irreducible

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every irreducible decent algebraic space contains a dense open subspace that is an irreducible
scheme (Stacks Project, Decent Spaces, Theorem 68.10.2). -/
@[blueprint "decent_algspace_dense_open_scheme"]
theorem decentAlgSpace_exists_denseOpenScheme {M : AlgSpace.{u}}
    (hDecent : decentAlgebraicSpace M)
    (hM : IsIrreducible (Set.univ : Set (Points M.obj))) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ M.obj),
      MorphismProperty.presheaf @AlgebraicGeometry.IsOpenImmersion a ∧
      Topology.IsOpenEmbedding (fun x : U => Points.map a (schemePoint U x)) ∧
      Dense (Set.range (fun x : U => Points.map a (schemePoint U x))) ∧
      IsIrreducible (Set.univ : Set U) := by
  have hPoints : Nonempty (Points M.obj) := by
    rcases hM.nonempty with ⟨x, _⟩
    exact ⟨x⟩
  obtain ⟨U, a, hU, ha, hEmb⟩ :=
    decentAlgSpace_exists_nonempty_openScheme (M := M) hDecent hPoints
  obtain ⟨hDense, hIrreducible⟩ :=
    pointsOpenEmbedding_dense_irreducible
      (f := fun x : U => Points.map a (schemePoint U x)) hEmb hM hU
  exact ⟨U, a, ha, hEmb, hDense, hIrreducible⟩

end HodgeAtoms.Stack
