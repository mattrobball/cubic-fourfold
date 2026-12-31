module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_decent_dense_open_scheme

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If a decent algebraic space has a nonempty point space, then it has a nonempty open subspace
that is a scheme (Stacks Project, Decent Spaces, Theorem 68.10.2). -/
@[blueprint "decent_algspace_nonempty_open_scheme"]
theorem decentAlgSpace_exists_nonempty_openScheme {M : AlgSpace.{u}}
    (hDecent : decentAlgebraicSpace M) (hPoints : Nonempty (Points M.obj)) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ M.obj),
      Nonempty U ∧
      MorphismProperty.presheaf @AlgebraicGeometry.IsOpenImmersion a ∧
      Topology.IsOpenEmbedding (fun x : U => Points.map a (schemePoint U x)) := by
  obtain ⟨U, a, ha, hEmb, hDense⟩ := stacks086U_decent_dense_open_scheme (M := M) hDecent
  rcases hPoints with ⟨p⟩
  have hU : Nonempty U := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hRange : Set.range (fun x : U => Points.map a (schemePoint U x)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨u, _hu⟩ := hy
      exact IsEmpty.false u
    have hp : p ∈ closure (Set.range (fun x : U => Points.map a (schemePoint U x))) := hDense p
    rw [hRange, closure_empty] at hp
    exact Set.notMem_empty p hp
  exact ⟨U, a, hU, ha, hEmb⟩

end HodgeAtoms.Stack
