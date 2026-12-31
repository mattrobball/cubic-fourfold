module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_specialization_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_fibre_specialization_eq
import TauCeti.Topology.Sober

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Points of a decent algebraic space are determined by the closures of their singletons. -/
@[blueprint "decent_algebraic_space_points_closure_eq"]
theorem decent_algebraic_space_points_closure_eq (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M) {x y : Points M.obj}
    (h : closure ({x} : Set (Points M.obj)) = closure {y}) : x = y := by
  obtain ⟨U, a, ha⟩ := M.property.exists_etaleAtlas
  -- Pick a point of the étale atlas over `x`.
  obtain ⟨u, hu⟩ := etale_atlas_points_surjective M a ha x
  dsimp only at hu
  -- From the closure equality both points specialize to each other.
  have hx : Specializes x y := specializes_iff_mem_closure.mpr (by
    rw [h]
    exact subset_closure (show y ∈ ({y} : Set (Points M.obj)) from rfl))
  have hy : Specializes y x := specializes_iff_mem_closure.mpr (by
    rw [← h]
    exact subset_closure (show x ∈ ({x} : Set (Points M.obj)) from rfl))
  -- Lift the generalization `y` of `x` at `u` to a generalization above `y`.
  obtain ⟨u₁, hu₁s, hu₁⟩ :=
    decent_etale_specialization_lift M hDecent a ha.etale hy (u := u) hu
  -- Lift the generalization `x` of `y` at `u₁` to a generalization above `x`.
  obtain ⟨v₁, hv₁s, hv₁⟩ :=
    decent_etale_specialization_lift M hDecent a ha.etale hx (u := u₁) hu₁
  -- The composite specialization `v₁ ⤳ u` stays in the fibre over `x`.
  have hsv : Specializes v₁ u := hv₁s.trans hu₁s
  have huv : Points.map a (schemePoint U v₁) = Points.map a (schemePoint U u) := by
    rw [hv₁, hu]
  have hvu : v₁ = u :=
    decent_etale_fibre_specialization_eq M hDecent a ha.etale huv.symm hsv
  -- Hence `u` and `u₁` specialize to each other in the T0 space `U`, so they are equal.
  have huu₁ : Specializes u u₁ := hvu ▸ hv₁s
  have hI : Inseparable u u₁ := huu₁.antisymm hu₁s
  have hu_eq : u = u₁ := T0Space.t0 hI
  rw [← hu, ← hu₁, hu_eq]

end HodgeAtoms.Stack
