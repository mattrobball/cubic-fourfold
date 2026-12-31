module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.decent_algebraic_space
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.dense_open_dimension_eq_aux


@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A dense open chart of a decent algebraic space locally of finite type over a field has the
same topological Krull dimension as the space. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.dense_open_dimension_eq"]
theorem denseOpen_dimension_eq {k : Type u} [Field k] {M : AlgSpace.{u}} {V : Scheme.{u}}
    (q : M.obj ⟶ yoneda.obj (Spec (CommRingCat.of k)))
    (hFT : HoldsViaSome @LocallyOfFiniteType q) (hDecent : decentAlgebraicSpace M)
    (j : yoneda.obj V ⟶ M.obj) (hOpen : (@IsOpenImmersion).presheaf j)
    (hDense : DenseRange (Points.map j)) :
    topologicalKrullDim V = topologicalKrullDim (Points M.obj) := by
  obtain ⟨π, hVU⟩ :=
    denseOpenScheme_dimension_eq_etalePresentation q hFT hDecent j hOpen hDense
  exact hVU.trans (etalePresentation_dimension_eq_points_of_decentAlgebraicSpace hDecent π)

end HodgeAtoms.Stack
