module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.decent_etale_points_generalizing
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_generic_point_backward.decent_etale_same_fiber_specialization_eq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An étale chart of a decent algebraic space does not raise height: the height of a chart
point is at most the height of its image point in the point space, for the specialization
orders. -/
@[blueprint "decent_etale_chart_height_le_points"]
theorem decentEtale_chart_height_le_points (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M) (π : EtalePresentation M.obj) (u : π.U) :
    @Order.height _ (specializationPreorder π.U) u ≤
      @Order.height _ (specializationPreorder (Points M.obj))
        (Points.map π.a (schemePoint π.U u)) := by
  letI : Preorder π.U := specializationPreorder _
  letI : Preorder (Points M.obj) := specializationPreorder _
  have hmono : StrictMono (fun y : π.U => Points.map π.a (schemePoint π.U y)) := by
    have hCont : Continuous (fun y : π.U => Points.map π.a (schemePoint π.U y)) :=
      continuous_iSup_rng (i := π.U) (continuous_iSup_rng (i := π.a) continuous_coinduced_rng)
    intro x y hxy
    have hyx : y ⤳ x := hxy.le
    refine lt_of_le_not_ge (hyx.map hCont) fun hge => ?_
    obtain ⟨z, hzy, hzmap⟩ :=
      decentEtale_points_generalizing M hDecent π.U π.a π.isEtaleAtlas.etale hge
    have hzEq : z = x :=
      decentEtale_sameFiber_specialization_eq M hDecent π.U π.a π.isEtaleAtlas.etale
        (hzy.trans hyx) hzmap
    exact hxy.not_ge (hzEq ▸ hzy)
  exact Order.height_le_height_apply_of_strictMono _ hmono u

end HodgeAtoms.Stack
