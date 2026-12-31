module

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triple_rigidity
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The group labels of the outer and inner action faces multiply to the group label of the multiplication face. -/
theorem mixedTripProduct
    {k : Type} [Field k] {M : StackOver (Spec (CommRingCat.of k))}
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (act : DmStackGroupAction (G := G) M.X M.toBase)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (tripDom (G := G) M.toBase).toSchPseudofunctor.obj V)
    {a : V.as.unop ⟶ Spec (CommRingCat.of k)} (g₁ g₂ : Over.mk a ⟶ G)
    (h₁ : g₁.left = (((act.assoc.vcomp act.actWhisker).app V).toFunctor.obj y).fst.down.as)
    (h₂ : g₂.left = ((act.faceDrop.app V).toFunctor.obj y).fst.down.as) :
    (g₁ * g₂).left = ((act.mulWhisker.app V).toFunctor.obj y).fst.down.as := by
  have f := congrArg (fun x => ((x.app V).toFunctor.obj y).down.as) act.mulWhisker_fst
  have r := congrArg (fun x => ((x.app V).toFunctor.obj y).down.as) act.faceDrop_fst
  have t := congrArg (fun x => ((x.app V).toFunctor.obj
    ((act.assoc.app V).toFunctor.obj y)).down.as) act.actWhisker_fst
  have t' := congrArg (fun x => ((x.app V).toFunctor.obj y).down.as) act.assoc_fst
  exact (groupSquareMultiplication_point G V y.fst g₁ g₂
    (h₁.trans (t.trans t')) (h₂.trans r)).symm.trans
      ((dmStackGroupAction_mulStack_point act V y.fst).symm.trans f.symm)

end HodgeAtoms
