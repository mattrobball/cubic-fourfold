module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lift.api
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- The pulled section is Cartesian over the original section. -/
theorem nodePulledSection {D L Q : StackInGroupoids.{0}}
    (q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    {p : L.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (s : D.toSchPseudofunctor ⟶ L.toSchPseudofunctor)
    (c : 𝟙 D.toSchPseudofunctor ≅ s ≫ p) :
    IsTwoCartesian (A := Q) (B := twoFibreProductStack q p) (C := D) (D := L)
      (pulledCurveSection q s c) q (TauCeti.Stack.twoFiberProduct.snd.{1,0} q p) s := by
  have hi := withCell_symm (HodgeAtoms.isTwoCartesianWithCell_identity (X := Q) (S := D) q)
  let θ := λ_ q ≪≫ (ρ_ q).symm ≪≫ Bicategory.whiskerLeftIso q c ≪≫ (α_ q s p).symm
  let i := twoFibreProductLift_fstIso.{0,1} q p (𝟙 _) (q ≫ s) θ
  let j := twoFibreProductLift_sndIso.{0,1} q p (𝟙 _) (q ≫ s) θ
  refine isTwoCartesian_of_withCell (withCell_symm (withCell_cancel
    (withCell_symm (nodeProductCell q p)) hi (e := s) (e₁ := pulledCurveSection q s c)
    c.inv i.hom j.symm ?_))
  intro V x
  change (p.app V).toFunctor.map (𝟙 _) ≫
    (((𝟙 _ ≫ cellAt c.inv V ((q.app V).toFunctor.obj x)) ≫ 𝟙 _) ≫ 𝟙 _) ≫
    (q.app V).toFunctor.map (𝟙 _) = cellAt c.inv V ((q.app V).toFunctor.obj x) ≫ 𝟙 _ ≫ 𝟙 _
  rw [(p.app V).toFunctor.map_id, (q.app V).toFunctor.map_id]
  simp only [Category.id_comp, Category.comp_id]
  exact Category.comp_id _

end HodgeAtoms.Stack
