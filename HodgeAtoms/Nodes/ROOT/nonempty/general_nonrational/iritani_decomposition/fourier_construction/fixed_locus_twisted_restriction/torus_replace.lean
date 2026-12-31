module
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Change the first coordinate of a product object to a new group
element over the same base, keeping the second coordinate. -/
theorem bigJFixed_torus_replace {S W : Scheme.{0}} (M : StackOver S) (G : Over S)
    (x : (groupSchemeActionProduct G M).X.toSchPseudofunctor.obj ⟨op W⟩)
    (b : W ⟶ G.left) (e : b ≫ G.hom = x.fst.down.as ≫ G.hom) :
    ∃ z : (groupSchemeActionProduct G M).X.toSchPseudofunctor.obj ⟨op W⟩,
      z.fst.down.as = b ∧ z.snd = x.snd := by
  let B := (schemeOverStack G).toBase
  let u := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj G.left) (op W)).symm b
  have hb : B = schemeStackMap G.hom := by
    change HodgeAtoms.Stack.ofPresheafHom (Spaces.AlgSpace.ofScheme.map G.hom).hom = _
    rw [schemeStackMap_def, TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
  have he : (B.app ⟨op W⟩).toFunctor.obj u = (B.app ⟨op W⟩).toFunctor.obj x.fst := by
    change _ = (B.app ⟨op W⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj G.left) (op W)).symm x.fst.down.as)
    unfold u
    rw [hb,schemeStackMap_app_obj_point,schemeStackMap_app_obj_point,e]
  exact ⟨⟨u,x.snd,eqToIso he ≪≫ x.iso⟩, rfl, rfl⟩

end HodgeAtoms.Stack
