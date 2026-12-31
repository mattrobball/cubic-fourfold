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
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatTwoFibreProduct
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


/-- Two lifts with the same stack coordinate and agreeing torus
coordinate after restriction have equal restrictions. -/
theorem bigJFixed_torus_equal {S V W : Scheme.{0}} (M : StackOver S) (G : Over S)
    (x z : (groupSchemeActionProduct G M).X.toSchPseudofunctor.obj ⟨op W⟩)
    (t : V ⟶ W) (he : t ≫ z.fst.down.as = t ≫ x.fst.down.as) (hs : z.snd = x.snd) :
    ((groupSchemeActionProduct G M).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj z =
      ((groupSchemeActionProduct G M).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj x := by
  refine Stacks.CategoryTheory.Cat.categoricalPullback_obj_ext ?_ ?_ ?_
  · exact congrArg (fun f : V ⟶ G.left => (⟨⟨f⟩⟩ : ULift.{1} (Discrete (V ⟶ G.left)))) he
  · exact congrArg (M.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj hs
  · have hh : ∀ a b : (schemeStack S).toSchPseudofunctor.obj ⟨op V⟩, Subsingleton (a ⟶ b) := by
      rw [schemeStack_toSchPseudofunctor]
      intro a b
      infer_instance
    exact (hh _ _).elim _ _

end HodgeAtoms.Stack
