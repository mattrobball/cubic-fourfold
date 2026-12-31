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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_replace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_equal
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- Through each object of the action product there is a family with
universal first coordinate. Its restriction along the original group
point is isomorphic to the original object. -/
theorem bigJFixed_torus_family {S V : Scheme.{0}} (M : StackOver S) (G : Over S)
    (y : (groupSchemeActionProduct G M).X.toSchPseudofunctor.obj ⟨op V⟩) :
    let U : Over S := Over.mk (y.fst.down.as ≫ G.hom)
    let W := pullback G.hom U.hom
    ∃ (z : (groupSchemeActionProduct G M).X.toSchPseudofunctor.obj ⟨op W⟩)
      (t : V ⟶ W), z.fst.down.as = pullback.fst G.hom U.hom ∧
      Nonempty (((groupSchemeActionProduct G M).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj z ≅ y) := by
  intro U W
  let a : V ⟶ G.left := y.fst.down.as
  let p : W ⟶ V := pullback.snd G.hom U.hom
  let b : W ⟶ G.left := pullback.fst G.hom U.hom
  let t : V ⟶ W := pullback.lift a (𝟙 V) (by change a ≫ G.hom = 𝟙 V ≫ (a ≫ G.hom); simp)
  have tp : t ≫ p = 𝟙 V := pullback.lift_snd _ _ _
  have tb : t ≫ b = a := pullback.lift_fst _ _ _
  let F := (groupSchemeActionProduct G M).X.toSchPseudofunctor
  let x := (F.map p.op.toLoc).toFunctor.obj y
  have he : b ≫ G.hom = x.fst.down.as ≫ G.hom := by
    rw [show x.fst.down.as = p ≫ a from groupSchemeActionProduct_map_fst p.op y]
    rw [Category.assoc]
    exact pullback.condition
  obtain ⟨z,hz,hs⟩ := bigJFixed_torus_replace M G x b he
  refine ⟨z,t,hz,⟨?_⟩⟩
  have sec (P : SchPseudofunctor.{0}) (w : P.obj ⟨op V⟩) :
      (P.map t.op.toLoc).toFunctor.obj ((P.map p.op.toLoc).toFunctor.obj w) ≅ w :=
    ((Cat.Hom.toNatIso (P.mapComp' p.op.toLoc t.op.toLoc (𝟙 (⟨op V⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ))
      (by change (t ≫ p).op.toLoc = _; rw [tp]; rfl))).app w).symm ≪≫
      (Cat.Hom.toNatIso (P.mapId ⟨op V⟩)).app w
  have ht : t ≫ z.fst.down.as = t ≫ x.fst.down.as := by
    rw [show x.fst.down.as = p ≫ a from groupSchemeActionProduct_map_fst p.op y]
    rw [hz,tb,← Category.assoc,tp,Category.id_comp]
  exact eqToIso (bigJFixed_torus_equal M G x z t ht hs) ≪≫ sec F y

end HodgeAtoms.Stack
