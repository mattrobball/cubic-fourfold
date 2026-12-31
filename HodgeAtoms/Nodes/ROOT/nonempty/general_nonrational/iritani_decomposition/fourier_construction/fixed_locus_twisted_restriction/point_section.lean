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

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A point of the acting group induces a section of the action product
whose two projections are the point and the identity. -/
theorem bigJFixed_point_section {S : Scheme.{0}} (M : StackOver S) (G : Over S)
    (t : Over.mk (𝟙 S) ⟶ G) :
    ∃ σ : StackInGroupoids.Hom M.X (groupSchemeActionProduct G M).X,
      σ.vcomp (groupSchemeActionProjectionPseudofunctor G M) =
        Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ∧
      σ.vcomp (TauCeti.Stack.twoFiberProduct.fst (schemeOverStack G).toBase M.toBase) =
        M.toBase.vcomp (schemeStackMap t.left) := by
  have hb : (schemeOverStack G).toBase = schemeStackMap G.hom := by
    change HodgeAtoms.Stack.ofPresheafHom (Spaces.AlgSpace.ofScheme.map G.hom).hom = _
    rw [schemeStackMap_def, TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
  have ht : (schemeStackMap t.left).vcomp (schemeOverStack G).toBase =
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor := by
    rw [hb, ← schemeStackMap_comp_eq, show t.left ≫ G.hom = 𝟙 S from t.w]
    exact HodgeAtoms.schemeStackMap_id_eq S
  let a := M.toBase.vcomp (schemeStackMap t.left)
  let b := Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor
  let e : (a ≫ (schemeOverStack G).toBase : M.X.toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) ≅ b ≫ M.toBase :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) M.toBase (schemeStackMap t.left)
      (schemeOverStack G).toBase) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) M.toBase (eqToIso ht) ≪≫
    Bicategory.rightUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) M.toBase).symm
  exact ⟨TauCeti.Stack.twoFiberProduct.lift _ _ a b e, twoFiberProduct_lift_comp_snd_eq a b e,
    twoFiberProduct_lift_comp_fst_eq a b e⟩

end HodgeAtoms.Stack
