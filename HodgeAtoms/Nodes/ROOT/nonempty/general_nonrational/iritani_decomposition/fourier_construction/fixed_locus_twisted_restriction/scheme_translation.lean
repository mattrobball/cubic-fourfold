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

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


open MonoidalCategory Opposite
open scoped MonObj
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A section at a group point on a scheme target realizes ordinary
translation on the scheme and lies over the identity of its base. -/
theorem bigJFixed_scheme_translation {S : Scheme.{0}} (T : Grp (Over S))
    (Y : Over S) [ModObj T.X Y] (t : 𝟙_ (Over S) ⟶ T.X) :
    let M : StackOver S := ⟨schemeStack Y.left,schemeStackMap Y.hom⟩
    let a := (schemeTargetAction T Y).choose
    let u := schemeStackMap ((SemiCartesianMonoidalCategory.toUnit Y ≫ t) • (𝟙 Y)).left
    ∃ (w : St M.X ⟶ St (groupSchemeActionProduct T.X M).X)
      (_ep : w ≫ groupSchemeActionProjectionPseudofunctor T.X M ≅ 𝟙 (St M.X)),
      w.vcomp (actFst (G := T.X) M.toBase) = M.toBase.vcomp (schemeStackMap t.left) ∧
      Nonempty ((w ≫ a.smul : St M.X ⟶ St M.X) ≅ u) ∧
      Nonempty ((u ≫ M.toBase : St M.X ⟶ St (schemeStack S)) ≅ M.toBase ≫ 𝟙 _) := by
  intro M a u
  obtain ⟨w,hp,ht⟩ := bigJFixed_point_section M T.X t
  refine ⟨w,eqToIso hp,ht,⟨eqToIso ?_⟩,⟨eqToIso ?_⟩⟩
  · let V := LocallyDiscrete.mk (op Y.left)
    let x : (St (schemeStack Y.left)).obj V := ULift.up (Discrete.mk (𝟙 Y.left))
    let z := (w.app V).toFunctor.obj x
    let g := SemiCartesianMonoidalCategory.toUnit Y ≫ t
    have hf : z.fst.down.as = g.left := by
      change (((w.vcomp (actFst (G := T.X) M.toBase)).app V).toFunctor.obj x).down.as = _
      change w.vcomp (actFst (G := T.X) M.toBase) = _ at ht
      rw [ht]
      change (((schemeStackMap t.left).app V).toFunctor.obj
        (((schemeStackMap Y.hom).app V).toFunctor.obj x)).down.as = _
      rw [schemeStackMap_point_down_as,schemeStackMap_point_down_as]
      change (𝟙 Y.left ≫ Y.hom) ≫ t.left = (SemiCartesianMonoidalCategory.toUnit Y).left ≫ t.left
      have e := Over.w (SemiCartesianMonoidalCategory.toUnit Y)
      change _ ≫ 𝟙 S = Y.hom at e
      rw [Category.comp_id] at e
      rw [Category.id_comp,e]
    have hs : z.snd.down.as = 𝟙 Y.left := by
      change (((w.vcomp (groupSchemeActionProjectionPseudofunctor T.X M)).app V).toFunctor.obj x).down.as = _
      rw [hp]
      rfl
    obtain ⟨f,hf',-⟩ := schemeStackHom_representation (w.vcomp a.smul)
    have ev := (schemeTargetAction T Y).choose_spec Y.left z g (𝟙 Y) hf hs
    change (((w.vcomp a.smul).app V).toFunctor.obj x).down.as = _ at ev
    rw [hf',schemeStackMap_point_down_as] at ev
    change 𝟙 Y.left ≫ f = _ at ev
    rw [Category.id_comp] at ev
    exact hf'.trans (congrArg schemeStackMap ev)
  · let b := (SemiCartesianMonoidalCategory.toUnit Y ≫ t) • (𝟙 Y)
    exact (schemeStackMap_comp_eq b.left Y.hom).symm.trans
      ((congrArg schemeStackMap (Over.w b)).trans
        (Category.comp_id (obj := StackInGroupoids.{0}) M.toBase).symm)

end HodgeAtoms.Stack
