module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.projection_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.strict_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_slice_stack
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- A total stack with essentially small fibres over tests admits a small model with
strict projection to the original stack on schemes. -/
theorem normalSmallModel {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base)) :
    let Fbig := (F.comp catULift.{1}).comp catObjectULift.{2}
    ∀ (P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}),
    let Y := totalStack (X := Fbig) P
    (∀ U : (Over Base)ᵒᵖ, IsGroupoid (Y.obj ⟨U⟩)) →
    Y.IsStack (Scheme.fppfTopology.over Base) →
    (∀ U : Over Base, EssentiallySmall.{0} (Y.obj ⟨op U⟩)) →
    let X := (StackOver.ofSlice F hF hStk).X
    let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ (cotangentBigFlatSiteEquivalence F).inverse
    ∃ (N : StackInGroupoids.{0}) (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (m : N.toSchPseudofunctor.CoGrothendieck ≌ Y.CoGrothendieck),
      m.functor ⋙ map (totalStackProj P) = map π ⋙ E := by
  intro Fbig P Y hY hYS hsmall X E
  obtain ⟨G, i, hi⟩ := normalSmallSliceModel Y hsmall
  obtain ⟨hG, hGS⟩ := normalSmallSliceStack G Y i hi hY hYS
  let N := (StackOver.ofSlice G hG hGS).X
  let q := Pseudofunctor.CoGrothendieck.forget Fbig ⋙ Over.forget Base
  let M := sliceExtensionTotalComparison G ⋙ i.functor
  have := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have : E.IsEquivalence := Functor.isEquivalence_trans
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}) (cotangentBigFlatSiteEquivalence F).inverse
  have := sliceExtensionTotalComparison_isEquivalence G
  have hM : (M ⋙ map (totalStackProj P)) ⋙ q =
      Pseudofunctor.CoGrothendieck.forget (sliceExtension G) := by
    change sliceExtensionTotalComparison G ⋙
      ((i.functor ⋙ Pseudofunctor.CoGrothendieck.forget Y) ⋙ Over.forget Base) = _
    rw [hi]
    symm
    refine CategoryTheory.Functor.ext (fun x : (sliceExtension G).CoGrothendieck => x.fiber.2.symm) ?_
    intro x y f
    exact (HodgeAtoms.sliceExtensionTotalComparison_map_base_left G f).symm
  refine ⟨N, ?_⟩
  exact normalStrictSmallProjection (G := sliceExtension G) (X := sliceExtension F)
    (fun U => X.isGroupoid U.unop) q E (sliceExtensionTotalComparison_overTests F) M (map (totalStackProj P))
    hM (totalStackProjectionLift P)

end HodgeAtoms.Stack
