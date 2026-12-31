module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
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
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "RingOnSchemes(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- The canonical base comparison preserves the underlying test scheme strictly. -/
theorem sliceExtensionTotalComparison_overTests {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1}) :
    let Fbig := (F.comp catULift.{1}).comp catObjectULift.{2}
    (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ (cotangentBigFlatSiteEquivalence F).inverse) ⋙
      Pseudofunctor.CoGrothendieck.forget Fbig ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget (sliceExtension F) := by
  intro Fbig
  symm
  refine CategoryTheory.Functor.ext (fun x : (sliceExtension F).CoGrothendieck => x.fiber.2.symm) ?_
  intro x y f
  exact (HodgeAtoms.sliceExtensionTotalComparison_map_base_left F f).symm

/-- Compare the geometric affine line with the lifted scalar product on the
canonical big flat site, preserving the projection, tests and coordinate. -/
theorem scalarLine_siteComparison {Base : Scheme.{0}}
    (F₀ : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F₀.obj ⟨U⟩))
    (hStk : F₀.IsStack (Scheme.fppfTopology.over Base)) :
    let X := (StackOver.ofSlice F₀ hF hStk).X
    let p := (StackOver.ofSlice F₀ hF hStk).toBase
    let F := (F₀.comp catULift.{1}).comp catObjectULift.{2}
    let E := sliceExtensionTotalComparison F₀ ⋙ AsSmall.up ⋙ (cotangentBigFlatSiteEquivalence F₀).inverse
    let P := map (TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p)
    let Q := map (scalarProdSnd (RingOnSchemes(Base)) F)
    ∃ S : (HodgeAtoms.Cones.a1OfX X p).CoGrothendieck ≌
        (scalarProdPseudofunctor (RingOnSchemes(Base)) F).CoGrothendieck,
      S.functor ⋙ Q = P ⋙ E ∧
      ∃ h : S.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (scalarProdPseudofunctor (RingOnSchemes(Base)) F) ⋙ Over.forget Base =
          Pseudofunctor.CoGrothendieck.forget (HodgeAtoms.Cones.a1OfX X p),
        ∀ a, let he : (S.functor.obj a).base.left = a.base := congrArg (fun G => G.obj a) h
             he ▸ (S.functor.obj a).fiber.1.as.down =
          a.fiber.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) := by
  intro X p F E
  have := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F₀
  have h : E.IsEquivalence := by
    exact Functor.isEquivalence_trans (sliceExtensionTotalComparison F₀ ⋙ AsSmall.up.{0, 1, 1})
      (cotangentBigFlatSiteEquivalence F₀).inverse
  exact scalarLine_equivalence_over p F E (sliceExtensionTotalComparison_overTests F₀)

end HodgeAtoms.Stack
