module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_site_top_fppf_char
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_forget_pullback_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_chart_scheme_pullback_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_etale_family_fppf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_chart_compatible_preserving
import Mathlib.CategoryTheory.Sites.CoverPreserving

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-chart inclusion into the big fppf site is continuous: étale
coverings between scheme charts are fppf coverings, once the chart category
carries the étale topology pulled back from the small étale site. Step of
`big_flat_small_etale_geometric_morphism`. -/
@[blueprint "big_flat_small_chart_continuous"]
theorem bigFlatSmallChartContinuous
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) :
    (schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)).IsContinuous
    (schemeObjectSite (sliceExtension F))
    ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology) := by
  have hUp : (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _).IsContinuous
      site.siteTopology
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        site.siteTopology) := by
    exact inferInstanceAs ((AsSmall.equiv).functor.IsContinuous site.siteTopology
      ((AsSmall.equiv).inverse.inducedTopology site.siteTopology))
  have hChart : (schemeChartToBigFlat F).IsContinuous
      (schemeObjectSite (sliceExtension F)) site.siteTopology := by
    have key : ∀ {Y : InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
          (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)}
        (U : Sieve Y),
        U.functorPushforward (schemeChartToBigFlat F) ∈
            site.siteTopology ((schemeChartToBigFlat F).obj Y) ↔
          U.functorPushforward
              (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F) ∈
            (Scheme.fppfTopology.over S)
              ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y) := by
      intro Y U
      rw [Sieve.functorPushforward_comp]
      exact bigFlatSmallSiteTopFppfChar F hF site _ _
    have hCover : CoverPreserving (schemeObjectSite (sliceExtension F)) site.siteTopology
        (schemeChartToBigFlat F) := by
      constructor
      intro X T hT
      simp only [schemeObjectSite] at hT
      induction hT with
      | of X R hR =>
        rw [key]
        have hR' := (Precoverage.mem_comap_iff).mp hR
        obtain ⟨hEt', hSurj'⟩ := hR'
        refine bigFlatSmallEtaleFamilyFppf F X R (fun f hf => ?_) (fun x => ?_)
        · exact hEt' f.hom (Presieve.map.of hf)
        · obtain ⟨W, f', hf', y, hy⟩ := hSurj' x
          cases hf' with
          | of hfR =>
            exact ⟨_, _, hfR, y, hy⟩
      | top X =>
        simp
      | pullback X T _ Y f ih =>
        rw [key, bigFlatSmallChartSchemePullbackPushforward F T f]
        exact (Scheme.fppfTopology.over S).pullback_stable _ ((key _).mp ih)
      | transitive X T R _ _ ihR ihT =>
        apply site.siteTopology.transitive ihR
        rintro Y' f' ⟨U, iUX, iY'U, hiUX, rfl⟩
        rw [Sieve.pullback_comp]
        apply site.siteTopology.pullback_stable
        have hC1 := bigFlatSmallSiteTopFppfChar F hF site ((schemeChartToBigFlat F).obj U)
          ((R.functorPushforward (schemeChartToBigFlat F)).pullback
            ((schemeChartToBigFlat F).map iUX))
        rw [hC1,
          bigFlatSmallForgetPullbackPushforward F hF ((schemeChartToBigFlat F).map iUX)
            (R.functorPushforward (schemeChartToBigFlat F)),
          ← Sieve.functorPushforward_comp]
        show (R.functorPushforward
            (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F)).pullback
            ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map iUX) ∈
          (Scheme.fppfTopology.over S)
            ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj U)
        rw [← bigFlatSmallChartSchemePullbackPushforward F R iUX]
        exact (key _).mp (ihT hiUX)
    exact Functor.isContinuous_of_coverPreserving
      (bigFlatSmallChartCompatiblePreserving F hF hStk site) hCover
  haveI := hUp
  haveI := hChart
  exact Functor.isContinuous_comp (schemeChartToBigFlat F)
    (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    (schemeObjectSite (sliceExtension F)) site.siteTopology
    ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology)

end HodgeAtoms.Stack
