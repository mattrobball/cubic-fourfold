module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.site_comparison
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Equivalence
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_site_top_fppf_char

/-!
# The flat site of a stack equivalent to the extension of a stack over a base

Let `F` be a stack over schemes over `S` and `X` a stack equivalent to the extension of `F` to all
schemes. The points of `X` and the points of `F` form equivalent categories, and the equivalence
identifies the flat topologies: in both, a family covers if its test schemes do.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})

/-- The functor from points of a stack to points of `F` given by an equivalence with the extension of
`F` is an equivalence. -/
theorem pointsToBigFlat_isEquivalence {X : StackInGroupoids.{0}}
    (g : X.toSchPseudofunctor ⟶ sliceExtension F)
    (hg : (Pseudofunctor.CoGrothendieck.map g).IsEquivalence) :
    (Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).IsEquivalence := by
  have := sliceExtensionTotalComparison_isEquivalence F
  have : (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck).IsEquivalence :=
    inferInstanceAs AsSmall.equiv.functor.IsEquivalence
  have := Functor.isEquivalence_trans (sliceExtensionTotalComparison F)
    (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
  exact Functor.isEquivalence_trans _ _

/-- The functor from points of a stack to points of `F` given by an equivalence with the extension of
`F` identifies the flat topologies. -/
theorem pointsToBigFlat_isDenseSubsite (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) {X : StackInGroupoids.{0}}
    (g : X.toSchPseudofunctor ⟶ sliceExtension F)
    (hg : (Pseudofunctor.CoGrothendieck.map g).IsEquivalence) :
    (Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).IsDenseSubsite
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology)
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology) := by
  have hd : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsEquivalence :=
    inferInstanceAs AsSmall.equiv.inverse.IsEquivalence
  let H := Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F ⋙
    (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
  have hH : H.IsEquivalence := pointsToBigFlat_isEquivalence F g hg
  let i : H ⋙ AsSmall.down ⋙ totalProj F ≅
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor :=
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map g)
      (sliceExtensionTotalComparisonProjection F)
  refine { functorPushforward_mem_iff := fun {x T} => ?_ }
  have e : T.functorPushforward (H ⋙ AsSmall.down ⋙ totalProj F) =
      (((T.functorPushforward H).functorPushforward AsSmall.down).functorPushforward
        (Pseudofunctor.CoGrothendieck.forget F)).functorPushforward (Over.forget S) :=
    (Sieve.functorPushforward_comp H (AsSmall.down ⋙ totalProj F) T).trans
      ((Sieve.functorPushforward_comp AsSmall.down (totalProj F) _).trans
        (Sieve.functorPushforward_comp (Pseudofunctor.CoGrothendieck.forget F) (Over.forget S) _))
  have h₁ : T.functorPushforward H ∈
      (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
        (H.obj x) ↔ T.functorPushforward (H ⋙ AsSmall.down ⋙ totalProj F) ∈
          Scheme.fppfTopology ((H ⋙ AsSmall.down ⋙ totalProj F).obj x) := by
    refine (Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _).trans
      ((bigFlatSmallSiteTopFppfChar F hF site _ _).trans ?_)
    refine (GrothendieckTopology.mem_over_iff _ _).trans ?_
    exact iff_of_eq (congrArg (· ∈ Scheme.fppfTopology
      ((H ⋙ AsSmall.down ⋙ totalProj F).obj x)) e.symm)
  refine h₁.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact Functor.mem_restrictedTopology_of_functorPushforward_mem
      (functorPushforward_mem_of_natIso Scheme.fppfTopology i.symm T h)
  · exact functorPushforward_mem_of_natIso Scheme.fppfTopology i T
      (totalCategory_functorPushforward_mem (fun U => X.isGroupoid U.unop) _ h)

end HodgeAtoms.Stack
