module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.over_post_site_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import Mathlib.CategoryTheory.Whiskering

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_site_top_fppf_char
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.site_comparison
import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.slice_site_continuity

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A map between slice extensions induces a functor on the small models of
their big flat sites. It commutes with projection to schemes, is continuous and
cocontinuous, and induces an equivalence on every slice. -/
theorem exists_bigFlatReindex {S : Scheme.{0}}
    (F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (sF : F.IsStack (Scheme.fppfTopology.over S))
    (sG : G.IsStack (Scheme.fppfTopology.over S))
    (siteF : @StackBigFlatSite S F (fun T => hF (op T)))
    (siteG : @StackBigFlatSite S G (fun T => hG (op T)))
    (r : StackInGroupoids.Hom (StackOver.ofSlice G hG sG).X (StackOver.ofSlice F hF sF).X) :
    let JF := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology siteF.siteTopology
    let JG := (AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _).inducedTopology siteG.siteTopology
    ∃ R : AsSmall.{1} G.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck,
      Nonempty ((sliceExtensionTotalComparison G ⋙ AsSmall.up.{0,1,1}) ⋙ R ≅
        map r ⋙ sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}) ∧
      Nonempty (R ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
        AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget G ⋙ Over.forget S) ∧
      (∀ x, (Over.post (X := x) R).IsEquivalence) ∧
      (∀ x, (Over.post (X := x) R).IsDenseSubsite (JG.over x) (JF.over (R.obj x))) ∧
      R.IsContinuous JG JF ∧ R.IsCocontinuous JG JF := by
  intro JF JG
  let X := (StackOver.ofSlice F hF sF).X
  let Y := (StackOver.ofSlice G hG sG).X
  let J : X.toSchPseudofunctor.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck :=
    sliceExtensionTotalComparison F ⋙ AsSmall.up
  let K : Y.toSchPseudofunctor.CoGrothendieck ⥤ AsSmall.{1} G.CoGrothendieck :=
    sliceExtensionTotalComparison G ⋙ AsSmall.up
  have : J.IsEquivalence := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have : K.IsEquivalence := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence G
  let L : AsSmall.{1} G.CoGrothendieck ⥤ Y.toSchPseudofunctor.CoGrothendieck :=
    bigFlatToTotal G
  let hKL : K ⋙ L ≅ 𝟭 _ := bigFlatToTotalUnit G
  have : (K ⋙ L).IsEquivalence := Functor.isEquivalence_of_iso hKL.symm
  have : L.IsEquivalence := Functor.isEquivalence_of_comp_left K L
  let R := L ⋙ map r ⋙ J
  let P : AsSmall.{1} F.CoGrothendieck ⥤ Scheme.{0} := AsSmall.down ⋙ totalProj F
  let Q : AsSmall.{1} G.CoGrothendieck ⥤ Scheme.{0} := AsSmall.down ⋙ totalProj G
  let i : J ⋙ P ≅ Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor := sliceExtensionTotalComparisonProjection F
  let u : R ⋙ P ≅ Q := Functor.isoWhiskerLeft (L ⋙ map r) i ≪≫ bigFlatToTotalBase G
  have he : ∀ x, (Over.post (X := x) R).IsEquivalence := by
    intro x
    have : (Over.post (X := L.obj x) (map r)).IsEquivalence :=
      overPost_map_isEquivalence r _
    have eL : (Over.post (X := x) L).IsEquivalence := inferInstance
    have eJ : (Over.post (X := (map r).obj (L.obj x)) J).IsEquivalence := inferInstance
    exact Functor.isEquivalence_trans (Over.post (X := x) L)
      (Over.post (X := L.obj x) (map r) ⋙ Over.post J)
  refine ⟨R, ⟨Functor.isoWhiskerRight (bigFlatToTotalUnit G) (map r ⋙ J)⟩, ⟨u⟩, he, ?_⟩
  · have covers (H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
        (h : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
        (site : @StackBigFlatSite S H (fun T => h (op T)))
        (x : AsSmall.{1} H.CoGrothendieck) (T : Sieve x) :
        T ∈ AsSmall.down.inducedTopology site.siteTopology x ↔
        T.functorPushforward (AsSmall.down ⋙ totalProj H) ∈
          Scheme.fppfTopology ((AsSmall.down ⋙ totalProj H).obj x) := by
      have : (AsSmall.down : AsSmall.{1} H.CoGrothendieck ⥤ _).IsEquivalence :=
        inferInstanceAs AsSmall.equiv.inverse.IsEquivalence
      refine (Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _).trans
        ((bigFlatSmallSiteTopFppfChar H h site _ _).trans ?_)
      refine (GrothendieckTopology.mem_over_iff _ _).trans ?_
      rw [Sieve.functorPushforward_comp AsSmall.down]
      exact iff_of_eq (congrArg (fun t => t ∈ Scheme.fppfTopology _)
        (Stacks.CategoryTheory.Sieve.overEquiv_functorPushforward
          (Pseudofunctor.CoGrothendieck.forget H) (T.functorPushforward AsSmall.down)))
    apply continuous_cocontinuous_of_slice_equivalences JG JF R he
    intro x T
    refine (covers G hG siteG x T).trans (Iff.trans ?_ (covers F hF siteF _ _).symm)
    rw [← Sieve.functorPushforward_comp]
    exact ⟨functorPushforward_mem_of_natIso Scheme.fppfTopology u T,
      functorPushforward_mem_of_natIso Scheme.fppfTopology u.symm T⟩

end HodgeAtoms.Stack
