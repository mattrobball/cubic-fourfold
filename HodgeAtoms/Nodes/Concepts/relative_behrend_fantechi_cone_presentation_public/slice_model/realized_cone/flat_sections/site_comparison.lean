module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_site_top_fppf_char

/-!
# From the small big flat site of a stack over a base to the big flat site of its extension

Let `F` be a stack over schemes over `S`, and let `X` be its extension to all schemes. The points
of `F` and the points of `X` form equivalent categories. This file records the functor from points
of `F` to points of `X`, the comparison of test schemes, and that the functor is continuous for the
flat topologies.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- If the image of a sieve under a functor covers, then so does its image under an isomorphic
functor. -/
theorem functorPushforward_mem_of_natIso {A B : Type*} [Category* A] [Category* B]
    (J : GrothendieckTopology B) {H₁ H₂ : A ⥤ B} (i : H₂ ≅ H₁) {Z : A} (T : Sieve Z)
    (hT : T.functorPushforward H₁ ∈ J (H₁.obj Z)) : T.functorPushforward H₂ ∈ J (H₂.obj Z) := by
  refine J.superset_covering ?_ (J.pullback_stable (i.hom.app Z) hT)
  rintro W f ⟨Y, g, k, hg, hk⟩
  refine ⟨Y, g, k ≫ i.inv.app Y, hg, ?_⟩
  rw [Category.assoc, ← i.inv.naturality g, ← reassoc_of% hk, i.hom_inv_id_app, Category.comp_id]

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})

/-- The functor from points of `F` to points of the extension of `F` to all schemes. -/
def bigFlatToTotal : AsSmall.{1} F.CoGrothendieck ⥤ (sliceExtension F).CoGrothendieck :=
  haveI := sliceExtensionTotalComparison_isEquivalence F
  AsSmall.down ⋙ (sliceExtensionTotalComparison F).inv

/-- Going to the extension of `F` and back is the identity on points of `F`. -/
def bigFlatToTotalCounit :
    bigFlatToTotal F ⋙ sliceExtensionTotalComparison F ≅ AsSmall.down :=
  haveI := sliceExtensionTotalComparison_isEquivalence F
  Functor.isoWhiskerLeft AsSmall.down (sliceExtensionTotalComparison F).asEquivalence.counitIso

/-- A point of the extension of `F` is recovered from the point of `F` that it defines. -/
def bigFlatToTotalUnit :
    (sliceExtensionTotalComparison F ⋙ AsSmall.up) ⋙ bigFlatToTotal F ≅ 𝟭 _ :=
  haveI := sliceExtensionTotalComparison_isEquivalence F
  (sliceExtensionTotalComparison F).asEquivalence.unitIso.symm

/-- The two comparisons agree on points of `F` which come from points of the extension. -/
theorem bigFlatToTotalCounit_up (x : (sliceExtension F).CoGrothendieck) :
    (bigFlatToTotalCounit F).hom.app ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x) =
      (sliceExtensionTotalComparison F).map ((bigFlatToTotalUnit F).hom.app x) := by
  haveI := sliceExtensionTotalComparison_isEquivalence F
  exact (sliceExtensionTotalComparison F).asEquivalence.counit_app_functor x

/-- The functor from points of `F` to points of its extension does not change the test scheme. -/
def bigFlatToTotalBase :
    bigFlatToTotal F ⋙ Pseudofunctor.CoGrothendieck.forget (sliceExtension F) ≅
      AsSmall.down ⋙ totalProj F :=
  Functor.isoWhiskerLeft (bigFlatToTotal F) (sliceExtensionTotalComparisonProjection F).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (bigFlatToTotalCounit F) (totalProj F)

/-- On a point of `F` which comes from a point `x` of the extension, the comparison of test schemes
is the map of test schemes of the comparison of points, followed by the equality of the two test
schemes of `x`. -/
theorem bigFlatToTotalBase_up (x : (sliceExtension F).CoGrothendieck) :
    (bigFlatToTotalBase F).hom.app ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x) =
      ((bigFlatToTotalUnit F).hom.app x).base ≫ eqToHom x.fiber.2.symm := by
  have h1 : (bigFlatToTotalBase F).hom.app
        ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x) =
      (sliceExtensionTotalComparisonProjection F).inv.app _ ≫
        (totalProj F).map ((bigFlatToTotalCounit F).hom.app
          ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)) :=
    congrArg ((sliceExtensionTotalComparisonProjection F).inv.app _ ≫ ·) (Category.id_comp _)
  rw [h1, bigFlatToTotalCounit_up]
  exact ((sliceExtensionTotalComparisonProjection F).inv.naturality
    ((bigFlatToTotalUnit F).hom.app x)).symm

variable (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

/-- The functor from points of `F` to points of its extension is continuous for the flat
topologies. -/
theorem bigFlatToTotal_isContinuous :
    (bigFlatToTotal F).IsContinuous
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
      ((Pseudofunctor.CoGrothendieck.forget
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).restrictedTopology
          Scheme.fppfTopology) := by
  haveI := sliceExtensionTotalComparison_isEquivalence F
  haveI hd : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsEquivalence :=
    inferInstanceAs AsSmall.equiv.inverse.IsEquivalence
  haveI : (bigFlatToTotal F).IsEquivalence := by
    delta bigFlatToTotal
    exact Functor.isEquivalence_trans _ _
  haveI : ∀ T : Scheme.{0}, IsGroupoid (((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).obj ⟨op T⟩) :=
    fun T => (StackOver.ofSlice F hF hStk).X.isGroupoid T
  haveI := cotangentForget_isContinuous_restricted
    (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor Scheme.fppfTopology
  refine Functor.isContinuous_iff_coverPreserving.2 ⟨fun {Z T} hT => ?_⟩
  have h1 : T.functorPushforward AsSmall.down ∈ site.siteTopology (AsSmall.down.obj Z) :=
    (Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _).1 hT
  have h2 := (bigFlatSmallSiteTopFppfChar F hF site _ _).1 h1
  have h3 := (Scheme.fppfTopology.over_forget_coverPreserving S).cover_preserve h2
  have e : T.functorPushforward (AsSmall.down ⋙ totalProj F) =
      ((T.functorPushforward AsSmall.down).functorPushforward
        (Pseudofunctor.CoGrothendieck.forget F)).functorPushforward (Over.forget S) :=
    (Sieve.functorPushforward_comp AsSmall.down (totalProj F) T).trans
      (Sieve.functorPushforward_comp (Pseudofunctor.CoGrothendieck.forget F) (Over.forget S)
        (T.functorPushforward AsSmall.down))
  have h4 : T.functorPushforward (AsSmall.down ⋙ totalProj F) ∈
      Scheme.fppfTopology ((AsSmall.down ⋙ totalProj F).obj Z) :=
    Eq.mpr (congrArg (· ∈ Scheme.fppfTopology ((AsSmall.down ⋙ totalProj F).obj Z)) e) h3
  refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
  exact Eq.mp (congrArg (· ∈ Scheme.fppfTopology ((bigFlatToTotal F ⋙
    Pseudofunctor.CoGrothendieck.forget (sliceExtension F)).obj Z))
      (Sieve.functorPushforward_comp (bigFlatToTotal F)
        (Pseudofunctor.CoGrothendieck.forget (sliceExtension F)) T))
    (functorPushforward_mem_of_natIso Scheme.fppfTopology (bigFlatToTotalBase F) T h4)

end HodgeAtoms.Stack
