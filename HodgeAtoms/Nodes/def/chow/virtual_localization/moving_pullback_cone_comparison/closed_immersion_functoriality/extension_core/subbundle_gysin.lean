module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_inverse_image_integral
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.image_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_gysin.integral_cycle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_gysin.inverse_image_iso

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- **Zero sections and specialization along a subbundle.** Let `i` be a closed immersion over `W` of the total
space of a bundle `N` of rank `c` in the total space of a bundle `N'` of rank `r + c`, with its
normal cone embedded in a bundle of rank `r` over `N`, and suppose the total space of that bundle is
identified over `W` with the total space of a bundle `T` on `W`. Specializing a class of `N'` along
`i` and intersecting with the zero section of `T` is intersecting with the zero section of `N'`. -/
theorem zeroSectionGysin_specialization_subbundle
    {k : Type} [Field k] {W : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) {c r t : ℕ} (ht : t = r + c)
    {N N' T : StackFiniteLocallyFreeModule W.X}
    (A : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c N)
    (hA : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 A))
    (A' : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 t N')
    (hA' : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 A'))
    (flat' : IsFlatMorphismDMStacks (bundleProj hW.1 A').left)
    (dim' : IsPureRelativeDimensionDMStacks (bundleProj hW.1 A').left t)
    (AT : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 t T)
    (hAT : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 AT))
    (flatT : IsFlatMorphismDMStacks (bundleProj hW.1 AT).left)
    (dimT : IsPureRelativeDimensionDMStacks (bundleProj hW.1 AT).left t)
    -- the closed immersion of bundles and its normal cone
    (i : StackOver.Hom (bundleTotalSpace hW.1 A) (bundleTotalSpace hW.1 A'))
    (closed : IsClosedImmersion i.left)
    (over : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace hW.1 A).X.toSchPseudofunctor) (G := W.X.toSchPseudofunctor))
      (i.left.vcomp (bundleProj hW.1 A').left) (bundleProj hW.1 A).left))
    {F : StackFiniteLocallyFreeModule (bundleTotalSpace hW.1 A).X}
    (I : NormalConeEmbeddingInBundle i hA r F)
    -- the identification of the two total spaces
    (a : StackOver.Hom (bundleTotalSpace hA.1 I.bundle) (bundleTotalSpace hW.1 AT))
    (pa : IsProperMorphismDMStacks I.bundleFinite hAT a)
    (equiv : a.left.IsFiberwiseEquiv)
    (over' : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace hA.1 I.bundle).X.toSchPseudofunctor) (G := W.X.toSchPseudofunctor))
      (a.left.vcomp (bundleProj hW.1 AT).left)
      ((bundleProj hA.1 I.bundle).left.vcomp (bundleProj hW.1 A).left)))
    (d : ℤ) (x : rationalChowGroup (bundleTotalSpace hW.1 A').X (d + (t : ℤ))) :
    rationalChowZeroSectionGysin W hW t T AT hAT flatT dimT d
        (chowProperPushforward k (d + (t : ℤ)) I.bundleFinite hAT a pa
          (chowProperPushforward k (d + (t : ℤ)) I.coneFinite I.bundleFinite I.embed I.embedProper
            (stackDeformationSpecialization I.deformation hA' I.deformationFinite
              I.parameterFlat I.openFlat I.openDim (d + (t : ℤ)) x))) =
      rationalChowZeroSectionGysin W hW t N' A' hA' flat' dim' d x := by
  -- both sides agree once specialization carries the pullback of a class to its pullback
  have key : (chowProperPushforward k (d + (t : ℤ)) I.bundleFinite hAT a pa).comp
      ((chowProperPushforward k (d + (t : ℤ)) I.coneFinite I.bundleFinite I.embed I.embedProper).comp
        ((stackDeformationSpecialization I.deformation hA' I.deformationFinite
          I.parameterFlat I.openFlat I.openDim (d + (t : ℤ))).comp
          (rationalChowFlatPullback hA' hW (bundleProj hW.1 A') flat' t dim' d))) =
      rationalChowFlatPullback hAT hW (bundleProj hW.1 AT) flatT t dimT d := by
    refine rationalChowGroup_linearMap_ext hW d _ _ fun ⟨S, hS⟩ => ?_
    rw [← closedSubstackFundamentalChowClass_eq_quotient_single hW S d hS]
    have hd0 := hS.2
    obtain ⟨flatA, dimA⟩ := bundleProjection_flatPureRelativeDimension_overBase W hW c N A
    have hdt : (0 : ℤ) ≤ d + (t : ℤ) := by omega
    obtain ⟨V, hVW, -, hVd⟩ := bundleGeometry_inverseImageIntegral k W hW t N' A' hA' flat' dim' S
    obtain ⟨P, hPW, -, hPd⟩ := bundleGeometry_inverseImageIntegral k W hW c N A hA flatA dimA S
    obtain ⟨M, hMW, -, hMd⟩ := bundleGeometry_inverseImageIntegral k _ hA r F I.bundle
      I.bundleFinite I.bundleFlat I.bundleDim P
    have hVd' : V.dimension = WithBot.some (Int.toNat (d + (t : ℤ)) : ℕ∞) := by
      rw [hVd, hS.1, ← WithBot.coe_add, ← Nat.cast_add]
      congr 2
      omega
    have hMd' : M.dimension = WithBot.some (Int.toNat (d + (t : ℤ)) : ℕ∞) := by
      rw [hMd, hPd, hS.1, ← WithBot.coe_add, ← WithBot.coe_add, ← Nat.cast_add, ← Nat.cast_add]
      congr 2
      omega
    have hPV : P.W = V.W.inverseImage i.left := by
      rw [hPW, hVW]
      exact (S.W.inverseImage_inverseImage_of_iso i.left _ _ over).symm
    have hspec := push_stackDeformationSpecialization_integral I.deformation hA' I.deformationFinite
      I.coneFinite I.bundleFinite I.parameterFlat I.openFlat I.openDim I.embed I.embedClosed
      I.embedProper (bundleProj hA.1 I.bundle) I.overCentre (d + (t : ℤ)) hdt V hVd' M
      (hMW.trans (congrArg (fun Q => ClosedSubstack.inverseImage Q _) hPV)) hMd'
    have h1 := rationalChowFlatPullback_closedSubstackFundamentalChowClass (d := d) hA' hW
      (bundleProj hW.1 A') flat' dim' S.W
    have h2 := rationalChowFlatPullback_closedSubstackFundamentalChowClass (d := d) hAT hW
      (bundleProj hW.1 AT) flatT dimT S.W
    rw [← hVW] at h1
    have ha : IsClosedImmersion a.left :=
      (isClosedImmersion_iff_isRepresentableWith _).mpr (isRepresentableWith_of_iso
        (Pseudofunctor.StrongTrans.rightUnitor
          (F := (bundleTotalSpace hA.1 I.bundle).X.toSchPseudofunctor)
          (G := (bundleTotalSpace hW.1 AT).X.toSchPseudofunctor) a.left)
        ((isClosedImmersion_iff_isRepresentableWith _).mp
          (IsClosedImmersion.precomp_fiberwiseEquiv a.left equiv _ (isClosedImmersion_id _))))
    have hMa : (S.W.inverseImage (bundleProj hW.1 AT).left).inverseImage a.left = M.W := by
      rw [hMW, hPW]
      exact (S.W.inverseImage_inverseImage_of_iso a.left _ _ over').trans
        (S.W.inverseImage_inverseImage_of_iso _ _ _ ⟨Iso.refl _⟩).symm
    have h3 := chowProperPushforward_fundamentalClass_of_image I.bundleFinite hAT a ha pa M.W _ hMa
      (fun T y _ => by
        have := ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp equiv T.as.unop).essSurj
        exact ⟨_, ⟨(a.left.app T).toFunctor.objObjPreimageIso y⟩⟩) (d + (t : ℤ))
    simp only [LinearMap.comp_apply]
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ h3.symm
    refine congrArg _ (Eq.trans ?_ hspec)
    exact congrArg (fun z => chowProperPushforward k (d + (t : ℤ)) I.coneFinite I.bundleFinite
      I.embed I.embedProper (stackDeformationSpecialization I.deformation hA' I.deformationFinite
        I.parameterFlat I.openFlat I.openDim (d + (t : ℤ)) z)) h1
  have hx := rationalChowFlatPullback_rationalChowZeroSectionGysin W hW t N' A' hA' flat' dim' d x
  have hk := LinearMap.congr_fun key (rationalChowZeroSectionGysin W hW t N' A' hA' flat' dim' d x)
  simp only [LinearMap.comp_apply] at hk
  have hk' := (congrArg (fun z => chowProperPushforward k (d + (t : ℤ)) I.bundleFinite hAT a pa
    (chowProperPushforward k (d + (t : ℤ)) I.coneFinite I.bundleFinite I.embed I.embedProper
      (stackDeformationSpecialization I.deformation hA' I.deformationFinite
        I.parameterFlat I.openFlat I.openDim (d + (t : ℤ)) z))) hx).symm.trans hk
  exact (congrArg (rationalChowZeroSectionGysin W hW t T AT hAT flatT dimT d) hk').trans
    (rationalChowZeroSectionGysin_rationalChowFlatPullback W hW t T AT hAT flatT dimT d _)

end HodgeAtoms.Stack
