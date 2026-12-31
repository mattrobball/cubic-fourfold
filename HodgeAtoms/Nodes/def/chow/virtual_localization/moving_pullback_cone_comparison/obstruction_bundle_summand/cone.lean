module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.ordinary_excess_cone_gysin
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.ordinary_excess_cone_gysin.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.cone_chart_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart_fields
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childC_coneDimension
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.coneDimension_quotientPart
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.dual_biprod_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.cone_terms
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.dual_iso_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.image_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.gysin_degree
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.standard_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.normalized_witness
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank.of_rank
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes

import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed_immersion

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- Let the complex of `E'` be the sum of the complex of `E` with the dual of a bundle `N` in degree
`-1`, with the arrow of `E` on the first summand and zero on the second. For suitable cone data the
virtual class of `E'` is the Gysin image of the cone of `E` in the sum of its bundle with `N`. -/
theorem exists_coneWitness_biprod
    {k : Type} [Field k] {W B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hB : SmoothAlgebraicStackOfDimension B b)
    (q : StackOver.Hom W B) {t₁ t₀ : ℕ}
    (E : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE₀ : BehrendFantechiConeWitness hW hB q E t₁ t₀)
    (N : StackFiniteLocallyFreeModule W.X) (c : ℕ)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (P : DifferentialStackModules W.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P)
    (E' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hp : E'.presentation = E.presentation)
    (β : E'.resolution ≅
        E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)
    (α : DerivedCategory.Q.obj E'.resolution ≅
        DerivedCategory.Q.obj E.resolution ⊞ (dmDegreeZero P)⟦(1 : ℤ)⟧)
    (_ : α.hom ≫ biprod.fst = DerivedCategory.Q.map (β.hom ≫ biprod.fst))
    (_ : E'.morphism = α.hom ≫ biprod.desc E.morphism 0 ≫
        eqToHom (congrArg (fun R => R.cotangentObject hW.1 hB.1) hp.symm)) :
    ∃ (H : BehrendFantechiConeWitness hW hB q E t₁ t₀)
      (J : BehrendFantechiConeWitness hW hB q E' (t₁ + c) t₀),
      OrdinaryExcessConeGysin H N c hN (rationalChowReindex (X := W.X)
        (show b + (t₀ : ℤ) - ((t₁ + c : ℕ) : ℤ) = b + t₀ - t₁ - c by push_cast; ring)
        (behrendFantechiVirtualClass hW hB q E' J)) := by
  obtain ⟨V, hs⟩ := exists_totalSpace_standardSection hW.1 t₁ hE₀.M₁ hE₀.V₁.rank_eq
  obtain ⟨hE, T, b₀, b₁, hs₁, hb, crit⟩ := exists_normalizedConeWitness_of_totalSpace hW hB q E hE₀ V
    (fun M V => ∀ {Y : StackInGroupoids.{0}} (f : Y.toSchPseudofunctor ⟶ V.total.toSchPseudofunctor)
      (y : Y.toSchPseudofunctor.CoGrothendieck),
      HEq (V.universal.1 (Opposite.op ((Pseudofunctor.CoGrothendieck.map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf W.X M) f y)) hs
  obtain ⟨δ', hδ'fst, hδ'snd⟩ :
      ∃ δ' : hE.M₀.carrier ⟶ (stackFiniteLocallyFree_biprod hE.M₁ N).carrier,
        δ' ≫ stackFiniteLocallyFree_biprod_fst hE.M₁ N = hE.δ ∧
        δ' ≫ stackFiniteLocallyFree_biprod_snd hE.M₁ N = 0 := by
    obtain ⟨g, hg1, hg2⟩ := stackFiniteLocallyFree_biprod_exists_lift hE.M₁ N hE.δ 0
    exact ⟨g, hg1, hg2⟩
  let e0 : E'.resolution.X 0 ≅ E.resolution.X 0 :=
    asIso (β.hom.f 0) ≪≫ (HomologicalComplex.eval _ _ 0).mapBiprod _ _ ≪≫
      (isoBiprodZero (isZero_zero _)).symm
  let e1 : E'.resolution.X (-1) ≅ E.resolution.X (-1) ⊞ P :=
    asIso (β.hom.f (-1)) ≪≫ (HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P) ≪≫
      biprod.mapIso (Iso.refl _) (Iso.refl _)
  obtain ⟨c2⟩ := stackFiniteLocallyFree_toEtale_iso_dual hW.1 N ε
  obtain ⟨dualIso0', dualIso1', dualIsoEq'⟩ :=
    exists_dualIsoEq'_of hW hB q E hE N c P E' β δ' hδ'fst hδ'snd c2
  obtain ⟨εcancel, -⟩ := sheafOfModules_restrictScalars_cancel_iso
    (structureSheafComparison W.X).symm
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N))
  have hPrank : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj P) c :=
    etaleModuleHasRank_of_iso
      (εcancel.symm ≪≫
        (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).mapIso ε)
      (stackFiniteLocallyFree_toEtale_hasRank hW.1 _ c
        (stackFiniteLocallyFree_dual_rank N c hN))
  have hr' : E'.HasRanks (t₁ + c) t₀ := by
    have hsplit : (ShortComplex.mk
        (biprod.inl : (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj
          (E.resolution.X (-1)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj
            (E.resolution.X (-1)) ⊞
          (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj P)
        (biprod.snd) (by simp)).Splitting :=
      { r := biprod.fst
        s := biprod.inr
        f_r := biprod.inl_fst
        s_g := biprod.inr_snd
        id := biprod.total }
    have hsum : EtaleModuleHasRank
        ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj
          (E.resolution.X (-1)) ⊞
          (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj P)
        (t₁ + c) :=
      etaleModuleHasRank_of_shortExact _ hsplit.shortExact hE.geometry.ranks.1 hPrank
    have hmap : (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj
          (E.resolution.X (-1) ⊞ P) ≅
        (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj
            (E.resolution.X (-1)) ⊞
          (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj P := {
      hom := biprod.lift
        ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).map biprod.fst)
        ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).map biprod.snd)
      inv := biprod.desc
        ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).map biprod.inl)
        ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).map biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
          biprod.total]
        simp
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← Functor.map_comp] }
    have h1 : EtaleModuleHasRank
        ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj
          (E'.resolution.X (-1))) (t₁ + c) :=
      etaleModuleHasRank_of_iso
        (hmap.symm ≪≫
          (SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).mapIso e1.symm) hsum
    have h0 : EtaleModuleHasRank
        ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj
          (E'.resolution.X 0)) t₀ :=
      etaleModuleHasRank_of_iso
        ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).mapIso e0.symm)
        hE.geometry.ranks.2
    exact ⟨h1, h0⟩
  have hgeo' : E'.ConeHypotheses hW hB q (t₁ + c) t₀ :=
    E'.coneHypotheses_of_hasRanks hW hB q hr'
  obtain ⟨V₁'⟩ := bundleGeometry_totalSpaceExists W.X hW.1 (t₁ + c)
    (stackFiniteLocallyFree_biprod hE.M₁ N)
    (stackFiniteLocallyFree_biprod_rank hE.M₁ N t₁ c hE.V₁.rank_eq hN)
  obtain ⟨Q', hQ'⟩ := behrendFantechiQuotientPart_exists_over W hW.1 hE.M₀
    (stackFiniteLocallyFree_biprod hE.M₁ N) δ' V₁'
  obtain ⟨VN, hsN⟩ := exists_totalSpace_standardSection hW.1 c N hN
  have hV : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 hE.V₁) :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase W hW t₁ hE.M₁ hE.V₁
  have hU : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 VN) :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase W hW c N VN
  have hVS : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 V₁') :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase W hW (t₁ + c)
      (stackFiniteLocallyFree_biprod hE.M₁ N) V₁'
  obtain ⟨fπU, dπU⟩ := bundleProjection_flatPureRelativeDimension_overBase W hW c N VN
  obtain ⟨fπW, dπW⟩ := bundleProjection_flatPureRelativeDimension_overBase W hW (t₁ + c)
    (stackFiniteLocallyFree_biprod hE.M₁ N) V₁'
  obtain ⟨fπ, dπ⟩ := bundleProjection_flatPureRelativeDimension_overBase W hW t₁ hE.M₁ hE.V₁
  let pr₁ : StackOver.Hom (bundleTotalSpace hW.1 V₁') (bundleTotalSpace hW.1 hE.V₁) :=
    sectionProductFst (V₁ := hE.V₁) (V₁₂ := V₁') hW
  let pr₂ : StackOver.Hom (bundleTotalSpace hW.1 V₁') (bundleTotalSpace hW.1 VN) :=
    sectionProductSnd (V₂ := VN) (V₁₂ := V₁') hW
  have ef : pr₁.left.vcomp (bundleProj hW.1 hE.V₁).left = (bundleProj hW.1 V₁').left :=
    sectionProductFst_proj hW
  have sq : IsTwoCartesian pr₁.left pr₂.left (bundleProj hW.1 hE.V₁).left (bundleProj hW.1 VN).left :=
    sectionProductFirstSquare (V₁ := hE.V₁) (V₂ := VN) (V₁₂ := V₁') hW
  obtain ⟨zero, _a₀, ezf, ezg, _ea, _hzcart, _ha, hproper⟩ :=
    exists_sectionProductZero hW hE.V₁ VN V₁' hV hVS hU
  obtain ⟨cone', hp', hreal', hinv, himage⟩ := exists_zeroSection_cone hW hB q E E' hgeo' hE.δ T b₀ b₁ hb
    P (isFiniteLocallyFree_of_etaleModuleHasRank P c hPrank) c2 hp α (by assumption) δ' hδ'fst hδ'snd
    hE.V₁ VN V₁' hs₁ hsN Q' hQ' zero ezf ezg (_ea ▸ _hzcart)
    (cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) hE.bundleEq)
      (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left))
    (by rw [cast_closedSubstack_inverseImage]; exact crit)
  have hclosed : HodgeAtoms.Stack.IsClosedImmersion zero.left :=
    isClosedImmersion_top_of_isTwoCartesian (isTwoCartesian_swap _hzcart)
      (_ea ▸ vectorBundleZeroSection_isClosedImmersion W hW.1 c N VN)
  have hmatch := fun a : ℤ => chowProperPushforward_fundamentalClass_of_image hV hVS zero
    hclosed hproper _ _ hinv himage a
  obtain ⟨rCart, ⟨sqAt⟩⟩ := cartier_inverseImage_isTwoCartesian Q'.quotient cone'.subcone
  obtain ⟨toX, htoXleft, htrans⟩ := translationQuotient_of_quotientPart hW.1 hE.M₀
    (stackFiniteLocallyFree_biprod hE.M₁ N) δ' V₁' Q' hQ'
  let Jlit : BehrendFantechiConeWitness hW hB q E' (t₁ + c) t₀ := {
    presentation := {
      ambient := Q'.ambient, cone := cone', bundle := Q'.bundle,
      bundleDM := quotientPart_bundleDM hW V₁' Q', quotient := Q'.quotient,
      projection := Q'.projection,
      projectionFlat := quotientPart_projectionFlat hW V₁' Q',
      projectionDim := quotientPart_projectionDim hW V₁' Q',
      obstructionRanks := hgeo'.ranks,
      homotopy := quotientPart_homotopy hW V₁' Q' (b + (t₀ : ℤ) - ((t₁ + c : ℕ) : ℤ)),
      coneProjectionAgreement := quotientPart_coneProjectionAgreement hW V₁' Q' cone' hp',
      translationQuotient := ⟨toX, htoXleft.trans hp'.symm, htrans⟩,
      chartwiseNormalCone := chartwiseNormalCone_of_realized hW.1 hB.1 q E'
        (stackFiniteLocallyFree_biprod hE.M₁ N) hE.M₀ δ' V₁' Q' hQ' cone' hp' hreal' },
    M₁ := stackFiniteLocallyFree_biprod hE.M₁ N, M₀ := hE.M₀, δ := δ', V₁ := V₁',
    V₀ := hE.V₀, bundleEq := Q'.bundleEq, projectionEq := Q'.projectionEq,
    dualIso₀ := dualIso0', dualIso₁ := dualIso1', dualIsoEq := dualIsoEq',
    quotientChartMap := Q'.quotientChartMap,
    quotientTrivialization := Q'.quotientTrivialization,
    quotientRestriction := Q'.quotientRestriction,
    quotientChartEquiv := Q'.quotientChartEquiv,
    quotientChartSections := Q'.quotientChartSections,
    quotientHeQ := quotientPart_quotientHeQ_iso hW V₁' Q' cone' hp',
    quotientSectionProjection := Q'.quotientSectionProjection,
    quotientTriangle := quotientPart_quotientTriangle_iso hW V₁' Q' cone' hp',
    quotientCommutation := Q'.quotientCommutation,
    quotientUniversalSection := Q'.quotientUniversalSection,
    quotientCommutationLaw := quotientPart_quotientCommutationLaw hW V₁' Q' cone' hp',
    geometry := hgeo', realizesMorphism := hreal',
    conePullbackMap := rCart.left,
    conePullbackSquare := sqAt.square, conePullbackApex := sqAt.apex_eq,
    conePullbackFst := sqAt.fst_heq, conePullbackSnd := sqAt.snd_heq,
    coneDimension := quotientPart_inverseImage_hasDimensionAt W hW.1
      (stackFiniteLocallyFree_biprod hE.M₁ N) hE.M₀ δ' V₁' hE.V₀ Q' cone'.subcone
      (coneDimension_of_realized hW hB q E' hgeo'
        (stackFiniteLocallyFree_biprod hE.M₁ N) hE.M₀ δ' V₁' Q' hQ' cone' hp' hreal') }
  refine ⟨hE, Jlit, ?_⟩
  refine (ordinaryExcessConeGysin_iff hE N c hN _).mpr ?_
  refine ⟨hV, fπ, dπ, VN, V₁', hU, fπU, dπU, hVS, fπW, dπW, pr₁, pr₂, zero, hproper,
    sq, ⟨eqToIso ef⟩, ezf, ezg, ?_, ?_⟩
  · have hBFJ : behrendFantechiVirtualClass hW hB q E' Jlit =
        rationalChowZeroSectionGysin W hW (t₁ + c) (stackFiniteLocallyFree_biprod hE.M₁ N) V₁'
          hVS fπW dπW (b + (t₀ : ℤ) - ((t₁ + c : ℕ) : ℤ))
          (closedSubstackFundamentalChowClass (bundleTotalSpace hW.1 V₁') hVS
            (cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) Q'.bundleEq)
              (cone'.subcone.inverseImage Q'.quotient.left))
            ((b + (t₀ : ℤ) - ((t₁ + c : ℕ) : ℤ)) + ((t₁ + c : ℕ) : ℤ))) := by
      rw [behrendFantechiVirtualClass_eq_coneChart hW hB q E' Jlit hVS fπW dπW,
        coneChartZeroSectionClass_eq] <;> rfl
    rw [hBFJ]
    refine (rationalChowZeroSectionGysin_family W hW (t₁ + c) (stackFiniteLocallyFree_biprod hE.M₁ N) V₁'
      hVS fπW dπW (fun a => closedSubstackFundamentalChowClass (bundleTotalSpace hW.1 V₁') hVS
        (cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) Q'.bundleEq)
          (cone'.subcone.inverseImage Q'.quotient.left)) a) _).trans ?_
    refine congrArg _ ((hmatch _).trans ?_)
    exact (rationalChowReindex_family (fun a => chowProperPushforward k a hV hVS zero hproper
      (closedSubstackFundamentalChowClass (bundleTotalSpace hW.1 hE.V₁) hV
        (cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) hE.bundleEq)
          (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)) a)) _).symm
  · have hBF : rationalChowZeroSectionGysin W hW t₁ hE.M₁ hE.V₁ hV fπ dπ
        (b + (t₀ : ℤ) - t₁)
        (closedSubstackFundamentalChowClass (bundleTotalSpace hW.1 hE.V₁) hV
          (cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) hE.bundleEq)
            (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left))
          (b + (t₀ : ℤ) - t₁ + (t₁ : ℤ))) =
        behrendFantechiVirtualClass hW hB q E hE := by
      have h1 := behrendFantechiVirtualClass_eq hW hB q E hE
      rw [coneChartZeroSectionClass_eq] at h1
      exact h1.symm
    exact hBF

end HodgeAtoms
