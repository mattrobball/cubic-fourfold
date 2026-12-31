module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_modules_pullback
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_vector_bundle_pullback_cartesian
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart_fields
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childC_coneDimension
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.coneDimension_quotientPart
import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.equivariant_chow_chern_class.independence

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Pulling back the cone witness along the base change to `T'` produces a witness on the
pulled-back obstruction theory `F` with the pulled-back modules, obstruction map and
degree minus one bundle, and the same Behrend–Fantechi class. -/
theorem bf_regularSpecialization_pullbackWitness
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - (c : ℤ)))
    (p' : StackOver.Hom
      (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i)
      (StackOver.twoFibreProduct t i))
    (e : ((StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left ≫
        p.left : (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).X.toSchPseudofunctor ⟶
        B.X.toSchPseudofunctor) ≅
      p'.left ≫ (StackOver.twoFibreProductFst t i).left)
    (cartesian : IsObstructionBaseChangeSquare p p'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i)
      (StackOver.twoFibreProductFst t i) e)
    (E' : RelativePerfectObstructionTheory p'.left
      (twoFibreProduct_dmFiniteType hT' hT hX i
        (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)).1 hB'.1)
    (compatible : E.IsBaseChangeCompatible E'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left
      (StackOver.twoFibreProductFst t i).left e)
    (hE' : BehrendFantechiConeWitness (E := E')
      (twoFibreProduct_dmFiniteType hT' hT hX i
        (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)) hB' p' r₁ r₀) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    let hX' : IsSeparatedDMFiniteType X' := twoFibreProduct_dmFiniteType hT' hT hX i test
    let M₁' := stackFiniteLocallyFree_pullback g.left hE.M₁
    let M₀' := stackFiniteLocallyFree_pullback g.left hE.M₀
    ∃ (W : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁ M₁')
      (gV : StackOver.Hom ⟨W.total, W.proj.vcomp X'.toBase⟩
        ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩)
      (eV : (gV.left ≫ hE.V₁.proj : W.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
        W.proj ≫ g.left)
      (sqV : TwoCartesianSquare hE.V₁.proj g.left)
      (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
      (hF : BehrendFantechiConeWitness (E := F) hX' hB' p' r₁ r₀),
      sqV.apex = W.total.toSchPseudofunctor ∧
      HEq sqV.fst gV.left ∧ HEq sqV.snd W.proj ∧ HEq sqV.comm eV ∧
      F.presentation = E'.presentation ∧
      E.IsBaseChangeCompatible F g.left j.left e ∧
      hF.M₁ = M₁' ∧ hF.M₀ = M₀' ∧
      HEq hF.δ (stackFiniteLocallyFree_pullbackMap g.left hE.δ) ∧
      HEq hF.V₁ W ∧
      behrendFantechiVirtualClass hX' hB' p' E' hE' =
        behrendFantechiVirtualClass hX' hB' p' F hF := by
  intro test X' B' g j hX' M₁' M₀'
  classical
  have _ := cartesian
  let δ' : M₀'.carrier ⟶ M₁'.carrier :=
    stackFiniteLocallyFree_pullbackMap g.left hE.δ
  obtain ⟨R', hGE, hLE, hfl1, hfl0, eTerm, comparison, hcomp, hranks⟩ :=
    RelativePerfectObstructionTheory.exists_pulledBackResolution_termwise
      (hX' := hX'.1) E g.left
  obtain ⟨comparisonE', hcompE'⟩ := compatible
  let cIso : DerivedCategory.Q.obj R' ≅ DerivedCategory.Q.obj E'.resolution :=
    comparison.symm ≪≫ comparisonE'
  let Cmod := SheafOfModules.{1}
    (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X'.X.toSchPseudofunctor))
  let H0 := DerivedCategory.homologyFunctor Cmod 0
  let Hm1 := DerivedCategory.homologyFunctor Cmod (-1)
  let F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1 :=
    { presentation := E'.presentation
      resolution := R'
      boundedBelow := hGE
      boundedAbove := hLE
      finiteLocallyFreeMinusOne := hfl1
      finiteLocallyFreeZero := hfl0
      morphism := cIso.hom ≫ E'.morphism
      isoH0 := by
        change IsIso (H0.map (cIso.hom ≫ E'.morphism))
        have hcomp0 : H0.map (cIso.hom ≫ E'.morphism) =
            H0.map cIso.hom ≫ H0.map E'.morphism :=
          H0.map_comp cIso.hom E'.morphism
        rw [hcomp0]
        exact IsIso.comp_isIso'
          (inferInstance : IsIso (H0.map cIso.hom))
          E'.isoH0
      epiHMinus1 := by
        change Epi (Hm1.map (cIso.hom ≫ E'.morphism))
        have hcomp1 : Hm1.map (cIso.hom ≫ E'.morphism) =
            Hm1.map cIso.hom ≫ Hm1.map E'.morphism :=
          Hm1.map_comp cIso.hom E'.morphism
        rw [hcomp1]
        have hIs : IsIso (Hm1.map cIso.hom) := Functor.map_isIso Hm1 cIso.hom
        exact epi_comp'
          (@IsIso.epi_of_iso _ _ _ _ (Hm1.map cIso.hom) hIs)
          E'.epiHMinus1 }
  have hFmorph : F.morphism = cIso.hom ≫ E'.morphism := rfl
  have hFPres : F.presentation = E'.presentation := rfl
  have hFCompat : E.IsBaseChangeCompatible F g.left j.left e := by
    refine ⟨comparison, ?_⟩
    rw [hFmorph]
    have hc : comparison.hom ≫ cIso.hom = comparisonE'.hom := by
      change comparison.hom ≫ comparison.inv ≫ comparisonE'.hom = comparisonE'.hom
      exact Iso.hom_inv_id_assoc comparison comparisonE'.hom
    have hstep1 : comparison.hom ≫ (cIso.hom ≫ E'.morphism) =
        (comparison.hom ≫ cIso.hom) ≫ E'.morphism :=
      (Category.assoc comparison.hom cIso.hom E'.morphism).symm
    have hstep2 : (comparison.hom ≫ cIso.hom) ≫ E'.morphism =
        comparisonE'.hom ≫ E'.morphism :=
      congrArg (fun f => CategoryStruct.comp f E'.morphism) hc
    exact hstep1.trans (hstep2.trans hcompE')
  have hFRanks : F.HasRanks r₁ r₀ := hranks r₁ r₀ hE.geometry.ranks
  have hFgeom : F.ConeHypotheses hX' hB' p' r₁ r₀ :=
    F.coneHypotheses_of_hasRanks hX' hB' p' hFRanks
  have hM₁rank : ∀ (x : Pseudofunctor.CoGrothendieck X'.X.toSchPseudofunctor) (t : x.base),
      (M₁'.pullback x).rank t = r₁ :=
    fun x t => stackFiniteLocallyFree_pullback_rank g.left hE.M₁ r₁
      (fun y s => hE.V₁.rank_eq y s) x t
  have hM₀rank : ∀ (x : Pseudofunctor.CoGrothendieck X'.X.toSchPseudofunctor) (t : x.base),
      (M₀'.pullback x).rank t = r₀ :=
    fun x t => stackFiniteLocallyFree_pullback_rank g.left hE.M₀ r₀
      (fun y s => hE.V₀.rank_eq y s) x t
  obtain ⟨W⟩ := bundleGeometry_totalSpaceExists X'.X hX'.1 r₁ M₁' hM₁rank
  obtain ⟨W₀⟩ := bundleGeometry_totalSpaceExists X'.X hX'.1 r₀ M₀' hM₀rank
  obtain ⟨gV, eV, sqV, hsqApex, hsqFst, hsqSnd, hsqComm⟩ :=
    dmVectorBundlePullbackCartesian hX hX' g hE.M₁ hE.V₁ W
  obtain ⟨d₀', d₁', hd'⟩ := exists_dualModules_pullback hX.1 hX'.1 g.left
    E.resolution R' E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero ⟨eTerm⟩
    hE.M₁ hE.M₀ hE.δ hE.dualIso₀ hE.dualIso₁ hE.dualIsoEq
  obtain ⟨Q', hQeq'⟩ :=
    behrendFantechiQuotientPart_exists_over X' hX'.1 M₀' M₁' δ' W
  obtain ⟨cone, hp, hreal⟩ := realizedCone_of_slicePresentation hX' hB' p' F hFgeom
    M₁' M₀' δ' d₀' d₁' hd' W Q' hQeq'
  obtain ⟨r, ⟨sqAt⟩⟩ := cartier_inverseImage_isTwoCartesian Q'.quotient cone.subcone
  obtain ⟨toX, htoXleft, htrans⟩ :=
    translationQuotient_of_quotientPart hX'.1 M₀' M₁' δ' W Q' hQeq'
  let hF : BehrendFantechiConeWitness (E := F) hX' hB' p' r₁ r₀ :=
    { presentation := {
        ambient := Q'.ambient
        cone := cone
        bundle := Q'.bundle
        bundleDM := quotientPart_bundleDM hX' W Q'
        quotient := Q'.quotient
        projection := Q'.projection
        projectionFlat := quotientPart_projectionFlat hX' W Q'
        projectionDim := quotientPart_projectionDim hX' W Q'
        obstructionRanks := hFgeom.ranks
        homotopy := quotientPart_homotopy hX' W Q'
          ((b - (c : ℤ)) + (r₀ : ℤ) - (r₁ : ℤ))
        coneProjectionAgreement := quotientPart_coneProjectionAgreement hX' W Q' cone hp
        translationQuotient := ⟨toX, htoXleft.trans hp.symm, htrans⟩
        chartwiseNormalCone := chartwiseNormalCone_of_realized hX'.1 hB'.1 p' F
          M₁' M₀' δ' W Q' hQeq' cone hp hreal }
      M₁ := M₁'
      M₀ := M₀'
      δ := δ'
      V₁ := W
      V₀ := W₀
      bundleEq := Q'.bundleEq
      projectionEq := Q'.projectionEq
      dualIso₀ := d₀'
      dualIso₁ := d₁'
      dualIsoEq := hd'
      quotientChartMap := Q'.quotientChartMap
      quotientTrivialization := Q'.quotientTrivialization
      quotientRestriction := Q'.quotientRestriction
      quotientChartEquiv := Q'.quotientChartEquiv
      quotientChartSections := Q'.quotientChartSections
      quotientHeQ := quotientPart_quotientHeQ_iso hX' W Q' cone hp
      quotientSectionProjection := Q'.quotientSectionProjection
      quotientTriangle := quotientPart_quotientTriangle_iso hX' W Q' cone hp
      quotientCommutation := Q'.quotientCommutation
      quotientUniversalSection := Q'.quotientUniversalSection
      quotientCommutationLaw := quotientPart_quotientCommutationLaw hX' W Q' cone hp
      geometry := hFgeom
      realizesMorphism := hreal
      conePullbackMap := r.left
      conePullbackSquare := sqAt.square
      conePullbackApex := sqAt.apex_eq
      conePullbackFst := sqAt.fst_heq
      conePullbackSnd := sqAt.snd_heq
      coneDimension := quotientPart_inverseImage_hasDimensionAt X' hX'.1
        M₁' M₀' δ' W W₀ Q' cone.subcone
        (coneDimension_of_realized hX' hB' p' F hFgeom M₁' M₀' δ' W Q'
          hQeq' cone hp hreal) }
  have hclass : behrendFantechiVirtualClass hX' hB' p' E' hE' =
      behrendFantechiVirtualClass hX' hB' p' F hF := by
    let hcmp : DerivedCategory.Q.obj E'.resolution ≅ DerivedCategory.Q.obj F.resolution :=
      cIso.symm
    have hcomm : hcmp.hom ≫ F.morphism =
        E'.morphism ≫
          (dmCotangentIdentitySquareIso hX'.1 hB'.1 p'.left
            E'.presentation F.presentation).hom := by
      have hid : (dmCotangentIdentitySquareIso hX'.1 hB'.1 p'.left
          E'.presentation F.presentation).hom = 𝟙 _ :=
        dmCotangentIdentitySquareIso_self hX'.1 hB'.1 p'.left E'.presentation
      rw [hid]
      change cIso.inv ≫ (cIso.hom ≫ E'.morphism) = E'.morphism ≫ 𝟙 _
      have hstep1 : cIso.inv ≫ (cIso.hom ≫ E'.morphism) = E'.morphism :=
        Iso.inv_hom_id_assoc cIso E'.morphism
      have hstep2 : E'.morphism =
          E'.morphism ≫ 𝟙 (E'.presentation.cotangentObject hX'.1 hB'.1) :=
        (Category.comp_id E'.morphism).symm
      exact hstep1.trans hstep2
    have h := behrendFantechiVirtualClass_presentationIndependence
      hX' hB' p' E' F hE' hF hcmp hcomm rfl
    calc
      behrendFantechiVirtualClass hX' hB' p' E' hE'
        = rationalChowReindex (X := X'.X)
            (rfl : ((b - (c : ℤ)) + (r₀ : ℤ) - (r₁ : ℤ)) =
              ((b - (c : ℤ)) + (r₀ : ℤ) - (r₁ : ℤ)))
            (behrendFantechiVirtualClass hX' hB' p' E' hE') :=
          (rationalChowReindex_rfl (X := X'.X)
            (m := (b - (c : ℤ)) + (r₀ : ℤ) - (r₁ : ℤ)) _).symm
      _ = rationalChowReindex (X := X'.X)
            (show (b - (c : ℤ)) + (r₀ : ℤ) - (r₁ : ℤ) =
              (b - (c : ℤ)) + (r₀ : ℤ) - (r₁ : ℤ) by omega)
            (behrendFantechiVirtualClass hX' hB' p' E' hE') :=
          rationalChowReindex_eq_proof _ _ _
      _ = behrendFantechiVirtualClass hX' hB' p' F hF := h
  refine ⟨W, gV, eV, sqV, F, hF, hsqApex, hsqFst, hsqSnd, hsqComm,
    hFPres, hFCompat, rfl, rfl, HEq.rfl, HEq.rfl, hclass⟩

end HodgeAtoms.Stack
