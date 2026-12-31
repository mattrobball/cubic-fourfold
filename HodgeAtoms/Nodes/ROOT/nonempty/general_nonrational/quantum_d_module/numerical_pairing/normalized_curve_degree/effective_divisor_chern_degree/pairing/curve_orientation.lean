module

public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign.api
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

noncomputable section

private lemma relativeHomologyULiftIntegralIso_natural
    {Q Q' : TopPair.{0}} {n : ℕ} (f : Q ⟶ Q')
    (u : (Q.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) n : ModuleCat.{0} ℤ)) :
    (relativeHomologyULiftIntegralIso Q' n).hom
        ((TopPair.singularHomologyMap f (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom u) =
      relativeHomologyMap ℤ n f ((relativeHomologyULiftIntegralIso Q n).hom u) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let B : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let eIso : Z ≅ B := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  have hcoeff : ∀ (R0 : TopPair.{0}),
      (relativeHomologyULiftIntegralIso R0 n).hom =
        HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj R0)) n ≫
          (relativeHomologyTauCetiIso ℤ R0 n).inv := by
    intro R0
    unfold relativeHomologyULiftIntegralIso
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    congr 1
    apply congrArg (HomologicalComplex.homologyMap · n)
    simp [eIso]
  have h1 : TopPair.singularHomologyMap f Z n ≫
      HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
          (TopPair.toSSetPair.obj Q')) n =
      HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
          (TopPair.toSSetPair.obj Q)) n ≫
        TopPair.singularHomologyMap f B n := by
    dsimp only [TopPair.singularHomologyMap, SSetPair.homologyMap]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun φ => HomologicalComplex.homologyMap φ n)
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).naturality
        (TopPair.toSSetPair.map f))
  have h2 : (relativeHomologyFunctor ℤ n).map f ≫ (relativeHomologyTauCetiIso ℤ Q' n).hom =
      (relativeHomologyTauCetiIso ℤ Q n).hom ≫ TopPair.singularHomologyMap f B n :=
    relativeHomologyTauCetiIso_naturality ℤ f n
  have h3 : TopPair.singularHomologyMap f B n ≫ (relativeHomologyTauCetiIso ℤ Q' n).inv =
      (relativeHomologyTauCetiIso ℤ Q n).inv ≫ (relativeHomologyFunctor ℤ n).map f := by
    rw [← cancel_mono (relativeHomologyTauCetiIso ℤ Q' n).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, h2, Iso.inv_hom_id_assoc]
  have hsq : TopPair.singularHomologyMap f Z n ≫ (relativeHomologyULiftIntegralIso Q' n).hom =
      (relativeHomologyULiftIntegralIso Q n).hom ≫ (relativeHomologyFunctor ℤ n).map f := by
    rw [hcoeff Q', hcoeff Q, ← Category.assoc, h1, Category.assoc, h3, Category.assoc]
  exact ConcreteCategory.congr_hom hsq u

/-- For a smooth connected projective curve `C` over `ℂ`, Tau Ceti's complex fundamental class
`TauCeti.complexHomologicalOrientation (ComplexPoint C)` (transferred across
`TauCeti.uliftIntHomologyIso`) equals **minus** HodgeConjecture's `integral_complex_fundamental_class`.
This is the global consequence of
`complexOrientation_localOrientation_eq_neg_standardComplexLocalClass`. -/
theorem complexCurve_fundamentalClass_eq_neg_tauCeti
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left] :
    let e1 : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
    letI : ChartedSpace ℂ (ComplexPoint C) := e1.toHomeomorph.chartedSpaceComp (ComplexPoint C)
    ∃ (hM : IsManifold 𝓘(ℂ, ℂ) 1 (ComplexPoint C)),
      letI := hM
      let oM := TauCeti.complexHomologicalOrientation (ComplexPoint C)
      (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint C)) 2).hom
          (oM.fundamentalClass Complex.finrank_real_complex) =
        -(Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 C))) := by
  intro e1
  let _ : ChartedSpace ℂ (ComplexPoint C) := e1.toHomeomorph.chartedSpaceComp (ComplexPoint C)
  have : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ (ComplexPoint C) :=
    (inferInstance : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C)).of_le le_top
  let Φ : (Fin 1 → ℂ) ≃ₘ[ℂ] ℂ := e1.toDiffeomorph
  have hM : IsManifold 𝓘(ℂ, ℂ) 1 (ComplexPoint C) :=
    (Φ.isManifold_chartedSpaceComp (ComplexPoint C)).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hM, ?_⟩
  let _ : IsManifold 𝓘(ℂ, ℂ) 1 (ComplexPoint C) := hM
  let oM := TauCeti.complexHomologicalOrientation (ComplexPoint C)
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let X := TopCat.of (ComplexPoint C)
  have hrel_nat := @relativeHomologyULiftIntegralIso_natural
  have hproj : ∀ (x : ComplexPoint C)
      (γ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Z).obj X),
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          ((TauCeti.uliftIntHomologyIso X 2).hom γ) =
        (relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
          (((pointComplementPair x).singularHomologyπ Z 2).hom γ) :=
    fun x γ =>
      ConcreteCategory.congr_hom (proper_degree_integral_projection (pointComplementPair x) 2) γ
  -- Use uniqueness of `integral_complex_fundamental_class 1 C`.
  suffices hspec :
      ∀ (x : ComplexPoint C) (ψ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
        ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
        ∀ hx : x ∈ ψ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
              (-((TauCeti.uliftIntHomologyIso X 2).hom
                (oM.fundamentalClass Complex.finrank_real_complex))) =
            chartLocalClass 1 ψ x hx by
    have heq := (integral_complex_fundamental_class 1 C).unique hspec
      (Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class 1 C)))
    exact neg_eq_iff_eq_neg.mp heq
  intro x ψ hψ hx
  have hneg :
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          (-((TauCeti.uliftIntHomologyIso X 2).hom
            (oM.fundamentalClass Complex.finrank_real_complex))) =
        -((relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          ((TauCeti.uliftIntHomologyIso X 2).hom
            (oM.fundamentalClass Complex.finrank_real_complex))) :=
    map_neg (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom _
  have hpx := hproj x (oM.fundamentalClass Complex.finrank_real_complex)
  rw [hneg, hpx, ← TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ,
    TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
  -- Build the holomorphic `ℂ`-chart `ψC` from `ψ`.
  let ψC : OpenPartialHomeomorph (ComplexPoint C) ℂ :=
    ψ.trans e1.toHomeomorph.toOpenPartialHomeomorph
  have hxC : x ∈ ψC.source := by
    simpa [ψC] using hx
  have hψC_mem : ψC ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 (ComplexPoint C) := by
    have hψ_inf : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ∞ (ComplexPoint C) :=
      IsManifold.maximalAtlas_subset_of_le le_top hψ
    have hmem_inf : ψC ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ (ComplexPoint C) := by
      intro c hc
      rw [e1.toHomeomorph.atlas_chartedSpaceComp (ComplexPoint C)] at hc
      rcases hc with ⟨φ₀, hφ₀, rfl⟩
      obtain ⟨h1, h2⟩ := hψ_inf φ₀ hφ₀
      constructor
      · have h := Φ.symm_trans_trans_mem_contDiffGroupoid h1
        rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc ψ.symm]
      · have h := Φ.symm_trans_trans_mem_contDiffGroupoid h2
        rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc φ₀.symm]
    exact IsManifold.maximalAtlas_subset_of_le (WithTop.coe_le_coe.mpr le_top) hmem_inf
  have hoMx : oM x =
      ψC.localOrientationOfOrientedChart hxC Complex.orientation Complex.finrank_real_complex :=
    TauCeti.complexHomologicalOrientation_apply_of_mem_maximalAtlas hψC_mem hxC
  rw [hoMx]
  let inclSrc : neighborhoodPointComplementPair ψ.source x ⟶ pointComplementPair x :=
    neighborhoodPointComplementPairMap ψ.source x
  let gFun : C(ψC.source, ℂ) :=
    (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ ℂ).toContinuousLinearMap).comp
      ((⟨fun y : ℂ => y - ψC x, by fun_prop⟩ : C(ℂ, ℂ)).comp ψC.sourceRestrict)
  have hgPre : gFun ⁻¹' {0} ⊆ {⟨x, hxC⟩} := by
    rintro ⟨y, hy⟩ h0
    have hy0 : ψC y - ψC x = 0 := by
      simpa [gFun, Set.mem_preimage, Set.mem_singleton_iff] using h0
    exact Subtype.ext (ψC.injOn hy hxC (sub_eq_zero.mp hy0))
  have hsrc_eq : ψC.source = ψ.source := by
    ext y; simp [ψC]
  let gPair : neighborhoodPointComplementPair ψ.source x ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun y => gFun ⟨y.1, hsrc_eq.symm ▸ y.2⟩,
        gFun.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩)
      (fun y hy h0 => hy (congrArg Subtype.val (hgPre h0)))
  let chartPair : neighborhoodPointComplementPair ψ.source x ⟶
      neighborhoodPointComplementPair ψ.target (ψ x) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun y => ⟨ψ y.1, ψ.map_source y.2⟩,
        (ψ.continuousOn.comp_continuous continuous_subtypeVal fun y => y.2).subtype_mk _⟩)
      (fun y hy h => hy (ψ.injOn y.2 hx h))
  let invChartPair : neighborhoodPointComplementPair ψ.target (ψ x) ⟶
      neighborhoodPointComplementPair ψ.source x :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun v => ⟨ψ.symm v.1, ψ.map_target v.2⟩,
        (ψ.continuousOn_symm.comp_continuous continuous_subtypeVal fun v => v.2).subtype_mk _⟩)
      (fun v hv h => hv (ψ.symm.injOn v.2 (ψ.map_source hx)
        (h.trans (ψ.left_inv hx).symm)))
  have hchart_inv : invChartPair ≫ chartPair = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v; exact Subtype.ext (Subtype.ext (ψ.right_inv v.1.2))
    · ext v; exact Subtype.ext (ψ.right_inv v.2)
  have hchart_inv' : chartPair ≫ invChartPair = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y; exact Subtype.ext (Subtype.ext (ψ.left_inv y.1.2))
    · ext y; exact Subtype.ext (ψ.left_inv y.2)
  let τ : puncturedPair ℂ 1 ⟶ pointComplementPair (ψ x) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w + ψ x, by fun_prop⟩)
      (fun w hw h => hw (by simpa using h))
  let τInv : pointComplementPair (ψ x) ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w - ψ x, by fun_prop⟩)
      (fun w hw h => hw (sub_eq_zero.mp h))
  have hτ_inv : τ ≫ τInv = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w; exact Subtype.ext (add_sub_cancel_right (G := Fin 1 → ℂ) w.1 (ψ x))
    · ext w; exact add_sub_cancel_right (G := Fin 1 → ℂ) w (ψ x)
  have hτ_inv' : τInv ≫ τ = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w; exact Subtype.ext (sub_add_cancel (G := Fin 1 → ℂ) w.1 (ψ x))
    · ext w; exact sub_add_cancel (G := Fin 1 → ℂ) w (ψ x)
  have hgPair_fac :
      gPair = chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ x) ≫
        τInv ≫ (puncturedOneToComplexPair ℂ) := by
    rw [puncturedOneToComplexPair_def]
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      apply Subtype.ext
      change (ContinuousLinearEquiv.refl ℝ ℂ)
        (ψC.sourceRestrict ⟨y.1.1, hsrc_eq.symm ▸ y.1.2⟩ - ψC x) = (ψ y.1.1 - ψ x) 0
      rw [OpenPartialHomeomorph.sourceRestrict_apply]
      rfl
    · ext y
      change (ContinuousLinearEquiv.refl ℝ ℂ)
        (ψC.sourceRestrict ⟨y.1, hsrc_eq.symm ▸ y.2⟩ - ψC x) = (ψ y.1 - ψ x) 0
      rw [OpenPartialHomeomorph.sourceRestrict_apply]
      rfl
  have hExcTgt : Function.Bijective
      (relativeHomologyMap ℤ 2 (neighborhoodPointComplementPairMap ψ.target (ψ x))) :=
    neighborhood_excision_bijective ψ.target (ψ x) ψ.open_target (ψ.map_source hx) 2
  let e1PairInv : TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)) ⟶ puncturedPair ℂ 1 :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun z _ => z, by fun_prop⟩)
      (fun z hz h => hz (congrFun h 0))
  have he1_inv : (puncturedOneToComplexPair ℂ) ≫ e1PairInv = 𝟙 _ := by
    rw [puncturedOneToComplexPair_def]
    apply MorphismProperty.Arrow.Hom.ext
    · ext v; apply Subtype.ext; funext i; fin_cases i; rfl
    · ext v; funext i; fin_cases i; rfl
  have hgPair_inj : Function.Injective (relativeHomologyMap ℤ 2 gPair) := by
    rw [hgPair_fac, relativeHomologyMap_comp, relativeHomologyMap_comp, relativeHomologyMap_comp]
    have h1 : Function.Injective (relativeHomologyMap ℤ 2 (puncturedOneToComplexPair ℂ)) := by
      intro a b hab
      have h := congrArg (relativeHomologyMap ℤ 2 e1PairInv) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, he1_inv,
        relativeHomologyMap_id] at h
      exact h
    have h2 : Function.Injective (relativeHomologyMap ℤ 2 τInv) := by
      intro a b hab
      have h := congrArg (relativeHomologyMap ℤ 2 τ) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv',
        relativeHomologyMap_id] at h
      exact h
    have h3 : Function.Injective (relativeHomologyMap ℤ 2 chartPair) := by
      intro a b hab
      have h := congrArg (relativeHomologyMap ℤ 2 invChartPair) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hchart_inv',
        relativeHomologyMap_id] at h
      exact h
    exact h1.comp (h2.comp (hExcTgt.1.comp h3))
  let srcIso : TopPair.ofSubset ({⟨x, hxC⟩}ᶜ : Set (TopCat.of ψC.source)) ⟶
      neighborhoodPointComplementPair ψ.source x :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun y => ⟨y.1, hsrc_eq ▸ y.2⟩, continuous_subtypeVal.subtype_mk _⟩)
      (fun y hy h => hy (Subtype.ext h))
  let uSrc0 := ((ψC.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxC⟩ 2).symm
    (ψC.localOrientationOfOrientedChart hxC Complex.orientation Complex.finrank_real_complex)).val
  let uSrc : ((neighborhoodPointComplementPair ψ.source x).singularHomology Z 2 : ModuleCat.{0} ℤ) :=
    (TopPair.singularHomologyMap srcIso Z 2).hom uSrc0
  have huSrc_exc :
      relativeHomologyMap ℤ 2 inclSrc
          ((relativeHomologyULiftIntegralIso (neighborhoodPointComplementPair ψ.source x) 2).hom uSrc) =
        (relativeHomologyULiftIntegralIso (pointComplementPair x) 2).hom
          (ψC.localOrientationOfOrientedChart hxC Complex.orientation Complex.finrank_real_complex).val := by
    rw [← hrel_nat inclSrc uSrc]
    congr 1
    dsimp only [uSrc]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    have hmap_eq : TopPair.singularHomologyMap (srcIso ≫ inclSrc) Z 2 =
        (localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
          ⟨x, hxC⟩ 2).hom := by
      rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_def]
      congr 1
      apply TopPair.hom_ext_of_fst
      ext y
      rw [TopPair.ofSubsetMap_fst]
      rfl
    rw [hmap_eq]
    have h1 : (localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
        ⟨x, hxC⟩ 2).hom.hom
          ((localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
            ⟨x, hxC⟩ 2).inv.hom
            (ψC.localOrientationOfOrientedChart hxC Complex.orientation
              Complex.finrank_real_complex).val) =
        (ψC.localOrientationOfOrientedChart hxC Complex.orientation
          Complex.finrank_real_complex).val :=
      ConcreteCategory.congr_hom
        (localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
          ⟨x, hxC⟩ 2).inv_hom_id _
    have hu : uSrc0 = (localHomologyIsoOfIsOpenEmbedding Z ψC.open_source.isOpenEmbedding_subtypeVal
        ⟨x, hxC⟩ 2).inv.hom
        (ψC.localOrientationOfOrientedChart hxC Complex.orientation
          Complex.finrank_real_complex).val := by
      simp [uSrc0]
      rfl
    rw [hu]
    exact h1
  let vTgt := Function.invFun
    (relativeHomologyMap ℤ 2 (neighborhoodPointComplementPairMap ψ.target (ψ x)))
    (relativeHomologyMap ℤ 2 τ (standardComplexLocalClass ℤ 1))
  let vSrc := relativeHomologyMap ℤ 2 invChartPair vTgt
  have hvSrc_exc : relativeHomologyMap ℤ 2 inclSrc vSrc = chartLocalClass 1 ψ x hx := by
    have hcomp : invChartPair ≫ inclSrc = chartTargetInverseAtSourcePairMap 1 ψ x := by
      ext t <;> rfl
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hcomp]
    rfl
  rw [← huSrc_exc, ← map_neg, ← hvSrc_exc]
  congr 1
  apply hgPair_inj
  rw [map_neg]
  have hLHS_g :
      relativeHomologyMap ℤ 2 gPair
          ((relativeHomologyULiftIntegralIso (neighborhoodPointComplementPair ψ.source x) 2).hom uSrc) =
        (relativeHomologyULiftIntegralIso (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))) 2).hom
          (Complex.orientation.localOrientation Complex.finrank_real_complex).val := by
    rw [← hrel_nat gPair uSrc]
    congr 1
    dsimp only [uSrc]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    have hloc := OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart
      ψC hxC (ContinuousLinearEquiv.refl ℝ ℂ) Complex.orientation
      Complex.finrank_real_complex Complex.finrank_real_complex hgPre
    have hmapid : Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = Complex.orientation := by
      have hrefl : (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = LinearEquiv.refl ℝ ℂ := by
        ext z; simp
      rw [hrefl, Orientation.map_refl, Equiv.refl_apply]
    rw [hmapid] at hloc
    change (localHomologyMap Z gFun hgPre 2).hom uSrc0 = _ at hloc
    rw [localHomologyMap_def] at hloc
    have hpair_eq : srcIso ≫ gPair =
        TopPair.ofSubsetMap (X := TopCat.of ψC.source) (Y := TopCat.of ℂ)
          (B := ({⟨x, hxC⟩} : Set ψC.source)ᶜ) (B' := ({0} : Set ℂ)ᶜ)
          (TopCat.ofHom gFun)
          ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hgPre)) := by
      apply TopPair.hom_ext_of_fst
      ext y
      rw [TopPair.ofSubsetMap_fst]
      rfl
    rw [hpair_eq]
    exact hloc
  have hRHS_g :
      relativeHomologyMap ℤ 2 gPair vSrc =
        relativeHomologyMap ℤ 2 (puncturedOneToComplexPair ℂ) (standardComplexLocalClass ℤ 1) := by
    rw [hgPair_fac, relativeHomologyMap_comp, relativeHomologyMap_comp, relativeHomologyMap_comp]
    simp only [LinearMap.comp_apply]
    have hc1 : relativeHomologyMap ℤ 2 chartPair vSrc = vTgt := by
      dsimp only [vSrc]
      rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hchart_inv, relativeHomologyMap_id]
      rfl
    have hc2 : relativeHomologyMap ℤ 2 (neighborhoodPointComplementPairMap ψ.target (ψ x)) vTgt =
        relativeHomologyMap ℤ 2 τ (standardComplexLocalClass ℤ 1) :=
      Function.rightInverse_invFun hExcTgt.2 _
    rw [hc1, hc2]
    congr 1
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv, relativeHomologyMap_id]
    rfl
  rw [hLHS_g, hRHS_g, complexOrientation_localOrientation_eq_neg_standardComplexLocalClass, neg_neg]

end

end HodgeAtoms
