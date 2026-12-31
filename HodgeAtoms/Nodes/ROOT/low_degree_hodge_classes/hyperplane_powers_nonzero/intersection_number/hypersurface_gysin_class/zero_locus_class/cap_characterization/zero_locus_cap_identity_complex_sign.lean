module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
public import HodgeConjecture.Lemmas.LinearAlgebra.ComplexOrientation
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization
import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import Other.AlgebraicTopology.Singular.Cap.Naturality

public section

open CategoryTheory TopologicalSpace Bundle AlgebraicTopology AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The complex fundamental-class sign in dimensions `5` and `4`: for the orientations that
are the standard Pi basis orientation in the pinned real charts, the transported homological
fundamental class is `-cM` in dimension `5` and `+cN` in dimension `4`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.zero_locus_cap_identity_complex_sign"]
theorem zeroLocusCap_complexSign :
    let Phi5 : (Fin 5 → ℂ) ≃L[ℝ] (Fin 10 → ℝ) :=
      ((Complex.piBasisOneI 5).reindex (finCongr (by ring))).equivFunL
    let Phi4 : (Fin 4 → ℂ) ≃L[ℝ] (Fin 8 → ℝ) :=
      ((Complex.piBasisOneI 4).reindex (finCongr (by ring))).equivFunL
    (∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Fin 5 → ℂ) M] [IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω M],
      letI : ChartedSpace (Fin 10 → ℝ) M := Phi5.toHomeomorph.chartedSpaceComp M;
      ∀ (cM : Homology ℤ (TopCat.of M) (2 * 5))
      (hcM : ∀ (x : M) (φ : OpenPartialHomeomorph M (Fin 5 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω M → ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 5)).hom cM =
            chartLocalClass 5 φ x hx)
      (hManM1 : IsManifold 𝓘(ℝ, Fin 10 → ℝ) 1 M)
      (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 10 → ℝ) M (Fin 10))
      (hOM : ∀ x, oSmoothM.orientationAt x = (Pi.basisFun ℝ (Fin 10)).orientation),
      (TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom
          ((Eq.mp
            (congrArg (TauCeti.HomologicalOrientation M (Fin 10 → ℝ))
              (by omega : (10 - 1) + 1 = 10))
            ((oSmoothM.reindex (finCongr (by omega : 10 = (10 - 1) + 1))).toHomologicalOrientation
              ((Module.finrank_fin_fun ℝ).trans (by omega : 10 = (10 - 1) + 1)))).fundamentalClass
            (Module.finrank_fin_fun ℝ)) = -cM) ∧
    (∀ {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
      [ChartedSpace (Fin 4 → ℂ) N] [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω N],
      letI : ChartedSpace (Fin 8 → ℝ) N := Phi4.toHomeomorph.chartedSpaceComp N;
      ∀ (cN : Homology ℤ (TopCat.of N) (2 * 4))
      (hcN : ∀ (x : N) (φ : OpenPartialHomeomorph N (Fin 4 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω N → ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 4)).hom cN =
            chartLocalClass 4 φ x hx)
      (hManN1 : IsManifold 𝓘(ℝ, Fin 8 → ℝ) 1 N)
      (oSmoothN : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 8 → ℝ) N (Fin 8))
      (hOM : ∀ x, oSmoothN.orientationAt x = (Pi.basisFun ℝ (Fin 8)).orientation),
      (TauCeti.uliftIntHomologyIso (TopCat.of N) 8).hom
          ((Eq.mp
            (congrArg (TauCeti.HomologicalOrientation N (Fin 8 → ℝ))
              (by omega : (8 - 1) + 1 = 8))
            ((oSmoothN.reindex (finCongr (by omega : 8 = (8 - 1) + 1))).toHomologicalOrientation
              ((Module.finrank_fin_fun ℝ).trans (by omega : 8 = (8 - 1) + 1)))).fundamentalClass
            (Module.finrank_fin_fun ℝ)) = cN) := by
  intro Phi5 Phi4
  have hchartGen : ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (Ψ : (Fin (m + 1) → ℂ) ≃L[ℝ] F) (hd : Module.finrank ℝ F = (2 * m + 1) + 1)
      (ωF : Orientation ℝ F (Fin ((2 * m + 1) + 1))) (σ : ℤ)
      (hstd : relativeHomologyMap ℤ ((2 * m + 1) + 1)
        (TopPair.isoOfSubset Ψ.symm.toHomeomorph (fun _ => not_congr Ψ.symm.map_eq_zero_iff)).hom
        ((relativeHomologyULiftIntegralIso (pointComplementPair (0 : F)) ((2 * m + 1) + 1)).hom
          ((OpenPartialHomeomorph.refl F).localOrientationOfOrientedChart
            (OpenPartialHomeomorph.mem_refl_source (0 : F)) ωF hd).val) =
          σ • standardComplexLocalClass ℤ (m + 1))
      {M : Type} [TopologicalSpace M] [T1Space M]
      (ψ : OpenPartialHomeomorph M (Fin (m + 1) → ℂ)) {x : M} (hx : x ∈ ψ.source)
      (hxF : x ∈ (ψ.transHomeomorph Ψ.toHomeomorph).source),
      (relativeHomologyULiftIntegralIso (pointComplementPair x) ((2 * m + 1) + 1)).hom
          ((ψ.transHomeomorph Ψ.toHomeomorph).localOrientationOfOrientedChart hxF ωF hd).val =
        σ • chartLocalClass (m + 1) ψ x hx := by
    intro m F _ _ Ψ hd ωF σ hstd M _ _ ψ x hx hxF
    classical
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let φF := ψ.transHomeomorph Ψ.toHomeomorph
    have hsrc_eq : φF.source = ψ.source := by
      simp [φF, OpenPartialHomeomorph.transHomeomorph_source]
    have happ : ∀ z, φF z = Ψ (ψ z) := fun z => rfl
    let gF : C(φF.source, F) :=
      (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F)).comp
        ((⟨fun z : F => z - φF x, by fun_prop⟩ : C(F, F)).comp φF.sourceRestrict)
    have hpre : gF ⁻¹' {0} ⊆ {⟨x, hxF⟩} := by
      rintro ⟨z, hz⟩ h0
      have h0' : φF z - φF x = 0 := by
        simpa [gF, Set.mem_preimage, Set.mem_singleton_iff] using h0
      exact Subtype.ext (φF.injOn hz hxF (sub_eq_zero.mp h0'))
    have hT := φF.localHomologyMap_chart_localOrientationOfOrientedChart hxF
      (ContinuousLinearEquiv.refl ℝ F) ωF hd hd hpre
    have hmapid : ωF.map (Fin ((2 * m + 1) + 1))
        (ContinuousLinearEquiv.refl ℝ F).toLinearEquiv = ωF := by
      have hrefl : (ContinuousLinearEquiv.refl ℝ F).toLinearEquiv = LinearEquiv.refl ℝ F := by
        ext z; simp
      rw [hrefl, Orientation.map_refl]
      rfl
    rw [hmapid] at hT
    erw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl] at hT
    rw [TauCeti.localHomologyMap_def] at hT
    let inclSrc : neighborhoodPointComplementPair ψ.source x ⟶ pointComplementPair x :=
      neighborhoodPointComplementPairMap ψ.source x
    let chartPair : neighborhoodPointComplementPair ψ.source x ⟶
        neighborhoodPointComplementPair ψ.target (ψ x) :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun z => ⟨ψ z.1, ψ.map_source z.2⟩,
          (ψ.continuousOn.comp_continuous continuous_subtypeVal fun z => z.2).subtype_mk _⟩)
        (fun z hz h => hz (ψ.injOn z.2 hx h))
    let invChartPair : neighborhoodPointComplementPair ψ.target (ψ x) ⟶
        neighborhoodPointComplementPair ψ.source x :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun v => ⟨ψ.symm v.1, ψ.map_target v.2⟩,
          (ψ.continuousOn_symm.comp_continuous continuous_subtypeVal fun v => v.2).subtype_mk _⟩)
        (fun v hv h => hv (ψ.symm.injOn v.2 (ψ.map_source hx) (h.trans (ψ.left_inv hx).symm)))
    have hchart_inv : invChartPair ≫ chartPair = 𝟙 _ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext v; exact Subtype.ext (Subtype.ext (ψ.right_inv v.1.2))
      · ext v; exact Subtype.ext (ψ.right_inv v.2)
    have hchart_inv' : chartPair ≫ invChartPair = 𝟙 _ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext z; exact Subtype.ext (Subtype.ext (ψ.left_inv z.1.2))
      · ext z; exact Subtype.ext (ψ.left_inv z.2)
    let τ : puncturedPair ℂ (m + 1) ⟶ pointComplementPair (ψ x) :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun w => w + ψ x, by fun_prop⟩)
        (fun w hw h => hw (by simpa using h))
    let τInv : pointComplementPair (ψ x) ⟶ puncturedPair ℂ (m + 1) :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun w => w - ψ x, by fun_prop⟩)
        (fun w hw h => hw (sub_eq_zero.mp h))
    have hτ_inv : τ ≫ τInv = 𝟙 _ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext w; exact Subtype.ext (add_sub_cancel_right (G := Fin (m + 1) → ℂ) w.1 (ψ x))
      · ext w; exact add_sub_cancel_right (G := Fin (m + 1) → ℂ) w (ψ x)
    have hτ_inv' : τInv ≫ τ = 𝟙 _ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext w; exact Subtype.ext (sub_add_cancel (G := Fin (m + 1) → ℂ) w.1 (ψ x))
      · ext w; exact sub_add_cancel (G := Fin (m + 1) → ℂ) w (ψ x)
    have hExcTgt : Function.Bijective
        (relativeHomologyMap ℤ ((2 * m + 1) + 1)
          (neighborhoodPointComplementPairMap ψ.target (ψ x))) :=
      neighborhood_excision_bijective ψ.target (ψ x) ψ.open_target (ψ.map_source hx) _
    have hgPair_inj : Function.Injective (relativeHomologyMap ℤ ((2 * m + 1) + 1)
        (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ x) ≫ τInv)) := by
      rw [relativeHomologyMap_comp, relativeHomologyMap_comp]
      have h2 : Function.Injective (relativeHomologyMap ℤ ((2 * m + 1) + 1) τInv) := by
        intro a b hab
        have h := congrArg (relativeHomologyMap ℤ ((2 * m + 1) + 1) τ) hab
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv',
          relativeHomologyMap_id] at h
        exact h
      have h3 : Function.Injective (relativeHomologyMap ℤ ((2 * m + 1) + 1) chartPair) := by
        intro a b hab
        have h := congrArg (relativeHomologyMap ℤ ((2 * m + 1) + 1) invChartPair) hab
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp,
          hchart_inv', relativeHomologyMap_id] at h
        exact h
      exact h2.comp (hExcTgt.1.comp h3)
    let srcIso : TopPair.ofSubset ({⟨x, hxF⟩}ᶜ : Set (TopCat.of φF.source)) ⟶
        neighborhoodPointComplementPair ψ.source x :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun z => ⟨z.1, by rw [← hsrc_eq]; exact z.2⟩,
          by fun_prop⟩)
        (fun z hz h => hz (Subtype.ext h))
    let uSrc0 := ((φF.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxF⟩
      ((2 * m + 1) + 1)).symm (φF.localOrientationOfOrientedChart hxF ωF hd)).val
    let uSrc : ((neighborhoodPointComplementPair ψ.source x).singularHomology Z
        ((2 * m + 1) + 1) : ModuleCat.{0} ℤ) :=
      (TopPair.singularHomologyMap srcIso Z ((2 * m + 1) + 1)).hom uSrc0
    have huSrc_exc :
        relativeHomologyMap ℤ ((2 * m + 1) + 1) inclSrc
            ((relativeHomologyULiftIntegralIso (neighborhoodPointComplementPair ψ.source x)
              ((2 * m + 1) + 1)).hom uSrc) =
          (relativeHomologyULiftIntegralIso (pointComplementPair x) ((2 * m + 1) + 1)).hom
            (φF.localOrientationOfOrientedChart hxF ωF hd).val := by
      rw [← relativeHomologyULiftIntegralIso_naturality inclSrc uSrc]
      congr 1
      dsimp only [uSrc]
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
      have hmap_eq : TopPair.singularHomologyMap (srcIso ≫ inclSrc) Z ((2 * m + 1) + 1) =
          (localHomologyIsoOfIsOpenEmbedding Z φF.open_source.isOpenEmbedding_subtypeVal
            ⟨x, hxF⟩ ((2 * m + 1) + 1)).hom := by
        rw [localHomologyIsoOfIsOpenEmbedding_hom, TauCeti.localHomologyMap_def]
        congr 1
        apply TopPair.hom_ext_of_fst
        ext z
        rw [TopPair.ofSubsetMap_fst_apply]
        rfl
      rw [hmap_eq]
      have h1 := ConcreteCategory.congr_hom
        (localHomologyIsoOfIsOpenEmbedding Z φF.open_source.isOpenEmbedding_subtypeVal
          ⟨x, hxF⟩ ((2 * m + 1) + 1)).inv_hom_id (φF.localOrientationOfOrientedChart hxF ωF hd).val
      have hu : uSrc0 = (localHomologyIsoOfIsOpenEmbedding Z
          φF.open_source.isOpenEmbedding_subtypeVal ⟨x, hxF⟩ ((2 * m + 1) + 1)).inv.hom
          (φF.localOrientationOfOrientedChart hxF ωF hd).val := by
        simp [uSrc0]
        exact rfl
      rw [hu]
      exact h1
    let vTgt := Function.invFun
      (relativeHomologyMap ℤ ((2 * m + 1) + 1)
        (neighborhoodPointComplementPairMap ψ.target (ψ x)))
      (relativeHomologyMap ℤ ((2 * m + 1) + 1) τ (standardComplexLocalClass ℤ (m + 1)))
    let vSrc := relativeHomologyMap ℤ ((2 * m + 1) + 1) invChartPair vTgt
    have hvSrc_exc : relativeHomologyMap ℤ ((2 * m + 1) + 1) inclSrc vSrc =
        chartLocalClass (m + 1) ψ x hx := by
      have hcomp : invChartPair ≫ inclSrc = chartTargetInverseAtSourcePairMap (m + 1) ψ x := by
        ext t <;> rfl
      rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hcomp]
      rfl
    have hRHS : relativeHomologyMap ℤ ((2 * m + 1) + 1)
        (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ x) ≫ τInv) vSrc =
          standardComplexLocalClass ℤ (m + 1) := by
      rw [relativeHomologyMap_comp, relativeHomologyMap_comp]
      simp only [LinearMap.comp_apply]
      have hc1 : relativeHomologyMap ℤ ((2 * m + 1) + 1) chartPair vSrc = vTgt := by
        dsimp only [vSrc]
        rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hchart_inv,
          relativeHomologyMap_id]
        rfl
      have hc2 : relativeHomologyMap ℤ ((2 * m + 1) + 1)
            (neighborhoodPointComplementPairMap ψ.target (ψ x)) vTgt =
            relativeHomologyMap ℤ ((2 * m + 1) + 1) τ (standardComplexLocalClass ℤ (m + 1)) :=
        Function.rightInverse_invFun hExcTgt.2 _
      rw [hc1, hc2, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv,
        relativeHomologyMap_id]
      rfl
    let pairIso : pointComplementPair (0 : F) ≅ puncturedPair ℂ (m + 1) :=
      TopPair.isoOfSubset Ψ.symm.toHomeomorph (fun _ => not_congr Ψ.symm.map_eq_zero_iff)
    have hpair_eq : srcIso ≫ chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ x) ≫ τInv =
        TopPair.ofSubsetMap (X := TopCat.of φF.source) (Y := TopCat.of F)
            (B := ({⟨x, hxF⟩} : Set φF.source)ᶜ) (B' := ({0} : Set F)ᶜ)
            (TopCat.ofHom gF)
            ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hpre)) ≫
          pairIso.hom := by
      apply TopPair.hom_ext_of_fst
      ext z
      have t1 : (TopPair.Hom.fst (TopPair.ofSubsetMap (X := TopCat.of φF.source) (Y := TopCat.of F)
            (B := ({⟨x, hxF⟩} : Set φF.source)ᶜ) (B' := ({0} : Set F)ᶜ)
            (TopCat.ofHom gF)
            ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hpre)) ≫
          pairIso.hom)) z = Ψ.symm.toHomeomorph (gF z) := by
        rw [TopPair.Hom.fst_comp, TopCat.comp_app, TopPair.ofSubsetMap_fst_apply]
        rfl
      have t2 : gF z = (ContinuousLinearEquiv.refl ℝ F) (φF.sourceRestrict z - φF x) := rfl
      have t3 : Ψ.symm.toHomeomorph (gF z) = Ψ.symm (gF z) := rfl
      rw [t1, t3, t2]
      change (ψ z.1 - ψ x : Fin (m + 1) → ℂ) = _
      erw [OpenPartialHomeomorph.sourceRestrict_apply]
      rw [ContinuousLinearEquiv.refl_apply, happ, happ, map_sub,
        ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hLHS : relativeHomologyMap ℤ ((2 * m + 1) + 1)
        (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ x) ≫ τInv)
          ((relativeHomologyULiftIntegralIso (neighborhoodPointComplementPair ψ.source x)
            ((2 * m + 1) + 1)).hom uSrc) =
          σ • standardComplexLocalClass ℤ (m + 1) := by
      rw [← relativeHomologyULiftIntegralIso_naturality _ uSrc]
      have key := congrArg (fun f => (TopPair.singularHomologyMap f Z ((2 * m + 1) + 1)).hom
        uSrc0) hpair_eq
      simp only [TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
        at key ⊢
      dsimp only [uSrc]
      rw [key]
      erw [hT]
      rw [relativeHomologyULiftIntegralIso_naturality]
      exact hstd
    refine huSrc_exc.symm.trans ?_
    rw [← hvSrc_exc]
    have hsmul : σ • relativeHomologyMap ℤ ((2 * m + 1) + 1) inclSrc vSrc =
        relativeHomologyMap ℤ ((2 * m + 1) + 1) inclSrc (σ • vSrc) :=
      (map_zsmul _ _ _).symm
    rw [hsmul]
    congr 1
    apply hgPair_inj
    have hsmul2 : relativeHomologyMap ℤ ((2 * m + 1) + 1)
          (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ x) ≫ τInv) (σ • vSrc) =
        σ • relativeHomologyMap ℤ ((2 * m + 1) + 1)
          (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ x) ≫ τInv) vSrc :=
      map_zsmul _ _ _
    rw [hsmul2, hLHS, hRHS]
  -- Chart congruence that avoids rewriting under sealed `chartedSpaceComp` membership.
  have hlocCongr :
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {M : Type} [TopologicalSpace M] [T1Space M]
        (e e' : OpenPartialHomeomorph M E), e = e' →
        ∀ {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source)
          {n : ℕ} (oE : Orientation ℝ E (Fin (n + 1))) (hd : Module.finrank ℝ E = n + 1),
        e.localOrientationOfOrientedChart hx oE hd =
          e'.localOrientationOfOrientedChart hx' oE hd := by
    intro E _ _ M _ _ e e' heq x hx hx' n oE hd
    cases heq
    rfl
  refine ⟨fun {M} _ _ _ _ _ cM hcM hManM1 oSmoothM hOM => ?_, ?_⟩
  let : ChartedSpace (Fin 10 → ℝ) M := Phi5.toHomeomorph.chartedSpaceComp M
  let Ψ5 : (Fin 5 → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 10) :=
    Phi5.trans (EuclideanSpace.equiv (Fin 10) ℝ).symm
  have hd5 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 10)) = (2 * 4 + 1) + 1 := by
    simp
  have hν5 : (Pi.basisFun ℝ (Fin 10)).orientation.map (Fin ((2 * 4 + 1) + 1))
      (EuclideanSpace.equiv (Fin 10) ℝ).symm.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 10) ℝ).toBasis.orientation := by
    rw [← Module.Basis.orientation_map]
    congr 1
  have hPhi5 : Phi5 = Complex.piCoordCLE 5 := by
    ext z i
    have hEi : (finCongr (show 5 * 2 = 10 by ring)).symm i = i := by
      apply Fin.ext
      rw [finCongr_symm]
      simp
    show (Complex.piBasisOneI 5).repr z ((finCongr (show 5 * 2 = 10 by ring)).symm i) =
      (Complex.piBasisOneI 5).repr z i
    rw [hEi]
  have hbridge : relativeHomologyMap ℤ 10 (standardComplexRealPairIso 5).inv
      (standardLocalClass ℤ 10) = standardComplexLocalClass ℤ 5 := by
    -- `standardComplexLocalClass` is the cast of the pair-iso transport of the real class;
    -- at p=5 the degrees 5*2 and 2*5 both reduce to 10, so the cast is rfl.
    dsimp only [standardComplexLocalClass, standardComplexRealRelativeHomologyIso]
    rfl
  have hstd5 : relativeHomologyMap ℤ ((2 * 4 + 1) + 1)
      (TopPair.isoOfSubset Ψ5.symm.toHomeomorph (fun _ => not_congr Ψ5.symm.map_eq_zero_iff)).hom
      ((relativeHomologyULiftIntegralIso
        (pointComplementPair (0 : EuclideanSpace ℝ (Fin 10))) ((2 * 4 + 1) + 1)).hom
        ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 10))).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℝ (Fin 10)))
          (EuclideanSpace.basisFun (Fin 10) ℝ).toBasis.orientation hd5).val) =
      (-1 : ℤ) • standardComplexLocalClass ℤ 5 := by
    have hdecomp : (TopPair.isoOfSubset Ψ5.symm.toHomeomorph
          (fun _ => not_congr Ψ5.symm.map_eq_zero_iff)).hom =
        ((TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 10) ℝ).toHomeomorph
          (fun _ => not_congr (EuclideanSpace.equiv (Fin 10) ℝ).map_eq_zero_iff)) :
          pointComplementPair (0 : EuclideanSpace ℝ (Fin 10)) ≅ puncturedPair ℝ 10).hom ≫
          (standardComplexRealPairIso 5).inv := by
      apply TopPair.hom_ext_of_fst
      ext z
      show Ψ5.symm z = (Complex.piCoordCLE 5).symm ((EuclideanSpace.equiv (Fin 10) ℝ) z)
      have h1 : Ψ5.symm z = Phi5.symm ((EuclideanSpace.equiv (Fin 10) ℝ) z) := rfl
      rw [h1, hPhi5]
    rw [hdecomp, AlgebraicTopology.Singular.relativeHomologyMap_comp]
    simp only [LinearMap.comp_apply]
    have hreal' : relativeHomologyMap ℤ ((2 * 4 + 1) + 1)
        (TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 10) ℝ).toHomeomorph
          (fun _ => not_congr (EuclideanSpace.equiv (Fin 10) ℝ).map_eq_zero_iff)).hom
        ((relativeHomologyULiftIntegralIso
          (pointComplementPair (0 : EuclideanSpace ℝ (Fin 10))) ((2 * 4 + 1) + 1)).hom
          ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 10))).localOrientationOfOrientedChart
            (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℝ (Fin 10)))
            (EuclideanSpace.basisFun (Fin 10) ℝ).toBasis.orientation hd5).val) =
        (-1 : ℤ) • standardLocalClass ℤ 10 := by
      have hreal := projectiveFundamentalClassComparisonRealModelNormalization 9
      have hpow : ((-1 : ℤ) ^ (9 * (9 + 1) / 2)) = -1 := by decide
      rw [hpow] at hreal
      exact hreal
    rw [hreal', map_zsmul, hbridge]
  set oM : TauCeti.HomologicalOrientation M (Fin 10 → ℝ) 10 :=
    Eq.mp (congrArg (TauCeti.HomologicalOrientation M (Fin 10 → ℝ)) (by omega : (10 - 1) + 1 = 10))
      ((oSmoothM.reindex (finCongr (by omega : 10 = (10 - 1) + 1))).toHomologicalOrientation
        ((Module.finrank_fin_fun ℝ).trans (by omega : 10 = (10 - 1) + 1))) with hoM
  have hloc : ∀ x : M, (relativeHomologyULiftIntegralIso (pointComplementPair x) 10).hom
      (oM x).val =
      (-1 : ℤ) • chartLocalClass 5 (chartAt (Fin 5 → ℂ) x) x (mem_chart_source _ x) := by
    intro x
    have he10 : finCongr (show 10 = (10 - 1) + 1 by omega) = Equiv.refl (Fin 10) := by
      ext i; rfl
    have hω : (oSmoothM.reindex (finCongr (show 10 = (10 - 1) + 1 by omega))).orientationAt x =
        (Pi.basisFun ℝ (Fin 10)).orientation := by
      rw [TauCeti.Manifold.Orientation.orientationAt_reindex, hOM x, he10,
        Orientation.reindex_refl]
      exact rfl
    have hloc0 := TauCeti.localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
      (oSmoothM.reindex (finCongr (show 10 = (10 - 1) + 1 by omega)))
      ((Module.finrank_fin_fun ℝ).trans (show 10 = (10 - 1) + 1 by omega)) x hω
      (EuclideanSpace.equiv (Fin 10) ℝ).symm (by simp)
    have hxF : x ∈ ((chartAt (Fin 5 → ℂ) x).transHomeomorph Ψ5.toHomeomorph).source :=
      (OpenPartialHomeomorph.transHomeomorph_source (chartAt (Fin 5 → ℂ) x) Ψ5.toHomeomorph).symm ▸
        mem_chart_source (Fin 5 → ℂ) x
    have hxR : x ∈ ((chartAt (Fin 10 → ℝ) x).transHomeomorph
        ((𝓘(ℝ, Fin 10 → ℝ)).toHomeomorph.trans
          (EuclideanSpace.equiv (Fin 10) ℝ).symm.toHomeomorph)).source :=
      (OpenPartialHomeomorph.transHomeomorph_source (chartAt (Fin 10 → ℝ) x)
        ((𝓘(ℝ, Fin 10 → ℝ)).toHomeomorph.trans
          (EuclideanSpace.equiv (Fin 10) ℝ).symm.toHomeomorph)).symm ▸
        mem_chart_source (Fin 10 → ℝ) x
    have heqCharts :
        (chartAt (Fin 10 → ℝ) x).transHomeomorph
            ((𝓘(ℝ, Fin 10 → ℝ)).toHomeomorph.trans
              (EuclideanSpace.equiv (Fin 10) ℝ).symm.toHomeomorph) =
          (chartAt (Fin 5 → ℂ) x).transHomeomorph Ψ5.toHomeomorph := by
      have hAPI := Homeomorph.chartAt_chartedSpaceComp Phi5.toHomeomorph x
      have hI : (𝓘(ℝ, Fin 10 → ℝ)).toHomeomorph = Homeomorph.refl (Fin 10 → ℝ) := rfl
      have hrefl (f : (Fin 10 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 10)) :
          (Homeomorph.refl (Fin 10 → ℝ)).trans f = f := by
        ext y; rfl
      have hHomeo : Phi5.toHomeomorph.trans
          (EuclideanSpace.equiv (Fin 10) ℝ).symm.toHomeomorph = Ψ5.toHomeomorph := by
        ext z <;> rfl
      rw [hAPI, hI, hrefl, OpenPartialHomeomorph.trans_transHomeomorph,
        OpenPartialHomeomorph.transHomeomorph_eq_trans, ← Homeomorph.trans_toOpenPartialHomeomorph,
        hHomeo, ← OpenPartialHomeomorph.transHomeomorph_eq_trans]
    have step1 : oM x =
        TauCeti.localOrientationOfManifoldOrientation
          (oSmoothM.reindex (finCongr (show 10 = (10 - 1) + 1 by omega)))
          ((Module.finrank_fin_fun ℝ).trans (show 10 = (10 - 1) + 1 by omega)) x := by
      rw [hoM]
      exact TauCeti.Manifold.Orientation.toHomologicalOrientation_apply _ _ _
    rw [step1, hloc0, hν5]
    have hlocChart := hlocCongr _ _ heqCharts hxR hxF
      (EuclideanSpace.basisFun (Fin 10) ℝ).toBasis.orientation hd5
    rw [hlocChart]
    exact hchartGen 4 Ψ5 hd5 (EuclideanSpace.basisFun (Fin 10) ℝ).toBasis.orientation (-1)
      hstd5 (chartAt (Fin 5 → ℂ) x) (mem_chart_source _ x) hxF
  have h1 : ∀ x : M, TauCeti.singularHomologyToLocalHomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) x 10
      ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM)) = (oM x).val := by
    intro x
    apply (relativeHomologyULiftIntegralIso (pointComplementPair x) 10).toLinearEquiv.injective
    show (relativeHomologyULiftIntegralIso (pointComplementPair x) 10).hom
        (TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x 10
          ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM))) =
      (relativeHomologyULiftIntegralIso (pointComplementPair x) 10).hom (oM x).val
    have hcancel : (TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM)) = -cM :=
      CategoryTheory.Iso.inv_hom_id_apply _ _
    have hproj2 : (relativeHomologyProjection ℤ (pointComplementPair x) 10).hom (-cM) =
        (relativeHomologyULiftIntegralIso (pointComplementPair x) 10).hom
          ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 10
            ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM))) := by
      calc (relativeHomologyProjection ℤ (pointComplementPair x) 10).hom (-cM)
          = (relativeHomologyProjection ℤ (pointComplementPair x) 10).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom
              ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM))) := by
            congr 1
            exact hcancel.symm
        _ = ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom ≫
            (relativeHomologyProjection ℤ (pointComplementPair x) 10))
            ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM)) :=
          (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
        _ = ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 10 ≫
            (relativeHomologyULiftIntegralIso (pointComplementPair x) 10).hom)
            ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM)) :=
          ConcreteCategory.congr_hom (proper_degree_integral_projection (pointComplementPair x) 10) _
        _ = (relativeHomologyULiftIntegralIso (pointComplementPair x) 10).hom
            ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 10
              ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM))) :=
          CategoryTheory.ConcreteCategory.comp_apply _ _ _
    rw [TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ]
    refine hproj2.symm.trans ?_
    have hneg : (relativeHomologyProjection ℤ (pointComplementPair x) 10).hom (-cM) =
        -((relativeHomologyProjection ℤ (pointComplementPair x) 10).hom cM) :=
      map_neg _ _
    rw [hneg,
      hcM x (chartAt (Fin 5 → ℂ) x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x),
      hloc x]
    simp
  have h2 := oM.eq_fundamentalClass (Module.finrank_fin_fun ℝ) h1
  have hcancel' : (TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom
      ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).inv (-cM)) = -cM :=
    CategoryTheory.Iso.inv_hom_id_apply _ _
  -- Goal: iso.hom (fundamentalClass) = -cM. From h1 uniqueness, fundamentalClass = iso.inv (-cM).
  refine (congrArg (TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom h2.symm).trans hcancel'
  -- Dim-4 conjunct: eps4 = +1 via RealModelNormalization at n=7.
  intro N _ _ _ _ _ cN hcN hManN1 oSmoothN hON
  let : ChartedSpace (Fin 8 → ℝ) N := Phi4.toHomeomorph.chartedSpaceComp N
  let Ψ4 : (Fin 4 → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    Phi4.trans (EuclideanSpace.equiv (Fin 8) ℝ).symm
  have hd4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = (2 * 3 + 1) + 1 := by
    simp
  have hν4 : (Pi.basisFun ℝ (Fin 8)).orientation.map (Fin ((2 * 3 + 1) + 1))
      (EuclideanSpace.equiv (Fin 8) ℝ).symm.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation := by
    rw [← Module.Basis.orientation_map]
    congr 1
  have hPhi4 : Phi4 = Complex.piCoordCLE 4 := by
    ext z i
    have hEi : (finCongr (show 4 * 2 = 8 by ring)).symm i = i := by
      apply Fin.ext
      rw [finCongr_symm]
      simp
    show (Complex.piBasisOneI 4).repr z ((finCongr (show 4 * 2 = 8 by ring)).symm i) =
      (Complex.piBasisOneI 4).repr z i
    rw [hEi]
  have hbridge4 : relativeHomologyMap ℤ 8 (standardComplexRealPairIso 4).inv
      (standardLocalClass ℤ 8) = standardComplexLocalClass ℤ 4 := by
    dsimp only [standardComplexLocalClass, standardComplexRealRelativeHomologyIso]
    rfl
  have hstd4 : relativeHomologyMap ℤ ((2 * 3 + 1) + 1)
      (TopPair.isoOfSubset Ψ4.symm.toHomeomorph (fun _ => not_congr Ψ4.symm.map_eq_zero_iff)).hom
      ((relativeHomologyULiftIntegralIso
        (pointComplementPair (0 : EuclideanSpace ℝ (Fin 8))) ((2 * 3 + 1) + 1)).hom
        ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 8))).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℝ (Fin 8)))
          (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation hd4).val) =
      (1 : ℤ) • standardComplexLocalClass ℤ 4 := by
    have hdecomp : (TopPair.isoOfSubset Ψ4.symm.toHomeomorph
          (fun _ => not_congr Ψ4.symm.map_eq_zero_iff)).hom =
        ((TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 8) ℝ).toHomeomorph
          (fun _ => not_congr (EuclideanSpace.equiv (Fin 8) ℝ).map_eq_zero_iff)) :
          pointComplementPair (0 : EuclideanSpace ℝ (Fin 8)) ≅ puncturedPair ℝ 8).hom ≫
          (standardComplexRealPairIso 4).inv := by
      apply TopPair.hom_ext_of_fst
      ext z
      show Ψ4.symm z = (Complex.piCoordCLE 4).symm ((EuclideanSpace.equiv (Fin 8) ℝ) z)
      have h1 : Ψ4.symm z = Phi4.symm ((EuclideanSpace.equiv (Fin 8) ℝ) z) := rfl
      rw [h1, hPhi4]
    rw [hdecomp, AlgebraicTopology.Singular.relativeHomologyMap_comp]
    simp only [LinearMap.comp_apply]
    have hreal' : relativeHomologyMap ℤ ((2 * 3 + 1) + 1)
        (TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 8) ℝ).toHomeomorph
          (fun _ => not_congr (EuclideanSpace.equiv (Fin 8) ℝ).map_eq_zero_iff)).hom
        ((relativeHomologyULiftIntegralIso
          (pointComplementPair (0 : EuclideanSpace ℝ (Fin 8))) ((2 * 3 + 1) + 1)).hom
          ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 8))).localOrientationOfOrientedChart
            (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℝ (Fin 8)))
            (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation hd4).val) =
        (1 : ℤ) • standardLocalClass ℤ 8 := by
      have hreal := projectiveFundamentalClassComparisonRealModelNormalization 7
      have hpow : ((-1 : ℤ) ^ (7 * (7 + 1) / 2)) = 1 := by decide
      rw [hpow] at hreal
      simpa using hreal
    rw [hreal', map_zsmul, hbridge4]
  set oN : TauCeti.HomologicalOrientation N (Fin 8 → ℝ) 8 :=
    Eq.mp (congrArg (TauCeti.HomologicalOrientation N (Fin 8 → ℝ)) (by omega : (8 - 1) + 1 = 8))
      ((oSmoothN.reindex (finCongr (by omega : 8 = (8 - 1) + 1))).toHomologicalOrientation
        ((Module.finrank_fin_fun ℝ).trans (by omega : 8 = (8 - 1) + 1))) with hoN
  have hloc : ∀ x : N, (relativeHomologyULiftIntegralIso (pointComplementPair x) 8).hom
      (oN x).val =
      (1 : ℤ) • chartLocalClass 4 (chartAt (Fin 4 → ℂ) x) x (mem_chart_source _ x) := by
    intro x
    have he8 : finCongr (show 8 = (8 - 1) + 1 by omega) = Equiv.refl (Fin 8) := by
      ext i; rfl
    have hω : (oSmoothN.reindex (finCongr (show 8 = (8 - 1) + 1 by omega))).orientationAt x =
        (Pi.basisFun ℝ (Fin 8)).orientation := by
      rw [TauCeti.Manifold.Orientation.orientationAt_reindex, hON x, he8,
        Orientation.reindex_refl]
      exact rfl
    have hloc0 := TauCeti.localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
      (oSmoothN.reindex (finCongr (show 8 = (8 - 1) + 1 by omega)))
      ((Module.finrank_fin_fun ℝ).trans (show 8 = (8 - 1) + 1 by omega)) x hω
      (EuclideanSpace.equiv (Fin 8) ℝ).symm (by simp)
    have hxF : x ∈ ((chartAt (Fin 4 → ℂ) x).transHomeomorph Ψ4.toHomeomorph).source :=
      (OpenPartialHomeomorph.transHomeomorph_source (chartAt (Fin 4 → ℂ) x) Ψ4.toHomeomorph).symm ▸
        mem_chart_source (Fin 4 → ℂ) x
    have hxR : x ∈ ((chartAt (Fin 8 → ℝ) x).transHomeomorph
        ((𝓘(ℝ, Fin 8 → ℝ)).toHomeomorph.trans
          (EuclideanSpace.equiv (Fin 8) ℝ).symm.toHomeomorph)).source :=
      (OpenPartialHomeomorph.transHomeomorph_source (chartAt (Fin 8 → ℝ) x)
        ((𝓘(ℝ, Fin 8 → ℝ)).toHomeomorph.trans
          (EuclideanSpace.equiv (Fin 8) ℝ).symm.toHomeomorph)).symm ▸
        mem_chart_source (Fin 8 → ℝ) x
    have heqCharts :
        (chartAt (Fin 8 → ℝ) x).transHomeomorph
            ((𝓘(ℝ, Fin 8 → ℝ)).toHomeomorph.trans
              (EuclideanSpace.equiv (Fin 8) ℝ).symm.toHomeomorph) =
          (chartAt (Fin 4 → ℂ) x).transHomeomorph Ψ4.toHomeomorph := by
      have hAPI := Homeomorph.chartAt_chartedSpaceComp Phi4.toHomeomorph x
      have hI : (𝓘(ℝ, Fin 8 → ℝ)).toHomeomorph = Homeomorph.refl (Fin 8 → ℝ) := rfl
      have hrefl (f : (Fin 8 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 8)) :
          (Homeomorph.refl (Fin 8 → ℝ)).trans f = f := by
        ext y; rfl
      have hHomeo : Phi4.toHomeomorph.trans
          (EuclideanSpace.equiv (Fin 8) ℝ).symm.toHomeomorph = Ψ4.toHomeomorph := by
        ext z <;> rfl
      rw [hAPI, hI, hrefl, OpenPartialHomeomorph.trans_transHomeomorph,
        OpenPartialHomeomorph.transHomeomorph_eq_trans, ← Homeomorph.trans_toOpenPartialHomeomorph,
        hHomeo, ← OpenPartialHomeomorph.transHomeomorph_eq_trans]
    have step1 : oN x =
        TauCeti.localOrientationOfManifoldOrientation
          (oSmoothN.reindex (finCongr (show 8 = (8 - 1) + 1 by omega)))
          ((Module.finrank_fin_fun ℝ).trans (show 8 = (8 - 1) + 1 by omega)) x := by
      rw [hoN]
      exact TauCeti.Manifold.Orientation.toHomologicalOrientation_apply _ _ _
    rw [step1, hloc0, hν4]
    have hlocChart := hlocCongr _ _ heqCharts hxR hxF
      (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation hd4
    rw [hlocChart]
    exact hchartGen 3 Ψ4 hd4 (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation 1
      hstd4 (chartAt (Fin 4 → ℂ) x) (mem_chart_source _ x) hxF
  have h1 : ∀ x : N, TauCeti.singularHomologyToLocalHomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) x 8
      ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN) = (oN x).val := by
    intro x
    apply (relativeHomologyULiftIntegralIso (pointComplementPair x) 8).toLinearEquiv.injective
    show (relativeHomologyULiftIntegralIso (pointComplementPair x) 8).hom
        (TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x 8
          ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN)) =
      (relativeHomologyULiftIntegralIso (pointComplementPair x) 8).hom (oN x).val
    have hcancel : (TauCeti.uliftIntHomologyIso (TopCat.of N) 8).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN) = cN :=
      CategoryTheory.Iso.inv_hom_id_apply _ _
    have hproj2 : (relativeHomologyProjection ℤ (pointComplementPair x) 8).hom cN =
        (relativeHomologyULiftIntegralIso (pointComplementPair x) 8).hom
          ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 8
            ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN)) := by
      calc (relativeHomologyProjection ℤ (pointComplementPair x) 8).hom cN
          = (relativeHomologyProjection ℤ (pointComplementPair x) 8).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).hom
              ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN)) := by
            congr 1
            exact hcancel.symm
        _ = ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).hom ≫
            (relativeHomologyProjection ℤ (pointComplementPair x) 8))
            ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN) :=
          (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
        _ = ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 8 ≫
            (relativeHomologyULiftIntegralIso (pointComplementPair x) 8).hom)
            ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN) :=
          ConcreteCategory.congr_hom (proper_degree_integral_projection (pointComplementPair x) 8) _
        _ = (relativeHomologyULiftIntegralIso (pointComplementPair x) 8).hom
            ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) 8
              ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN)) :=
          CategoryTheory.ConcreteCategory.comp_apply _ _ _
    rw [TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ]
    refine hproj2.symm.trans ?_
    rw [hcN x (chartAt (Fin 4 → ℂ) x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x),
      hloc x]
    simp
  have h2 := oN.eq_fundamentalClass (Module.finrank_fin_fun ℝ) h1
  have hcancel' : (TauCeti.uliftIntHomologyIso (TopCat.of N) 8).hom
      ((TauCeti.uliftIntHomologyIso (TopCat.of N) 8).inv cN) = cN :=
    CategoryTheory.Iso.inv_hom_id_apply _ _
  refine (congrArg (TauCeti.uliftIntHomologyIso (TopCat.of N) 8).hom h2.symm).trans hcancel'

end HodgeAtoms
