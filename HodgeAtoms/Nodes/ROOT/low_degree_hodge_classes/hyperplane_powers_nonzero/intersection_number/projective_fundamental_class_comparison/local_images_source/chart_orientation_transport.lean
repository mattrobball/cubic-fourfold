module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart

public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- Assuming the Tau Ceti local orientation of the standard complex model `ℂ⁵` is the negative of
the normalized standard complex local class, the canonical affine chart on complex projective
space reads the Tau Ceti local orientation of the complex manifold orientation as the negative
of its chart local class. -/
@[blueprint "projective_fundamental_class_comparison_chart_orientation_transport"]
theorem projectiveFundamentalClassComparisonChartOrientationTransport
    (hstd :
      let E := EuclideanSpace ℂ (Fin 5)
      let e := EuclideanSpace.equiv (Fin 5) ℂ
      letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
      let hdimC : Module.finrank ℝ E = 10 := by
        rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
      let o := complexOrientation E
      let o' := Orientation.reindex ℝ E (finCongr (by
        rw [finrank_euclideanSpace_fin] :
          2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 5)) = 10)) o
      let pairIso : pointComplementPair (0 : E) ≅ puncturedPair ℂ 5 :=
        TopPair.isoOfSubset e.toHomeomorph (fun _ => not_congr e.map_eq_zero_iff)
      relativeHomologyMap ℤ 10 pairIso.hom
        ((relativeHomologyULiftIntegralIso (pointComplementPair (0 : E)) 10).hom
          ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
            (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : E))
            (n := 9) o' hdimC).val) =
        - standardComplexLocalClass ℤ 5) :
    let M := Projectivization ℂ (Fin 6 → ℂ)
    letI : ChartedSpace (Fin 5 → ℂ) M := Projectivization.instChartedSpace
    letI : T2Space M := Projectivization.instT2Space
    letI : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω M := Projectivization.instIsManifold ω
    let Φ := (EuclideanSpace.equiv (Fin (4 + 1)) ℂ).symm.toDiffeomorph
    letI : ChartedSpace (EuclideanSpace ℂ (Fin (4 + 1))) M :=
      Φ.toHomeomorph.chartedSpaceComp M
    let hComplex : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (4 + 1))) 1 M :=
      (Φ.isManifold_chartedSpaceComp M).of_le (by simp)
    letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin (4 + 1))) :=
      InnerProductSpace.complexToReal
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin (4 + 1))) 1 M :=
      hComplex.restrictScalars ℝ
    let o := complexManifoldOrientation (EuclideanSpace ℂ (Fin (4 + 1))) M
    let hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin (4 + 1))) = (2 * 4 + 1) + 1 := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    let o' := o.reindex (finCongr (by
      rw [finrank_euclideanSpace_fin] :
        2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin (4 + 1))) = (2 * 4 + 1) + 1))
    ∀ y : M,
      (relativeHomologyULiftIntegralIso (pointComplementPair y) 10).hom
        ((chartAt (EuclideanSpace ℂ (Fin (4 + 1))) y).localOrientationOfOrientedChart
          (mem_chart_source _ y) (o'.orientationAt y) hdim).val =
        -chartLocalClass 5 (chartAt (Fin 5 → ℂ) y) y
          (mem_chart_source (Fin 5 → ℂ) y) := by
  intro M Φ hComplex o hdim o' y
  classical
  dsimp only at hstd
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let E := EuclideanSpace ℂ (Fin (4 + 1))
  let _ : ChartedSpace (Fin 5 → ℂ) M := Projectivization.instChartedSpace
  let _ : T2Space M := Projectivization.instT2Space
  let _ : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω M := Projectivization.instIsManifold ω
  let _ : ChartedSpace E M := Φ.toHomeomorph.chartedSpaceComp M
  let _ : IsManifold 𝓘(ℂ, E) 1 M := hComplex
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let _ : IsManifold 𝓘(ℝ, E) 1 M := hComplex.restrictScalars ℝ
  let ψ := chartAt (Fin 5 → ℂ) y
  let φE := chartAt E y
  have hx : y ∈ ψ.source := mem_chart_source _ y
  have hyE : y ∈ φE.source := mem_chart_source _ y
  have hchart : φE = ψ ≫ₕ Φ.toHomeomorph.toOpenPartialHomeomorph :=
    Homeomorph.chartAt_chartedSpaceComp _ y
  have hsrc_eq : φE.source = ψ.source := by rw [hchart]; simp
  have happ : ∀ z, φE z = (EuclideanSpace.equiv (Fin 5) ℂ).symm (ψ z) := fun z => by
    rw [hchart]; rfl
  -- The Tau Ceti side: the chart, centred at `y`, carries the local orientation to the model one.
  let ν := o'.orientationAt y
  have hν : ν = Orientation.reindex ℝ E (finCongr (by
      rw [finrank_euclideanSpace_fin] : 2 * Module.finrank ℂ E = (2 * 4 + 1) + 1))
      (complexOrientation E) := by
    simp only [ν, o', Manifold.Orientation.orientationAt_reindex, o,
      orientationAt_complexManifoldOrientation_eq_complexOrientation]
    rfl
  let gE : C(φE.source, E) :=
    (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)).comp
      ((⟨fun z : E => z - φE y, by fun_prop⟩ : C(E, E)).comp φE.sourceRestrict)
  have hpre : gE ⁻¹' {0} ⊆ {⟨y, hyE⟩} := by
    rintro ⟨z, hz⟩ h0
    have h0' : φE z - φE y = 0 := by
      simpa [gE, Set.mem_preimage, Set.mem_singleton_iff] using h0
    exact Subtype.ext (φE.injOn hz hyE (sub_eq_zero.mp h0'))
  have hT := φE.localHomologyMap_chart_localOrientationOfOrientedChart hyE
    (ContinuousLinearEquiv.refl ℝ E) ν hdim hdim hpre
  have hmapid : ν.map (Fin ((2 * 4 + 1) + 1))
      (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv = ν := by
    have hrefl : (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv = LinearEquiv.refl ℝ E := by
      ext z; simp
    rw [hrefl, Orientation.map_refl]
    rfl
  rw [hmapid] at hT
  erw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl] at hT
  rw [localHomologyMap_def] at hT
  -- The chart-local-class side, read on the source of `ψ`.
  let inclSrc : neighborhoodPointComplementPair ψ.source y ⟶ pointComplementPair y :=
    neighborhoodPointComplementPairMap ψ.source y
  let chartPair : neighborhoodPointComplementPair ψ.source y ⟶
      neighborhoodPointComplementPair ψ.target (ψ y) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun z => ⟨ψ z.1, ψ.map_source z.2⟩,
        (ψ.continuousOn.comp_continuous continuous_subtypeVal fun z => z.2).subtype_mk _⟩)
      (fun z hz h => hz (ψ.injOn z.2 hx h))
  let invChartPair : neighborhoodPointComplementPair ψ.target (ψ y) ⟶
      neighborhoodPointComplementPair ψ.source y :=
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
    · ext z; exact Subtype.ext (Subtype.ext (ψ.left_inv z.1.2))
    · ext z; exact Subtype.ext (ψ.left_inv z.2)
  let τ : puncturedPair ℂ 5 ⟶ pointComplementPair (ψ y) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w + ψ y, by fun_prop⟩)
      (fun w hw h => hw (by simpa using h))
  let τInv : pointComplementPair (ψ y) ⟶ puncturedPair ℂ 5 :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w - ψ y, by fun_prop⟩)
      (fun w hw h => hw (sub_eq_zero.mp h))
  have hτ_inv : τ ≫ τInv = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w; exact Subtype.ext (add_sub_cancel_right (G := Fin 5 → ℂ) w.1 (ψ y))
    · ext w; exact add_sub_cancel_right (G := Fin 5 → ℂ) w (ψ y)
  have hτ_inv' : τInv ≫ τ = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w; exact Subtype.ext (sub_add_cancel (G := Fin 5 → ℂ) w.1 (ψ y))
    · ext w; exact sub_add_cancel (G := Fin 5 → ℂ) w (ψ y)
  have hExcTgt : Function.Bijective
      (relativeHomologyMap ℤ 10 (neighborhoodPointComplementPairMap ψ.target (ψ y))) :=
    neighborhood_excision_bijective ψ.target (ψ y) ψ.open_target (ψ.map_source hx) 10
  have hgPair_inj : Function.Injective (relativeHomologyMap ℤ 10
      (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ y) ≫ τInv)) := by
    rw [relativeHomologyMap_comp, relativeHomologyMap_comp]
    have h2 : Function.Injective (relativeHomologyMap ℤ 10 τInv) := by
      intro a b hab
      have h := congrArg (relativeHomologyMap ℤ 10 τ) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv',
        relativeHomologyMap_id] at h
      exact h
    have h3 : Function.Injective (relativeHomologyMap ℤ 10 chartPair) := by
      intro a b hab
      have h := congrArg (relativeHomologyMap ℤ 10 invChartPair) hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp,
        hchart_inv', relativeHomologyMap_id] at h
      exact h
    exact h2.comp (hExcTgt.1.comp h3)
  -- The Tau Ceti local orientation, read on the source of `ψ`.
  let srcIso : TopPair.ofSubset ({⟨y, hyE⟩}ᶜ : Set (TopCat.of φE.source)) ⟶
      neighborhoodPointComplementPair ψ.source y :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun z => ⟨z.1, hsrc_eq ▸ z.2⟩, continuous_subtypeVal.subtype_mk _⟩)
      (fun z hz h => hz (Subtype.ext h))
  let uSrc0 := ((φE.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨y, hyE⟩
    ((2 * 4 + 1) + 1)).symm (φE.localOrientationOfOrientedChart hyE ν hdim)).val
  let uSrc : ((neighborhoodPointComplementPair ψ.source y).singularHomology Z 10 :
      ModuleCat.{0} ℤ) :=
    (TopPair.singularHomologyMap srcIso Z 10).hom uSrc0
  have huSrc_exc :
      relativeHomologyMap ℤ 10 inclSrc
          ((relativeHomologyULiftIntegralIso (neighborhoodPointComplementPair ψ.source y) 10).hom
            uSrc) =
        (relativeHomologyULiftIntegralIso (pointComplementPair y) 10).hom
          (φE.localOrientationOfOrientedChart hyE ν hdim).val := by
    rw [← relativeHomologyULiftIntegralIso_naturality inclSrc uSrc]
    congr 1
    dsimp only [uSrc]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    have hmap_eq : TopPair.singularHomologyMap (srcIso ≫ inclSrc) Z 10 =
        (localHomologyIsoOfIsOpenEmbedding Z φE.open_source.isOpenEmbedding_subtypeVal
          ⟨y, hyE⟩ 10).hom := by
      rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_def]
      congr 1
      apply TopPair.hom_ext_of_fst
      ext z
      rw [TopPair.ofSubsetMap_fst]
      rfl
    rw [hmap_eq]
    have h1 := ConcreteCategory.congr_hom
      (localHomologyIsoOfIsOpenEmbedding Z φE.open_source.isOpenEmbedding_subtypeVal
        ⟨y, hyE⟩ 10).inv_hom_id (φE.localOrientationOfOrientedChart hyE ν hdim).val
    have hu : uSrc0 = (localHomologyIsoOfIsOpenEmbedding Z
        φE.open_source.isOpenEmbedding_subtypeVal ⟨y, hyE⟩ 10).inv.hom
        (φE.localOrientationOfOrientedChart hyE ν hdim).val := by
      simp [uSrc0]
      rfl
    rw [hu]
    exact h1
  let vTgt := Function.invFun
    (relativeHomologyMap ℤ 10 (neighborhoodPointComplementPairMap ψ.target (ψ y)))
    (relativeHomologyMap ℤ 10 τ (standardComplexLocalClass ℤ 5))
  let vSrc := relativeHomologyMap ℤ 10 invChartPair vTgt
  have hvSrc_exc : relativeHomologyMap ℤ 10 inclSrc vSrc = chartLocalClass 5 ψ y hx := by
    have hcomp : invChartPair ≫ inclSrc = chartTargetInverseAtSourcePairMap 5 ψ y := by
      ext t <;> rfl
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hcomp]
    rfl
  have hRHS : relativeHomologyMap ℤ 10
      (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ y) ≫ τInv) vSrc =
        standardComplexLocalClass ℤ 5 := by
    rw [relativeHomologyMap_comp, relativeHomologyMap_comp]
    simp only [LinearMap.comp_apply]
    have hc1 : relativeHomologyMap ℤ 10 chartPair vSrc = vTgt := by
      dsimp only [vSrc]
      rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hchart_inv, relativeHomologyMap_id]
      rfl
    have hc2 : relativeHomologyMap ℤ 10 (neighborhoodPointComplementPairMap ψ.target (ψ y)) vTgt =
        relativeHomologyMap ℤ 10 τ (standardComplexLocalClass ℤ 5) :=
      Function.rightInverse_invFun hExcTgt.2 _
    rw [hc1, hc2, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv,
      relativeHomologyMap_id]
    rfl
  -- The comparison map, read through `pairIso`, is the centred chart map of the Tau Ceti side.
  let eC := EuclideanSpace.equiv (Fin 5) ℂ
  let pairIso : pointComplementPair (0 : EuclideanSpace ℂ (Fin 5)) ≅ puncturedPair ℂ 5 :=
    TopPair.isoOfSubset eC.toHomeomorph (fun _ => not_congr eC.map_eq_zero_iff)
  have hpair_eq : srcIso ≫ chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ y) ≫ τInv =
      TopPair.ofSubsetMap (X := TopCat.of φE.source) (Y := TopCat.of E)
          (B := ({⟨y, hyE⟩} : Set φE.source)ᶜ) (B' := ({0} : Set E)ᶜ)
          (TopCat.ofHom gE)
          ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hpre)) ≫
        pairIso.hom := by
    apply TopPair.hom_ext_of_fst
    ext z
    have t1 : (TopPair.Hom.fst (TopPair.ofSubsetMap (X := TopCat.of φE.source) (Y := TopCat.of E)
          (B := ({⟨y, hyE⟩} : Set φE.source)ᶜ) (B' := ({0} : Set E)ᶜ)
          (TopCat.ofHom gE)
          ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hpre)) ≫
        pairIso.hom)) z = eC.toHomeomorph (gE z) := by
      rw [TopPair.Hom.fst_comp, TopCat.comp_app, TopPair.ofSubsetMap_fst_apply]
      rfl
    have t2 : gE z = (ContinuousLinearEquiv.refl ℝ E) (φE.sourceRestrict z - φE y) := rfl
    have t3 : eC.toHomeomorph (gE z) = eC (gE z) := rfl
    rw [t1, t3, t2]
    change (ψ z.1 - ψ y : Fin 5 → ℂ) = _
    erw [OpenPartialHomeomorph.sourceRestrict_apply]
    rw [ContinuousLinearEquiv.refl_apply, happ, happ, map_sub, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hLHS : relativeHomologyMap ℤ 10
      (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ y) ≫ τInv)
        ((relativeHomologyULiftIntegralIso (neighborhoodPointComplementPair ψ.source y) 10).hom
          uSrc) = -standardComplexLocalClass ℤ 5 := by
    rw [← relativeHomologyULiftIntegralIso_naturality _ uSrc]
    have key := congrArg (fun f => (TopPair.singularHomologyMap f Z 10).hom uSrc0) hpair_eq
    simp only [TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
      at key ⊢
    dsimp only [uSrc]
    rw [key]
    erw [hT]
    rw [relativeHomologyULiftIntegralIso_naturality, hν]
    exact hstd
  refine huSrc_exc.symm.trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg hvSrc_exc)
  rw [← map_neg]
  congr 1
  apply hgPair_inj
  rw [map_neg, hLHS, hRHS]

end HodgeAtoms
