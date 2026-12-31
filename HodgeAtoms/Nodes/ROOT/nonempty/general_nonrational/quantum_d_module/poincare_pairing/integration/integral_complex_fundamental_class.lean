module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance
public import Other.AlgebraicTopology.LocalHomology.ChartPointClassNormalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.isIso_map_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api

/-!
# The integral fundamental class of the complex points of a smooth projective variety

Let `Y` be a smooth connected projective variety over `ℂ` of complex dimension `N`, and
`X = Y(ℂ)` with its analytic topology and complex manifold structure (HodgeConjecture's
`ComplexPoint`). For a holomorphic chart `φ` and a point `x` in its source, `chartLocalClass`
is the class `o_{φ,x}` in `H_{2N}(X, X ∖ {x}; ℤ)`, built from HodgeConjecture's normalized
complex generator `standardComplexLocalClass ℤ N`: translate it to `φ x`, pull it back along
the point-excision map, and transport it by `φ⁻¹` and inclusion. The main theorem says that
exactly one integral class `c ∈ H_{2N}(X; ℤ)` restricts to `o_{φ,x}` at every point and for
every holomorphic chart. It is reduced to three children: chart independence of `o_{φ,x}`,
local consistency of the family `x ↦ o_x`, and the existence and uniqueness of a global class
restricting to a locally consistent family on a compact Hausdorff space with complex charts.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular Filter
open scoped Manifold ContDiff

namespace HodgeAtoms







/-- Chart independence: on a complex manifold, the local class `o_{φ,x}` does not depend on the
holomorphic chart `φ` at `x`. Two holomorphic charts at `x` differ near `x` by a biholomorphic
transition map, whose real derivative at `x` has positive determinant. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class.chart_independence"]
theorem chartLocalClass_eq (N : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M]
    (φ ψ : OpenPartialHomeomorph M (Fin N → ℂ))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω M)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω M)
    (x : M) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    chartLocalClass N φ x hxφ = chartLocalClass N ψ x hxψ := by
  classical
  rw [chartLocalClass_eq_chartModelEmbedding N φ x hxφ,
    chartLocalClass_eq_chartModelEmbedding N ψ x hxψ]
  have hp : φ x ∈ (φ.symm.trans ψ).source := by
    simp [φ.left_inv hxφ, hxφ, hxψ]
  obtain ⟨A, hderiv⟩ :=
    TauCeti.exists_hasFDerivAt_symm_trans (by simp) hφ hψ hp
  let T : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) := A
  have hT : Function.Injective T := A.injective
  have hderivFun : HasFDerivAt (fun v => ψ (φ.symm v)) T (φ x) := hderiv
  let r := chartRadius N φ x hxφ
  let r' := chartRadius N ψ x hxψ
  let L₀ : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) :=
    (r : ℂ) • ContinuousLinearMap.id ℂ (Fin N → ℂ)
  let L₂ : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) :=
    (ContinuousLinearMap.id ℂ (Fin N → ℂ)).comp
      ((r'⁻¹ : ℂ) • ContinuousLinearMap.id ℂ (Fin N → ℂ))
  let L := L₂.comp (T.comp L₀)
  have hfirst : HasFDerivAt
      (OpenPartialHomeomorph.univBall (φ x) r : (Fin N → ℂ) → (Fin N → ℂ)) L₀ 0 :=
    hasFDerivAt_univBall_complex N (φ x) r (chartRadius_pos N φ x hxφ)
  have hlast : HasFDerivAt
      ((OpenPartialHomeomorph.univBall (ψ x) r').symm : (Fin N → ℂ) → (Fin N → ℂ)) L₂ (ψ x) :=
    hasFDerivAt_univBall_symm_complex N (ψ x) r' (chartRadius_pos N ψ x hxψ)
  have hfirstN := (piHasFDerivAt_iff_normed N _ L₀ 0).mp hfirst
  have hderivN := (piHasFDerivAt_iff_normed N _ T (φ x)).mp hderivFun
  have hlastN := (piHasFDerivAt_iff_normed N _ L₂ (ψ x)).mp hlast
  have hderivAt : HasFDerivAt (fun v => ψ (φ.symm v)) T
      (OpenPartialHomeomorph.univBall (φ x) r 0) := by
    simpa only [OpenPartialHomeomorph.univBall_apply_zero] using hderivN
  have hmiddle := hderivAt.comp 0 hfirstN
  have hcenter : ψ (φ.symm (OpenPartialHomeomorph.univBall (φ x) r 0)) = ψ x := by
    rw [OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv hxφ]
  have hlastAt : HasFDerivAt
      ((OpenPartialHomeomorph.univBall (ψ x) r').symm : (Fin N → ℂ) → (Fin N → ℂ)) L₂
      (ψ (φ.symm (OpenPartialHomeomorph.univBall (φ x) r 0))) := by
    rw [hcenter]
    exact hlastN
  have hcomposedN : HasFDerivAt
      (fun v => (OpenPartialHomeomorph.univBall (ψ x) r').symm
        (ψ (φ.symm (OpenPartialHomeomorph.univBall (φ x) r v)))) L 0 := by
    simpa only [L, Function.comp_def] using hlastAt.comp 0 hmiddle
  have hcomposed := (piHasFDerivAt_iff_normed N _ L 0).mpr hcomposedN
  have htransition : HasFDerivAt (compressedChartTransition N φ ψ x hxφ hxψ) L 0 := by
    apply hcomposed.congr_of_eventuallyEq
    filter_upwards [] with v
    change (chartModelEmbedding N ψ x hxψ).symm (chartModelEmbedding N φ x hxφ v) =
      (OpenPartialHomeomorph.univBall (ψ x) r').symm
        (ψ (φ.symm (OpenPartialHomeomorph.univBall (φ x) r v)))
    rfl
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (chartRadius_pos N φ x hxφ).ne'
  have hr' : (r'⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (chartRadius_pos N ψ x hxψ).ne')
  have hL₀ : Function.Injective L₀ := by
    intro a b hab
    have hab' : (r : ℂ) • a = (r : ℂ) • b := by
      simpa [L₀, smul_apply, ContinuousLinearMap.id_apply] using hab
    have hsub : (r : ℂ) • (a - b) = 0 := by rw [smul_sub, hab', sub_self]
    rcases smul_eq_zero.mp hsub with hr0 | hab0
    · exact (hr hr0).elim
    · exact sub_eq_zero.mp hab0
  have hL₂ : Function.Injective L₂ := by
    intro a b hab
    have hab' : (r'⁻¹ : ℂ) • a = (r'⁻¹ : ℂ) • b := by
      simpa [L₂, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply] using hab
    have hsub : (r'⁻¹ : ℂ) • (a - b) = 0 := by rw [smul_sub, hab', sub_self]
    rcases smul_eq_zero.mp hsub with hr0 | hab0
    · exact (hr' hr0).elim
    · exact sub_eq_zero.mp hab0
  have hL : Function.Injective L := by
    intro a b hab
    apply hL₀
    apply hT
    apply hL₂
    simpa only [L, ContinuousLinearMap.comp_apply] using hab
  let f := compressedChartTransition N φ ψ x hxφ hxψ
  let A := complexMatrixOfContinuousLinearMap N L
  have hA : A.det ≠ 0 := complexMatrixOfContinuousLinearMap_det_ne_zero N L hL
  have hAL : (A.mulVecLin.toContinuousLinearMap :
      (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) = L :=
    ContinuousLinearMap.ext (complexMatrixOfContinuousLinearMap_mulVec N L)
  have hderivA : HasFDerivAt f
      (A.mulVecLin.toContinuousLinearMap : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) 0 := by
    rw [hAL]
    exact htransition
  obtain ⟨V, hVsource, hf_ne, hVopen, h0V, hlocal⟩ :=
    exists_open_integral_complexDifferentiable_localClass_invariance N A hA f.source
      f.open_source (zero_mem_compressedChartTransition_source N φ ψ x hxφ hxψ) f
      f.continuousOn (compressedChartTransition_zero N φ ψ x hxφ hxψ) hderivA
  obtain ⟨c, hc⟩ := (neighborhood_excision_bijective V (0 : Fin N → ℂ) hVopen h0V (2 * N)).2
    (standardComplexLocalClass ℤ N)
  have hfc : relativeHomologyMap ℤ (2 * N)
      (complexNeighborhoodPuncturedPairMapOf N V f (f.continuousOn.mono hVsource) hf_ne) c =
      standardComplexLocalClass ℤ N := hlocal c hc
  have hpair := complexNeighborhoodPuncturedPairMap_compressedChartTransition_comp
    N φ ψ x hxφ hxψ V hVsource hf_ne
  calc
    relativeHomologyMap ℤ (2 * N) (chartModelEmbeddingPair N φ x hxφ)
        (standardComplexLocalClass ℤ N) =
        relativeHomologyMap ℤ (2 * N) (chartModelEmbeddingPair N φ x hxφ)
          (relativeHomologyMap ℤ (2 * N) (neighborhoodPointComplementPairMap V 0) c) := by
            rw [hc]
    _ = relativeHomologyMap ℤ (2 * N)
        (neighborhoodPointComplementPairMap V 0 ≫ chartModelEmbeddingPair N φ x hxφ) c := by
          rw [relativeHomologyMap_comp]
          rfl
    _ = relativeHomologyMap ℤ (2 * N)
        (complexNeighborhoodPuncturedPairMapOf N V f (f.continuousOn.mono hVsource) hf_ne ≫
          chartModelEmbeddingPair N ψ x hxψ) c := by rw [hpair]
    _ = relativeHomologyMap ℤ (2 * N) (chartModelEmbeddingPair N ψ x hxψ)
        (relativeHomologyMap ℤ (2 * N)
          (complexNeighborhoodPuncturedPairMapOf N V f
            (f.continuousOn.mono hVsource) hf_ne) c) := by
              rw [relativeHomologyMap_comp]
              rfl
    _ = relativeHomologyMap ℤ (2 * N) (chartModelEmbeddingPair N ψ x hxψ)
        (standardComplexLocalClass ℤ N) := by rw [hfc]


/-- Local consistency: on a complex manifold every point `x` has an open neighborhood `W` and a
class `ν ∈ H_{2N}(M, M ∖ W; ℤ)` whose image in `H_{2N}(M, M ∖ {y}; ℤ)` is the chart class
`o_{φ_y,y}` for every `y ∈ W`, where `φ_y` is the chart of the atlas at `y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class.local_consistency"]
theorem chartLocalClass_locally_consistent (N : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M] (x : M) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      ∃ ν : RelativeHomology ℤ (TopPair.ofSubset (X := TopCat.of M) Wᶜ) (2 * N),
        ∀ (y : M) (hy : y ∈ W),
          relativeHomologyMap ℤ (2 * N)
            (supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr hy)) ν =
          chartLocalClass N (chartAt (Fin N → ℂ) y) y (mem_chart_source _ y) := by
  classical
  -- Chart at `x`. A small closed ball around `φ x` sits inside the chart target.
  let φ := chartAt (Fin N → ℂ) x
  have hxφ : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.mem_nhds_iff.mp (φ.open_target.mem_nhds (φ.map_source hxφ))
  let r : ℝ := δ / 2
  have hr0 : 0 < r := half_pos hδpos
  have hclosed : Metric.closedBall (φ x) r ⊆ φ.target :=
    (Metric.closedBall_subset_ball (half_lt_self hδpos)).trans hδ
  let B : Set (Fin N → ℂ) := Metric.ball (φ x) r
  have hBsub : B ⊆ φ.target := Metric.ball_subset_closedBall.trans hclosed
  -- `W = φ⁻¹(B)` inside the chart source.
  let W : Set M := φ.source ∩ φ ⁻¹' B
  have hWopen : IsOpen W := φ.isOpen_inter_preimage Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxφ, Metric.mem_ball_self hr0⟩
  -- Excise the chart target out of the ball pair, then carry the class back by `φ⁻¹`.
  obtain ⟨νB, hνB⟩ := complexBall_localClass N (φ x) hr0
  let Z : Set (Fin N → ℂ) := φ.targetᶜ
  have hcl : closure Z ⊆ interior (Bᶜ) := by
    rw [IsClosed.closure_eq φ.open_target.isClosed_compl, interior_compl]
    exact Set.compl_subset_compl.mpr
      ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hclosed)
  let targetExPair : TopPair :=
    TopPair.ofSubset (X := TopCat.of (↥(Zᶜ))) {t | (t : Fin N → ℂ) ∈ Bᶜ}
  let targetPair : TopPair :=
    TopPair.ofSubset (X := TopCat.of φ.target) {t | (t : Fin N → ℂ) ∈ Bᶜ}
  let fullPair : TopPair :=
    TopPair.ofSubset (X := TopCat.of (Fin N → ℂ)) (Bᶜ : Set (Fin N → ℂ))
  let targetInEx : targetExPair ⟶ fullPair :=
    TopPair.ofHom
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (TopCat.ofHom ⟨fun t => ⟨t.1.1, t.2⟩, by fun_prop⟩)
      (by ext t; rfl)
  have hInIso : IsIso ((relativeHomologyFunctor ℤ (2 * N)).map targetInEx) := by
    have hE : targetInEx =
        TopPair.excisionMap (X := TopCat.of (Fin N → ℂ)) Zᶜ (Bᶜ : Set (Fin N → ℂ)) := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext p; apply Subtype.ext; erw [TopPair.excisionMap_snd_apply]; rfl
      · ext p; erw [TopPair.excisionMap_fst_apply]; rfl
    have hTC := TopPair.isIso_singularHomologyMap_excisionMap_compl (ModuleCat.of ℤ ℤ)
      (X := TopCat.of (Fin N → ℂ)) (Bᶜ) Z hcl (2 * N)
    have hHC := (relativeHomologyTauCetiIso_isIso_map_iff ℤ _ (2 * N)).2 hTC
    rw [← hE] at hHC
    exact hHC
  have hInBij : Function.Bijective (relativeHomologyMap ℤ (2 * N) targetInEx) :=
    (ConcreteCategory.isIso_iff_bijective _).mp hInIso
  let η : RelativeHomology ℤ targetExPair (2 * N) :=
    Function.invFun (relativeHomologyMap ℤ (2 * N) targetInEx) νB
  have hη : relativeHomologyMap ℤ (2 * N) targetInEx η = νB :=
    Function.invFun_eq (hInBij.surjective νB)
  have hZc : Zᶜ = φ.target := by simp [Z]
  let targetToActual : targetExPair ⟶ targetPair :=
    TopPair.ofSubsetHom
      (X := TopCat.of (↥(Zᶜ))) (Y := TopCat.of φ.target)
      (A := {t | (t : Fin N → ℂ) ∈ Bᶜ})
      (B := {t | (t : Fin N → ℂ) ∈ Bᶜ})
      (TopCat.ofHom ⟨fun t : ↥(Zᶜ) => (⟨t.1, hZc ▸ t.2⟩ : φ.target),
        Continuous.subtype_mk continuous_subtype_val _⟩)
      (by intro t ht; exact ht)
  let targetIn : targetPair ⟶ fullPair :=
    TopPair.ofHom
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (TopCat.ofHom ⟨fun t => ⟨t.1.1, t.2⟩, by fun_prop⟩)
      (by ext t; rfl)
  have hInComposite : targetToActual ≫ targetIn = targetInEx := by
    ext t <;> rfl
  let ξ : RelativeHomology ℤ targetPair (2 * N) :=
    relativeHomologyMap ℤ (2 * N) targetToActual η
  have hξ : relativeHomologyMap ℤ (2 * N) targetIn ξ = νB := by
    calc
      relativeHomologyMap ℤ (2 * N) targetIn ξ
        = relativeHomologyMap ℤ (2 * N) (targetToActual ≫ targetIn) η := by
          simp only [ξ, relativeHomologyMap_comp, LinearMap.comp_apply]
      _ = relativeHomologyMap ℤ (2 * N) targetInEx η := by rw [hInComposite]
      _ = νB := hη
  let sourcePair : TopPair :=
    TopPair.ofSubset (X := TopCat.of φ.source) {s | (s : M) ∈ Wᶜ}
  let chartK : targetPair ⟶ sourcePair :=
    TopPair.ofSubsetHom
      (X := TopCat.of φ.target) (Y := TopCat.of φ.source)
      (A := {t | (t : Fin N → ℂ) ∈ Bᶜ})
      (B := {s | (s : M) ∈ Wᶜ})
      (TopCat.ofHom ⟨fun t : φ.target =>
        (⟨φ.symm t.1, φ.map_target t.2⟩ : φ.source),
        (φ.continuousOn_symm.comp_continuous continuous_subtype_val (fun t => t.2)).subtype_mk _⟩)
      (by
        intro t ht hW
        apply ht
        have htB : φ (φ.symm t.1) ∈ B := by simpa [W] using hW
        simpa [φ.right_inv t.2] using htB)
  let sourceIn : sourcePair ⟶ TopPair.ofSubset (X := TopCat.of M) (Wᶜ : Set M) :=
    TopPair.ofSubsetHom
      (X := TopCat.of φ.source) (Y := TopCat.of M)
      (A := {s | (s : M) ∈ Wᶜ})
      (B := (Wᶜ : Set M))
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (by intro s hs; exact hs)
  let ν : RelativeHomology ℤ (TopPair.ofSubset (X := TopCat.of M) (Wᶜ : Set M)) (2 * N) :=
    relativeHomologyMap ℤ (2 * N) sourceIn (relativeHomologyMap ℤ (2 * N) chartK ξ)
  refine ⟨W, hWopen, hxW, ν, fun y hy => ?_⟩
  let z : Fin N → ℂ := φ y
  have hz : z ∈ B := hy.2
  have hzT : z ∈ φ.target := hBsub hz
  let fullToPoint : fullPair ⟶ pointComplementPair z :=
    supportInclusionPairMap (TopCat.of (Fin N → ℂ)) (Set.singleton_subset_iff.mpr hz)
  let targetToPoint : targetPair ⟶ neighborhoodPointComplementPair φ.target z :=
    TopPair.ofSubsetHom
      (X := TopCat.of φ.target) (Y := TopCat.of φ.target)
      (A := {t | (t : Fin N → ℂ) ∈ Bᶜ})
      (B := {t | (t : Fin N → ℂ) ≠ z})
      (𝟙 (TopCat.of φ.target))
      (by
        intro t ht htz
        exact ht (htz ▸ hz))
  let sourceToPoint : sourcePair ⟶ neighborhoodPointComplementPair φ.source y :=
    TopPair.ofSubsetHom
      (X := TopCat.of φ.source) (Y := TopCat.of φ.source)
      (A := {s | (s : M) ∈ Wᶜ})
      (B := {s | (s : M) ≠ y})
      (𝟙 (TopCat.of φ.source))
      (by
        intro s hs hsy
        exact hs (hsy ▸ hy))
  let pointFromW : TopPair.ofSubset (X := TopCat.of M) (Wᶜ : Set M) ⟶ pointComplementPair y :=
    supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr hy)
  let nTarget := neighborhoodPointComplementPairMap φ.target z
  let nSource := neighborhoodPointComplementPairMap φ.source y
  let Φ : neighborhoodPointComplementPair φ.target z ⟶
      neighborhoodPointComplementPair φ.source y :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => (⟨φ.symm w.1, φ.map_target w.2⟩ : φ.source),
        (φ.continuousOn_symm.comp_continuous continuous_subtype_val
          (fun w => w.2)).subtype_mk _⟩)
      (fun w hw h => hw (φ.symm.injOn w.2 (φ.map_source hy.1)
        (h.trans (φ.left_inv hy.1).symm)))
  have htargetSquare : targetToPoint ≫ nTarget = targetIn ≫ fullToPoint := by
    ext t <;> rfl
  have hsourceSquare : sourceIn ≫ pointFromW = sourceToPoint ≫ nSource := by
    ext s <;> rfl
  have hchartSquare : chartK ≫ sourceToPoint = targetToPoint ≫ Φ := by
    ext t <;> rfl
  have hΦ : Φ ≫ nSource = chartTargetInverseAtSourcePairMap N φ y := by
    ext t <;> rfl
  have hlocal :
      relativeHomologyMap ℤ (2 * N) nTarget
          (relativeHomologyMap ℤ (2 * N) targetToPoint ξ) =
        relativeHomologyMap ℤ (2 * N) fullToPoint νB := by
    calc
      relativeHomologyMap ℤ (2 * N) nTarget
          (relativeHomologyMap ℤ (2 * N) targetToPoint ξ)
        = relativeHomologyMap ℤ (2 * N) (targetToPoint ≫ nTarget) ξ := by
          simp only [relativeHomologyMap_comp, LinearMap.comp_apply]
      _ = relativeHomologyMap ℤ (2 * N) (targetIn ≫ fullToPoint) ξ := by rw [htargetSquare]
      _ = relativeHomologyMap ℤ (2 * N) fullToPoint
            (relativeHomologyMap ℤ (2 * N) targetIn ξ) := by
          simp only [relativeHomologyMap_comp, LinearMap.comp_apply]
      _ = relativeHomologyMap ℤ (2 * N) fullToPoint νB := by rw [hξ]
  have hNbij := neighborhood_excision_bijective φ.target z φ.open_target hzT (2 * N)
  let τ : puncturedPair ℂ N ⟶ pointComplementPair z :=
    TopPair.ofSubsetHom
      (X := TopCat.of (Fin N → ℂ)) (Y := TopCat.of (Fin N → ℂ))
      (A := ({0}ᶜ : Set (Fin N → ℂ))) (B := ({z}ᶜ : Set (Fin N → ℂ)))
      (TopCat.ofHom ⟨fun w => w + z, by fun_prop⟩)
      (fun w hw h => hw (by simpa using h))
  have hτ : relativeHomologyMap ℤ (2 * N) fullToPoint νB =
      relativeHomologyMap ℤ (2 * N) τ (standardComplexLocalClass ℤ N) :=
    hνB z hz
  have hinv :
      Function.invFun (relativeHomologyMap ℤ (2 * N) nTarget)
          (relativeHomologyMap ℤ (2 * N) fullToPoint νB) =
        relativeHomologyMap ℤ (2 * N) targetToPoint ξ := by
    apply hNbij.injective
    rw [Function.invFun_eq (hNbij.surjective _)]
    exact hlocal.symm
  have htransport :
      relativeHomologyMap ℤ (2 * N) pointFromW ν =
        relativeHomologyMap ℤ (2 * N) (chartTargetInverseAtSourcePairMap N φ y)
          (relativeHomologyMap ℤ (2 * N) targetToPoint ξ) := by
    calc
      relativeHomologyMap ℤ (2 * N) pointFromW ν
        = relativeHomologyMap ℤ (2 * N) (sourceIn ≫ pointFromW)
            (relativeHomologyMap ℤ (2 * N) chartK ξ) := by
          simp only [ν, relativeHomologyMap_comp, LinearMap.comp_apply]
      _ = relativeHomologyMap ℤ (2 * N) (sourceToPoint ≫ nSource)
            (relativeHomologyMap ℤ (2 * N) chartK ξ) := by rw [hsourceSquare]
      _ = relativeHomologyMap ℤ (2 * N) nSource
            (relativeHomologyMap ℤ (2 * N) sourceToPoint
              (relativeHomologyMap ℤ (2 * N) chartK ξ)) := by
          simp only [relativeHomologyMap_comp, LinearMap.comp_apply]
      _ = relativeHomologyMap ℤ (2 * N) nSource
            (relativeHomologyMap ℤ (2 * N) (chartK ≫ sourceToPoint) ξ) := by
          simp only [relativeHomologyMap_comp, LinearMap.comp_apply]
      _ = relativeHomologyMap ℤ (2 * N) nSource
            (relativeHomologyMap ℤ (2 * N) (targetToPoint ≫ Φ) ξ) := by rw [hchartSquare]
      _ = relativeHomologyMap ℤ (2 * N) nSource
            (relativeHomologyMap ℤ (2 * N) Φ
              (relativeHomologyMap ℤ (2 * N) targetToPoint ξ)) := by
          simp only [relativeHomologyMap_comp, LinearMap.comp_apply]
      _ = relativeHomologyMap ℤ (2 * N) (Φ ≫ nSource)
            (relativeHomologyMap ℤ (2 * N) targetToPoint ξ) := by
          rw [relativeHomologyMap_comp]
          rfl
      _ = relativeHomologyMap ℤ (2 * N) (chartTargetInverseAtSourcePairMap N φ y)
            (relativeHomologyMap ℤ (2 * N) targetToPoint ξ) := by
          rw [hΦ]
  rw [htransport, ← hinv, hτ]
  -- This is `chartLocalClass` of the chart `φ` at `x`. Chart independence replaces it
  -- by the atlas chart at `y`.
  have hφ :
      relativeHomologyMap ℤ (2 * N) (chartTargetInverseAtSourcePairMap N φ y)
          (Function.invFun (relativeHomologyMap ℤ (2 * N) nTarget)
            (relativeHomologyMap ℤ (2 * N) τ (standardComplexLocalClass ℤ N))) =
        chartLocalClass N φ y hy.1 := rfl
  rw [hφ]
  exact chartLocalClass_eq N φ (chartAt (Fin N → ℂ) y)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas y)
    y hy.1 (mem_chart_source _ y)



end HodgeAtoms
