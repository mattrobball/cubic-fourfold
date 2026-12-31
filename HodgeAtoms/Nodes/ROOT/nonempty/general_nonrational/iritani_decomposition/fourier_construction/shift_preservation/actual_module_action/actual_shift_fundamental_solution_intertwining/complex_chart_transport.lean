module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.def.concept.poincare_dual.child2
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_point_local_index.projected_fundamental_class_local_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A complex analytic diffeomorphism respects the canonical rational
fundamental classes, including when the target is a transported atlas. -/
@[blueprint "HodgeAtoms.complexChartFundamentalClass_diffeomorph"]
theorem complexChartFundamentalClass_diffeomorph (m : ℕ)
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    [T2Space V] [T2Space W] [CompactSpace V] [CompactSpace W]
    [ChartedSpace (Fin m → ℂ) V] [ChartedSpace (Fin m → ℂ) W]
    [IsManifold 𝓘(ℂ, Fin m → ℂ) ω V] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω W]
    (hDiff : Diffeomorph 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) V W ω) :
    letI := complexChartRealCharts m V
    letI := complexChartRealCharts m W
    AlgebraicTopology.Singular.homologyMap ℚ (2 * m)
      (TopCat.ofHom hDiff.toHomeomorph.toContinuousMap)
      (coefficientFundamentalClass ℚ (2 * m) V (complexChartTauOrientationData m V)) =
        coefficientFundamentalClass ℚ (2 * m) W (complexChartTauOrientationData m W) := by
  classical
  let := complexChartRealCharts m V
  let := complexChartRealCharts m W
  let oV := complexChartTauOrientationData m V
  let oW := complexChartTauOrientationData m W
  let h : V ≃ₜ W := hDiff.toHomeomorph
  change AlgebraicTopology.Singular.homologyMap ℚ (2 * m) (TopCat.ofHom h.toContinuousMap)
    (coefficientFundamentalClass ℚ (2 * m) V oV) = coefficientFundamentalClass ℚ (2 * m) W oW
  -- Both chart orientations normalize local classes by holomorphic charts, and the
  -- diffeomorphism pulls maximal-atlas charts back to maximal-atlas charts, so the
  -- orientation on V is the pullback of the orientation on W.
  have horient : oV = oW.comap h.isOpenEmbedding := by
    apply TauCeti.HomologicalOrientation.ext
    intro x
    let φ : OpenPartialHomeomorph (W) (Fin m → ℂ) :=
      chartAt (Fin m → ℂ) (h x)
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (W) :=
      IsManifold.chart_mem_maximalAtlas _
    have hxφ : h x ∈ φ.source := mem_chart_source _ _
    let ψ : OpenPartialHomeomorph (V) (Fin m → ℂ) :=
      h.transOpenPartialHomeomorph φ
    have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (V) :=
      hDiff.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hφ
    have hxψ : x ∈ ψ.source := hxφ
    have hlocV := projected_fundamental_class_local_orientation m (V) oV ψ x hxψ
      (complexChartTauOrientationData_spec m V x ψ hψ hxψ)
    have hlocW := projected_fundamental_class_local_orientation m (W) oW φ (h x) hxφ
      (complexChartTauOrientationData_spec m W (h x) φ hφ hxφ)
    have hchart := chartLocalClass_homeomorph m h φ x hxφ
    let pairMap : AlgebraicTopology.Singular.pointComplementPair x ⟶
        AlgebraicTopology.Singular.pointComplementPair (h x) :=
      TopPair.ofSubsetHom (A := ({x}ᶜ : Set (V)))
        (B := ({h x}ᶜ : Set (W))) (TopCat.ofHom h.toContinuousMap)
          (fun _ hy he => hy (h.injective he))
    have hsub : (h : V → W) ⁻¹' {h x} ⊆ {x} := by
      intro z hz
      exact h.injective hz
    have hval : (TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨h, h.continuous⟩ hsub (2 * m)) (oV x).val = (oW (h x)).val := by
      have hnat := relativeHomologyULiftIntegralIso_naturality (n := 2 * m) pairMap (oV x).val
      have hpair : TopPair.ofSubsetMap (TopCat.ofHom ⟨h, h.continuous⟩)
          (B := ({x}ᶜ : Set (V))) (B' := ({h x}ᶜ : Set (W)))
          (by
            intro z hz he
            exact hz (h.injective he)) = pairMap := by
        show TopPair.ofSubsetMap (TopCat.ofHom ⟨h, h.continuous⟩)
            (B := ({x}ᶜ : Set (V))) (B' := ({h x}ᶜ : Set (W))) _ =
          TopPair.ofSubsetHom (TopCat.ofHom h.toContinuousMap) _
        apply MorphismProperty.Arrow.Hom.ext
        · ext w
          exact Subtype.ext ((TopPair.ofSubsetMap_snd_apply (TopCat.ofHom ⟨h, h.continuous⟩) _
              (w : (TopPair.ofSubset ({x}ᶜ : Set (V))).snd)).trans
            (TopPair.ofSubsetHom_snd_apply _ _ w).symm)
        · ext w
          exact (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom ⟨h, h.continuous⟩) _
              (w : (TopPair.ofSubset ({x}ᶜ : Set (V))).fst)).trans
            (TopPair.ofSubsetHom_fst_apply _ _ w).symm
      have hlocmap : (TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          ⟨h, h.continuous⟩ hsub (2 * m)) (oV x).val =
          (TopPair.singularHomologyMap pairMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * m)).hom
            (oV x).val := by
        rw [TauCeti.localHomologyMap_def, hpair]
      have key : (relativeHomologyULiftIntegralIso
            (AlgebraicTopology.Singular.pointComplementPair (h x)) (2 * m)).hom
            ((TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
              ⟨h, h.continuous⟩ hsub (2 * m)) (oV x).val) =
          (relativeHomologyULiftIntegralIso
            (AlgebraicTopology.Singular.pointComplementPair (h x)) (2 * m)).hom (oW (h x)).val := by
        rw [hlocmap, hnat, hlocV, hchart, hlocW]
      exact (relativeHomologyULiftIntegralIso
        (AlgebraicTopology.Singular.pointComplementPair (h x)) (2 * m)).toLinearEquiv.injective key
    rw [TauCeti.HomologicalOrientation.comap_apply]
    apply (h.isOpenEmbedding.localOrientationEquiv x (2 * m)).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [Topology.IsOpenEmbedding.coe_localOrientationEquiv,
      TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
    exact hval
  -- Naturality of fundamental classes under homeomorphisms, in Tau Ceti.
  have hTau : oV.mapFundamentalClass (Module.finrank_fin_fun ℝ) h.toContinuousMap =
      oW.fundamentalClass (Module.finrank_fin_fun ℝ) := by
    have hcomap := TauCeti.HomologicalOrientation.mapFundamentalClass_comap oW
      (Module.finrank_fin_fun ℝ) h
    rwa [← horient] at hcomap
  rw [TauCeti.HomologicalOrientation.mapFundamentalClass_def] at hTau
  -- Pass to rational coefficients. Coefficient change commutes with the map.
  have hcoeffV : coefficientFundamentalClass ℚ (2 * m) (V) oV =
      ((TopCat.of (V)).restrictScalarsHomologyMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ)) (2 * m)).hom
        (oV.fundamentalClass (Module.finrank_fin_fun ℝ)) :=
    oV.fundamentalClassOver_def (Module.finrank_fin_fun ℝ) ℚ
  have hcoeffW : coefficientFundamentalClass ℚ (2 * m) (W) oW =
      ((TopCat.of (W)).restrictScalarsHomologyMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ)) (2 * m)).hom
        (oW.fundamentalClass (Module.finrank_fin_fun ℝ)) :=
    oW.fundamentalClassOver_def (Module.finrank_fin_fun ℝ) ℚ
  rw [hcoeffV, hcoeffW, ← hTau]
  exact (ConcreteCategory.congr_hom
    (TopCat.restrictScalarsHomologyMap_naturality (Int.castRingHom ℚ)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
      (TopCat.ofHom h.toContinuousMap) (2 * m))
    (oV.fundamentalClass (Module.finrank_fin_fun ℝ))).symm

end HodgeAtoms
