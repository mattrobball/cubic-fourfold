module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.def.concept.poincare_dual.child2
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_point_local_index.projected_fundamental_class_local_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- An isomorphism of smooth projective complex varieties carries the rational coefficient
fundamental class selected by the complex chart orientations to the corresponding class on the
target. -/
@[blueprint "complex_chart_rational_fundamental_class_natural_of_iso"]
theorem complexChartRationalFundamentalClass_natural_of_iso
    (V W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left] [AlgebraicGeometry.IsIntegral W.left]
    [IsProjective V.hom] [IsProjective W.hom]
    (m : ℕ) [SmoothOfRelativeDimension m V.hom] [SmoothOfRelativeDimension m W.hom]
    (e : V ≅ W) :
    let oriV := complexChartTauOrientation m (ComplexPoint V)
    let oriW := complexChartTauOrientation m (ComplexPoint W)
    letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint V) := oriV.choose
    letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint W) := oriW.choose
    AlgebraicTopology.Singular.homologyMap ℚ (2 * m) (complexAnalytification.map e.hom)
      (coefficientFundamentalClass ℚ (2 * m) (ComplexPoint V) oriV.choose_spec.choose) =
        coefficientFundamentalClass ℚ (2 * m) (ComplexPoint W) oriW.choose_spec.choose := by
  classical
  intro oriV oriW
  letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint V) := oriV.choose
  letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint W) := oriW.choose
  set oV := oriV.choose_spec.choose with hoV
  set oW := oriW.choose_spec.choose with hoW
  -- The isomorphism of schemes gives a holomorphic diffeomorphism of complex points.
  let eEquiv : ComplexPoint V ≃ ComplexPoint W :=
    { toFun := Point.map e.hom
      invFun := Point.map e.inv
      left_inv := fun x => by
        rw [← Point.map_comp_apply, e.hom_inv_id, Point.map_id]
      right_inv := fun x => by
        rw [← Point.map_comp_apply, e.inv_hom_id, Point.map_id] }
  -- Holomorphicity of complex-point maps, ported from
  -- `HodgeAtoms.complexPoint_map_contMDiff` (analytic_chern_helpers).
  have hcont : ∀ {X Y : Over (Spec (CommRingCat.of ℂ))} (g : X ⟶ Y)
      [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m Y.hom],
      ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Point.map g) := by
    intro X Y g _ _ z
    refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin m → ℂ)) (I' := 𝓘(ℂ, Fin m → ℂ))).2
      ⟨(Point.continuous_map g).continuousAt, ?_⟩
    have hz := ComplexPoint.mem_localChart_source X m z
    have ha := ComplexPoint.analyticAt_localChart_symm_map X Y g m m z
      ((ComplexPoint.localChart X m z).map_source hz)
      (by
        rw [(ComplexPoint.localChart X m z).left_inv hz]
        exact ComplexPoint.mem_localChart_source Y m (Point.map g z))
    have hSource : chartAt (Fin m → ℂ) z = ComplexPoint.localChart X m z := rfl
    have hTarget : chartAt (Fin m → ℂ) (Point.map g z) =
        ComplexPoint.localChart Y m (Point.map g z) := rfl
    convert ha.contDiffAt.contDiffWithinAt
    · rw [extChartAt_coe, extChartAt_coe_symm, hSource, hTarget]
      simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
    · rw [extChartAt_coe, hSource]
      simp [modelWithCornersSelf_coe]
  let hDiff : Diffeomorph 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ)
      (ComplexPoint V) (ComplexPoint W) ω :=
    { toEquiv := eEquiv
      contMDiff_toFun := hcont e.hom
      contMDiff_invFun := hcont e.inv }
  let h : ComplexPoint V ≃ₜ ComplexPoint W := hDiff.toHomeomorph
  have hmap : TopCat.ofHom h.toContinuousMap =
      complexAnalytification.map e.hom := by
    ext x
    rfl
  -- Both chart orientations normalize local classes by holomorphic charts, and the
  -- diffeomorphism pulls maximal-atlas charts back to maximal-atlas charts, so the
  -- orientation on V is the pullback of the orientation on W.
  have horient : oV = oW.comap h.isOpenEmbedding := by
    apply TauCeti.HomologicalOrientation.ext
    intro x
    let φ : OpenPartialHomeomorph (ComplexPoint W) (Fin m → ℂ) :=
      chartAt (Fin m → ℂ) (h x)
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint W) :=
      IsManifold.chart_mem_maximalAtlas _
    have hxφ : h x ∈ φ.source := mem_chart_source _ _
    let ψ : OpenPartialHomeomorph (ComplexPoint V) (Fin m → ℂ) :=
      h.transOpenPartialHomeomorph φ
    have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint V) :=
      hDiff.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hφ
    have hxψ : x ∈ ψ.source := hxφ
    have hlocV := projected_fundamental_class_local_orientation m (ComplexPoint V) oV ψ x hxψ
      (oriV.choose_spec.choose_spec x ψ hψ hxψ)
    have hlocW := projected_fundamental_class_local_orientation m (ComplexPoint W) oW φ (h x) hxφ
      (oriW.choose_spec.choose_spec (h x) φ hφ hxφ)
    have hchart := chartLocalClass_homeomorph m h φ x hxφ
    let pairMap : AlgebraicTopology.Singular.pointComplementPair x ⟶
        AlgebraicTopology.Singular.pointComplementPair (h x) :=
      TopPair.ofSubsetHom (A := ({x}ᶜ : Set (ComplexPoint V)))
        (B := ({h x}ᶜ : Set (ComplexPoint W))) (TopCat.ofHom h.toContinuousMap)
          (fun _ hy he => hy (h.injective he))
    have hsub : (h : ComplexPoint V → ComplexPoint W) ⁻¹' {h x} ⊆ {x} := by
      intro z hz
      exact h.injective hz
    have hval : (TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨h, h.continuous⟩ hsub (2 * m)) (oV x).val = (oW (h x)).val := by
      have hnat := relativeHomologyULiftIntegralIso_naturality (n := 2 * m) pairMap (oV x).val
      have hpair : TopPair.ofSubsetMap (TopCat.ofHom ⟨h, h.continuous⟩)
          (B := ({x}ᶜ : Set (ComplexPoint V))) (B' := ({h x}ᶜ : Set (ComplexPoint W)))
          (by
            intro z hz he
            exact hz (h.injective he)) = pairMap := by
        show TopPair.ofSubsetMap (TopCat.ofHom ⟨h, h.continuous⟩)
            (B := ({x}ᶜ : Set (ComplexPoint V))) (B' := ({h x}ᶜ : Set (ComplexPoint W))) _ =
          TopPair.ofSubsetHom (TopCat.ofHom h.toContinuousMap) _
        apply MorphismProperty.Arrow.Hom.ext
        · ext w
          exact Subtype.ext ((TopPair.ofSubsetMap_snd_apply (TopCat.ofHom ⟨h, h.continuous⟩) _
              (w : (TopPair.ofSubset ({x}ᶜ : Set (ComplexPoint V))).snd)).trans
            (TopPair.ofSubsetHom_snd_apply _ _ w).symm)
        · ext w
          exact (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom ⟨h, h.continuous⟩) _
              (w : (TopPair.ofSubset ({x}ᶜ : Set (ComplexPoint V))).fst)).trans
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
  -- Pass to rational coefficients; coefficient change commutes with the map.
  have hcoeffV : coefficientFundamentalClass ℚ (2 * m) (ComplexPoint V) oV =
      ((TopCat.of (ComplexPoint V)).restrictScalarsHomologyMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ)) (2 * m)).hom
        (oV.fundamentalClass (Module.finrank_fin_fun ℝ)) :=
    oV.fundamentalClassOver_def (Module.finrank_fin_fun ℝ) ℚ
  have hcoeffW : coefficientFundamentalClass ℚ (2 * m) (ComplexPoint W) oW =
      ((TopCat.of (ComplexPoint W)).restrictScalarsHomologyMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ)) (2 * m)).hom
        (oW.fundamentalClass (Module.finrank_fin_fun ℝ)) :=
    oW.fundamentalClassOver_def (Module.finrank_fin_fun ℝ) ℚ
  rw [← hmap, hcoeffV, hcoeffW, ← hTau]
  exact (ConcreteCategory.congr_hom
    (TopCat.restrictScalarsHomologyMap_naturality (Int.castRingHom ℚ)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
      (TopCat.ofHom h.toContinuousMap) (2 * m))
    (oV.fundamentalClass (Module.finrank_fin_fun ℝ))).symm

end HodgeAtoms
