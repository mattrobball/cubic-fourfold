module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.gysin_retractions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_aux
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_affine_section
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open CategoryTheory AlgebraicTopology.Singular Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j)

/-- Restricting a finite-stage pushforward along a fixed section cancels a compatible
retraction on the source, even when the input class was transported by stability. -/
theorem borelStage_gysin_of_retractions
    (p n d e : ℕ) (P D A B : Type)
    [TopologicalSpace P] [T2Space P] [CompactSpace P] [MulAction ℂˣ P] [ContinuousSMul ℂˣ P]
    [TopologicalSpace D] [T2Space D] [CompactSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [ChartedSpace (Fin p → ℂ) P] [IsManifold 𝓘(ℂ, Fin p → ℂ) ω P]
    [ChartedSpace (Fin n → ℂ) D] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω D]
    [ChartedSpace (Fin d → ℂ) A] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω A]
    [ChartedSpace (Fin e → ℂ) B] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω B]
    (hp : ∀ (t : ℂˣ) (x : P), t • x = x) (hn : ∀ (t : ℂˣ) (x : D), t • x = x)
    (hA : BorelStageComplexManifolds A d) (hB : BorelStageComplexManifolds B e)
    (a : C(P, D)) (b : C(P, A)) (j : C(D, B)) (f : C(A, B)) (u : C(A, P)) (v : C(B, D))
    (hb : ∀ (t : ℂˣ) x, b (t • x) = t • b x)
    (hj : ∀ (t : ℂˣ) x, j (t • x) = t • j x)
    (hf : ∀ (t : ℂˣ) x, f (t • x) = t • f x)
    (hu : ∀ (t : ℂˣ) x, u (t • x) = t • u x)
    (hv : ∀ (t : ℂˣ) x, v (t • x) = t • v x)
    (hbe : IsSmoothEmbedding 𝓘(ℂ, Fin p → ℂ) 𝓘(ℂ, Fin d → ℂ) ω b)
    (hje : IsSmoothEmbedding 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin e → ℂ) ω j)
    (hfe : IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (huc : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin p → ℂ) ω u)
    (hvc : ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin n → ℂ) ω v)
    (hcomm : ∀ x, f (b x) = j (a x)) (hub : ∀ x, u (b x) = x)
    (hvj : ∀ x, v (j x) = x) (hvf : ∀ x, v (f x) = a (u x))
    (k s : ℕ) (hks : k ≤ s) (hk : k ≤ 2 * p) (hd : p < d + s)
    (hs : k + 2 * n = s + 2 * p) (he : d + n = e + p)
    (α : borelCohomology (ModuleCat.of ℂ ℂ) P k) :
    letI := complexChartRealCharts p P
    letI := complexChartRealCharts n D
    letI := (hA s).choose
    letI := (hA s).choose_spec.choose
    letI := (hA s).choose_spec.choose_spec.choose
    letI := (hA s).choose_spec.choose_spec.choose_spec.1
    letI := (hB s).choose
    letI := (hB s).choose_spec.choose
    letI := (hB s).choose_spec.choose_spec.choose
    letI := (hB s).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + s) (borelApproximation A s)).choose
    letI := (complexChartTauOrientation (e + s) (borelApproximation B s)).choose
    (pull(borelFibreInclusion D s ≫ borelApproximationMap j hj s, s)).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (e + s))
        (borelApproximation A s) (borelApproximation B s)
        (complexChartTauOrientation (d + s) (borelApproximation A s)).choose_spec.choose
        (complexChartTauOrientation (e + s) (borelApproximation B s)).choose_spec.choose
        (borelApproximationMap f hf s) k s (by omega)
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) A k s hks).symm
          ((borelRestriction (ModuleCat.of ℂ ℂ) u hu k).hom α))) =
    bettiOrientedGysinPushforward ℂ (2 * p) (2 * n) P D
      (complexChartTauOrientationData p P) (complexChartTauOrientationData n D)
      (TopCat.ofHom a) k s hs ((pull(borelFibreInclusion P k, k)).hom α) := by
  let hP := borelStageComplexManifolds_of_trivialAction P p hp
  let hD := borelStageComplexManifolds_of_trivialAction D n hn
  letI := (hA s).choose
  letI := (hA s).choose_spec.choose
  letI := (hA s).choose_spec.choose_spec.choose
  letI := (hA s).choose_spec.choose_spec.choose_spec.1
  letI := (hB s).choose
  letI := (hB s).choose_spec.choose
  letI := (hB s).choose_spec.choose_spec.choose
  letI := (hB s).choose_spec.choose_spec.choose_spec.1
  letI := (hP s).choose
  letI := (hP s).choose_spec.choose
  letI := (hP s).choose_spec.choose_spec.choose
  letI := (hP s).choose_spec.choose_spec.choose_spec.1
  letI := (hD s).choose
  letI := (hD s).choose_spec.choose
  letI := (hD s).choose_spec.choose_spec.choose
  letI := (hD s).choose_spec.choose_spec.choose_spec.1
  let bs := (borelApproximationMap b hb s).hom.comp (borelFibreInclusion P s).hom
  let js := (borelApproximationMap j hj s).hom.comp (borelFibreInclusion D s).hom
  let fs := (borelApproximationMap f hf s).hom
  let us := (finiteModelProjection P hp s).hom.comp (borelApproximationMap u hu s).hom
  let vs := (finiteModelProjection D hn s).hom.comp (borelApproximationMap v hv s).hom
  have hbs : IsSmoothEmbedding 𝓘(ℂ, Fin p → ℂ) 𝓘(ℂ, Fin (d + s) → ℂ) ω bs :=
    (borelApproximationMap_isSmoothEmbedding_stage b hb hbe hP hA s).comp_of_boundaryless
      (borelFibreInclusion_isSmoothEmbedding_stage P hP s) (by simp)
  have hjs : IsSmoothEmbedding 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ) ω js :=
    (borelApproximationMap_isSmoothEmbedding_stage j hj hje hD hB s).comp_of_boundaryless
      (borelFibreInclusion_isSmoothEmbedding_stage D hD s) (by simp)
  have hus : ContMDiff 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin p → ℂ) ω us :=
    (contMDiff_finiteModelProjection_of_trivialAction hp hP s).comp
      (contMDiff_borelApproximationMap_stage_of_contMDiff u hu huc s
        (hA s).choose_spec.choose_spec.choose_spec.2 (hP s).choose_spec.choose_spec.choose_spec.2)
  have hvs : ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin n → ℂ) ω vs :=
    (contMDiff_finiteModelProjection_of_trivialAction hn hD s).comp
      (contMDiff_borelApproximationMap_stage_of_contMDiff v hv hvc s
        (hB s).choose_spec.choose_spec.choose_spec.2 (hD s).choose_spec.choose_spec.choose_spec.2)
  have husb : ∀ x, us (bs x) = x := by
    intro x
    change finiteModelProjection P hp s (borelApproximationMap u hu s
      (borelApproximationMap b hb s (borelFibreInclusion P s x))) = x
    rw [borelFibreInclusion_apply, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelProjection_mk, hub]
  have hvsj : ∀ x, vs (js x) = x := by
    intro x
    change finiteModelProjection D hn s (borelApproximationMap v hv s
      (borelApproximationMap j hj s (borelFibreInclusion D s x))) = x
    rw [borelFibreInclusion_apply, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelProjection_mk, hvj]
  have hvsf : ∀ x, vs (fs x) = a (us x) := by
    intro x
    induction x using TauCeti.BalancedProduct.ind with
    | h z y =>
      change finiteModelProjection D hn s (borelApproximationMap v hv s
        (borelApproximationMap f hf s (TauCeti.BalancedProduct.mk ℂˣ z y))) =
        a (finiteModelProjection P hp s (borelApproximationMap u hu s
          (TauCeti.BalancedProduct.mk ℂˣ z y)))
      rw [borelApproximationMap_mk, borelApproximationMap_mk, borelApproximationMap_mk,
        finiteModelProjection_mk D hn s z (v (f y)), finiteModelProjection_mk P hp s z (u y), hvf]
  let γ := (borelRestriction (ModuleCat.of ℂ ℂ) u hu k).hom α
  let β := (borelStabilityEquiv (ModuleCat.of ℂ ℂ) A k s hks).symm γ
  have hβ : (pull(TopCat.ofHom bs, k)).hom β = (pull(borelFibreInclusion P k, k)).hom α := by
    have hbs' : TopCat.ofHom bs = TopCat.ofHom b ≫ borelFibreInclusion A s :=
      borelFibreInclusion_borelApproximationMap_comp b hb s
    have hsec : TopCat.ofHom b ≫ TopCat.ofHom u = 𝟙 (TopCat.of P) := by
      ext x
      exact hub x
    have hγ : (pull(finiteModelInclusion A k s hks, k)).hom β =
        (pull(borelApproximationMap u hu k, k)).hom α := by
      rw [← borelStabilityEquiv_apply]
      refine ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) A k s hks).apply_symm_apply γ).trans ?_
      dsimp only [γ]
      rw [borelRestriction_eq_singularCohomologyMap]
      rfl
    let l := TopCat.ofHom b ≫ borelFibreInclusion A k
    have hl : TopCat.ofHom bs = l ≫ finiteModelInclusion A k s hks := by
      dsimp only [l]
      rw [Category.assoc, borelFibreInclusion_comp_finiteModelInclusion, hbs']
    have hl' : l ≫ borelApproximationMap u hu k = borelFibreInclusion P k := by
      dsimp only [l]
      rw [Category.assoc, borelFibreInclusion_borelApproximationMap_comp,
        ← Category.assoc, hsec, Category.id_comp]
    rw [hl, TopCat.singularCohomologyMap_comp_apply l (finiteModelInclusion A k s hks) k β,
      hγ, ← TopCat.singularCohomologyMap_comp_apply l (borelApproximationMap u hu k) k α,
      hl']
  have hbc := gysin_baseChange_of_retractions p n (d + s - p) (d + s) (e + s)
    (by omega) (by omega) (by omega) P D (borelApproximation A s) (borelApproximation B s)
    a bs js fs (borelApproximationMap_isSmoothEmbedding_stage f hf hfe hA hB s) hbs hjs
    (borelStage_fibre_comm f hf b hb j hj a hcomm s) us vs hus hvs husb hvsj hvsf
    (m := k) (q := s) (r := 2 * p - k) (by omega) (by omega) (by omega) hs β
  have hg := gysin_congr
    (complexChartRealCharts_eq_choose (d + s) (borelApproximation A s))
    (complexChartRealCharts_eq_choose (e + s) (borelApproximation B s))
    (complexChartTauOrientationData_heq_choose (d + s) (borelApproximation A s))
    (complexChartTauOrientationData_heq_choose (e + s) (borelApproximation B s))
    (TopCat.ofHom fs) k s (by omega)
  rw [hg, hβ] at hbc
  exact hbc

end HodgeAtoms
