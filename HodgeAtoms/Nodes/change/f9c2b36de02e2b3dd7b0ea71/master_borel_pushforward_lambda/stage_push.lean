module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_poincare_pairing
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.cap_base_change
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.transverse_base_change
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.stage_inclusion_geometry
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.projective_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_comm_exact
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_affine_section
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

open CategoryTheory AlgebraicTopology.Singular Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hc(" X "," j ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j)
local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j)
local notation "cap(" X "," p "," q "," n "," h ")" =>
  (TopCat.singularCap X ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q n h)
local notation "cup(" X "," q "," a "," b ")" =>
  (TopCat.singularCup X ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
    2 q (2 + q) rfl a b)

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]
  (hY : BorelStageComplexManifolds Y m)

-- D1
/-- The stage-`n` integral over the fibre. -/
noncomputable def stagePush (n k t : ℕ) (hs : k + 2 * (0 + n) = t + 2 * (m + n)) :
    Hc(borelApproximation Y n, k) →ₗ[ℂ] Hc(borelApproximation PUnit.{1} n, t) :=
  letI := EquivariantLoop.pointChartedSpace
  have hP := EquivariantLoop.pointBorelStageComplexManifolds
  letI := (hY n).choose
  letI := (hY n).choose_spec.choose
  letI := (hY n).choose_spec.choose_spec.choose
  letI := (hY n).choose_spec.choose_spec.choose_spec.1
  letI := (hP n).choose
  letI := (hP n).choose_spec.choose
  letI := (hP n).choose_spec.choose_spec.choose
  letI := (hP n).choose_spec.choose_spec.choose_spec.1
  letI := complexChartRealCharts (m + n) (borelApproximation Y n)
  letI := complexChartRealCharts (0 + n) (borelApproximation PUnit.{1} n)
  bettiOrientedGysinPushforward ℂ (2 * (m + n)) (2 * (0 + n)) _ _
    (complexChartTauOrientationData (m + n) (borelApproximation Y n))
    (complexChartTauOrientationData (0 + n) (borelApproximation PUnit.{1} n))
    (borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n) k t hs

-- D2
theorem stagePush_inclusion {s n k t : ℕ} (hsn : s ≤ n) (hk : k ≤ 2 * (m + s))
    (hs : k + 2 * (0 + s) = t + 2 * (m + s)) (hn : k + 2 * (0 + n) = t + 2 * (m + n))
    (β : Hc(borelApproximation Y n, k)) :
    (pull(finiteModelInclusion PUnit.{1} s n hsn, t)).hom (stagePush m hY n k t hn β) =
      stagePush m hY s k t hs ((pull(finiteModelInclusion Y s n hsn, k)).hom β) := by
  rcases hsn.eq_or_lt with rfl | hlt
  · rw [finiteModelInclusion_self, finiteModelInclusion_self, TopCat.singularCohomologyMap_id,
      TopCat.singularCohomologyMap_id]
    rfl
  letI := EquivariantLoop.pointChartedSpace
  have hptM : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω PUnit.{1} :=
    (Homeomorph.homeomorphOfUnique PUnit.{1} (Fin 0 → ℂ)).isOpenEmbedding.isManifold_singleton
  have hP := EquivariantLoop.pointBorelStageComplexManifolds
  letI := (hY n).choose
  letI := (hY n).choose_spec.choose
  letI := (hY n).choose_spec.choose_spec.choose
  letI := (hY n).choose_spec.choose_spec.choose_spec.1
  letI := (hP n).choose
  letI := (hP n).choose_spec.choose
  letI := (hP n).choose_spec.choose_spec.choose
  letI := (hP n).choose_spec.choose_spec.choose_spec.1
  letI := (hY s).choose
  letI := (hY s).choose_spec.choose
  letI := (hY s).choose_spec.choose_spec.choose
  letI := (hY s).choose_spec.choose_spec.choose_spec.1
  letI := (hP s).choose
  letI := (hP s).choose_spec.choose
  letI := (hP s).choose_spec.choose_spec.choose
  letI := (hP s).choose_spec.choose_spec.choose_spec.1
  letI := complexChartRealCharts (m + n) (borelApproximation Y n)
  letI := complexChartRealCharts (0 + n) (borelApproximation PUnit.{1} n)
  letI := complexChartRealCharts (m + s) (borelApproximation Y s)
  letI := complexChartRealCharts (0 + s) (borelApproximation PUnit.{1} s)
  have hexact : Set.range (finiteModelInclusion Y s n hsn) =
      (borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n) ⁻¹'
        Set.range (finiteModelInclusion PUnit.{1} s n hsn) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) s z,
        finiteModelInclusion_borelApproximationMap_comm _ _ hsn z⟩
    · rintro ⟨z, hz⟩
      obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep x
      obtain ⟨⟨w, y'⟩, rfl⟩ := Quotient.exists_rep z
      have hz' := (finiteModelInclusion_mk PUnit.{1} s n hsn w y').symm.trans
        (hz.trans (borelApproximationMap_mk (ContinuousMap.const Y PUnit.unit)
          (fun _ _ => rfl) n v y))
      obtain ⟨t0, h1, -⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hz'
      exact ⟨TauCeti.BalancedProduct.mk ℂˣ w (t0 • y), (finiteModelInclusion_mk Y s n hsn w _).trans
        (TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨t0, h1, rfl⟩)⟩
  have hpC : ContMDiff 𝓘(ℂ, Fin (m + n) → ℂ) 𝓘(ℂ, Fin (0 + n) → ℂ) ω
      (borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n) :=
    contMDiff_borelApproximationMap_stage_of_contMDiff _ _ contMDiff_const n
      (hY n).choose_spec.choose_spec.choose_spec.2 (hP n).choose_spec.choose_spec.choose_spec.2
  exact gysin_baseChange_of_transverse (m + s) (0 + s) (n - s) (m + n) (0 + n)
    (by omega) (by omega) (by omega)
    (borelApproximation Y s) (borelApproximation PUnit.{1} s)
    (borelApproximation Y n) (borelApproximation PUnit.{1} n)
    (borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) s).hom
    (finiteModelInclusion Y s n hsn).hom (finiteModelInclusion PUnit.{1} s n hsn).hom
    (borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n).hom
    hpC (finiteModelInclusion_isSmoothEmbedding_stage hY hsn)
    (finiteModelInclusion_isSmoothEmbedding_stage hP hsn)
    (fun p => (finiteModelInclusion_borelApproximationMap_comm _ _ hsn p).symm)
    hexact
    (fun p => finiteModelInclusion_mapQ_bijective_stage _ _ contMDiff_const
      (fun y v => ⟨0, Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩) hY hP hsn p)
    (r := 2 * (m + s) - k) (by omega) (by omega)
    (homologyMap_injective_of_cohomology_surjective _ _
      (finiteModelInclusion_point_cohomology_surjective hsn _)) hn hs β

-- D3
theorem stagePush_projection {n k t : ℕ} (hs : (2 + k) + 2 * (0 + n) = (2 + t) + 2 * (m + n))
    (hs' : k + 2 * (0 + n) = t + 2 * (m + n)) (hk : 2 + k ≤ 2 * (m + n))
    (c : Hc(borelApproximation PUnit.{1} n, 2)) (α : Hc(borelApproximation Y n, k)) :
    stagePush m hY n (2 + k) (2 + t) hs
      ((borelApproximation Y n).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom 2 k (2 + k) rfl
        ((pull(borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n,
          2)).hom c) α) =
      (borelApproximation PUnit.{1} n).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom 2 t (2 + t) rfl c (stagePush m hY n k t hs' α) := by
  letI := EquivariantLoop.pointChartedSpace
  have hP := EquivariantLoop.pointBorelStageComplexManifolds
  letI := (hY n).choose
  letI := (hY n).choose_spec.choose
  letI := (hY n).choose_spec.choose_spec.choose
  letI := (hY n).choose_spec.choose_spec.choose_spec.1
  letI := (hP n).choose
  letI := (hP n).choose_spec.choose
  letI := (hP n).choose_spec.choose_spec.choose
  letI := (hP n).choose_spec.choose_spec.choose_spec.1
  letI := complexChartRealCharts (m + n) (borelApproximation Y n)
  letI := complexChartRealCharts (0 + n) (borelApproximation PUnit.{1} n)
  exact bettiOrientedGysin_projection (complexChartTauOrientationData (m + n) (borelApproximation Y n))
    (complexChartTauOrientationData (0 + n) (borelApproximation PUnit.{1} n)) _ hs hs' hk c α

-- D4
theorem stagePush_cup_eq_zero {n k t : ℕ} (hs : (2 + k) + 2 * (0 + n) = t + 2 * (m + n))
    (ht : t < 2) (hk : 2 + k ≤ 2 * (m + n))
    (c : Hc(borelApproximation PUnit.{1} n, 2)) (α : Hc(borelApproximation Y n, k)) :
    stagePush m hY n (2 + k) t hs
      ((borelApproximation Y n).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom 2 k (2 + k) rfl
        ((pull(borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n,
          2)).hom c) α) = 0 := by
  letI := EquivariantLoop.pointChartedSpace
  have hP := EquivariantLoop.pointBorelStageComplexManifolds
  letI := (hY n).choose
  letI := (hY n).choose_spec.choose
  letI := (hY n).choose_spec.choose_spec.choose
  letI := (hY n).choose_spec.choose_spec.choose_spec.1
  letI := (hP n).choose
  letI := (hP n).choose_spec.choose
  letI := (hP n).choose_spec.choose_spec.choose
  letI := (hP n).choose_spec.choose_spec.choose_spec.1
  letI := complexChartRealCharts (m + n) (borelApproximation Y n)
  letI := complexChartRealCharts (0 + n) (borelApproximation PUnit.{1} n)
  exact bettiOrientedGysin_cup_eq_zero (complexChartTauOrientationData (m + n) (borelApproximation Y n))
    (complexChartTauOrientationData (0 + n) (borelApproximation PUnit.{1} n)) _ hs ht hk c α

-- E0
theorem stabSymm_self {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (k : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) Z k) :
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k k le_rfl).symm a = a := by
  have h := LinearEquiv.apply_symm_apply
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k k le_rfl) a
  rw [borelStabilityEquiv_apply, finiteModelInclusion_self, TopCat.singularCohomologyMap_id] at h
  exact h

-- E1
theorem borelPushforwardToPoint_of (k t : ℕ) (hkt : t + 2 * m = k)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Y k) :
    EquivariantLoop.borelPushforwardToPoint m hY
        (DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k a) =
      DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j : Type)) t
        ((pull(finiteModelInclusion PUnit.{1} t k (by omega), t)).hom
          (stagePush m hY k k t (by omega) a)) := by
  obtain rfl : t = k - 2 * (m - 0) := by omega
  change EquivariantLoop.borelPushforwardToPoint m hY (DirectSum.lof ℂ ℕ
      (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k a) =
    DirectSum.lof ℂ ℕ (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j : Type)) _ _
  rw [EquivariantLoop.borelPushforwardToPoint,
    finiteBorelComplexFibreIntegration_def, DirectSum.toModule_lof, dif_pos (by omega)]
  rw [LinearMap.comp_apply]
  refine congrArg (DirectSum.lof ℂ ℕ _ _) ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    stabSymm_self, borelStabilityEquiv_apply]
  rfl

-- E2
theorem borelPushforwardToPoint_of_eq_zero (k : ℕ) (hk : k < 2 * m)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Y k) :
    EquivariantLoop.borelPushforwardToPoint m hY
        (DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k a) = 0 := by
  rw [← DirectSum.lof_eq_of ℂ, EquivariantLoop.borelPushforwardToPoint,
    finiteBorelComplexFibreIntegration_def, DirectSum.toModule_lof, dif_neg (by omega)]
  rfl

end HodgeAtoms
