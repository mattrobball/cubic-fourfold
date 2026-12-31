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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.borelApproximationMap_fibre_tangent_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.normal_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.fibre_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.fibre_range
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.transverse_base_change
import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group.api
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
public section

open CategoryTheory AlgebraicTopology.Singular Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j)

/-- In ordinary top degree the finite-stage Gysin map commutes with fibre restriction. -/
@[blueprint "HodgeAtoms.borelStage_gysin_top"]
theorem borelStage_gysin_top
    (d e : ℕ) (A B : Type)
    [TopologicalSpace A] [T2Space A] [CompactSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [ChartedSpace (Fin d → ℂ) A] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω A]
    [ChartedSpace (Fin e → ℂ) B] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω B]
    (hA : BorelStageComplexManifolds A d) (hB : BorelStageComplexManifolds B e)
    (f : C(A, B)) (hf : ∀ (t : ℂˣ) x, f (t • x) = t • f x)
    (hfe : IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (s : ℕ) (hs : 0 < s)
    (β : (borelApproximation A s).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)) :
    letI := complexChartRealCharts d A
    letI := complexChartRealCharts e B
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
    (pull(borelFibreInclusion B s, 2 * e)).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (e + s))
        (borelApproximation A s) (borelApproximation B s)
        (complexChartTauOrientation (d + s) (borelApproximation A s)).choose_spec.choose
        (complexChartTauOrientation (e + s) (borelApproximation B s)).choose_spec.choose
        (borelApproximationMap f hf s) (2 * d) (2 * e) (by omega) β) =
      bettiOrientedGysinPushforward ℂ (2 * d) (2 * e) A B
        (complexChartTauOrientationData d A) (complexChartTauOrientationData e B)
        (TopCat.ofHom f) (2 * d) (2 * e) (by omega) ((pull(borelFibreInclusion A s, 2 * d)).hom β) := by
  letI := (hA s).choose
  letI := (hA s).choose_spec.choose
  letI := (hA s).choose_spec.choose_spec.choose
  letI := (hA s).choose_spec.choose_spec.choose_spec.1
  letI := (hB s).choose
  letI := (hB s).choose_spec.choose
  letI := (hB s).choose_spec.choose_spec.choose
  letI := (hB s).choose_spec.choose_spec.choose_spec.1
  let b := (borelFibreInclusion A s).hom
  let j := (borelFibreInclusion B s).hom
  let g := (borelApproximationMap f hf s).hom
  have hb := borelFibreInclusion_isSmoothEmbedding_stage A hA s
  have hj := borelFibreInclusion_isSmoothEmbedding_stage B hB s
  have hg := borelApproximationMap_isSmoothEmbedding_stage f hf hfe hA hB s
  have hcomm : ∀ p, g (b p) = j (f p) := fun p =>
    ConcreteCategory.congr_hom (borelFibreInclusion_borelApproximationMap_comp f hf s) p
  have heq := gysin_congr
    (complexChartRealCharts_eq_choose (d + s) (borelApproximation A s))
    (complexChartRealCharts_eq_choose (e + s) (borelApproximation B s))
    (complexChartTauOrientationData_heq_choose (d + s) (borelApproximation A s))
    (complexChartTauOrientationData_heq_choose (e + s) (borelApproximation B s))
    (TopCat.ofHom g) (2 * d) (2 * e) (by omega)
  refine Eq.trans (congrArg (pull(borelFibreInclusion B s, 2 * e)).hom
    (congrArg (fun L : _ →ₗ[ℂ] _ => L β) heq.symm)) ?_
  refine gysin_baseChange_of_transverse d e s (d + s) (e + s) hs (by omega) (by omega)
    A B (borelApproximation A s) (borelApproximation B s) f b j g hg.contMDiff hb hj hcomm
    (borelFibreInclusion_preimage_range f hf s) ?_ (r := 0) (by omega) (by omega)
    (borelFibreInclusion_homology_zero_injective B s) (by omega) (by omega) β
  intro p
  have hn : ω ≠ (0 : WithTop ℕ∞) := by simp
  refine hnormal_of_spanning_slices
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f p).toLinearMap _ _ _
    ?_ (hb.isImmersion.mfderiv_injective hn p) (hj.isImmersion.mfderiv_injective hn (f p))
    (borelApproximationMap_fibre_tangent_span d e A B hA hB f hf hfe s p) ?_
  · intro t
    have hc : ⇑g ∘ ⇑b = ⇑j ∘ ⇑f := funext hcomm
    have hh := congrArg (fun l => (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ)
      l p t : Fin (e + s) → ℂ)) hc
    rw [mfderiv_comp _ (hg.contMDiff.mdifferentiable hn _) (hb.contMDiff.mdifferentiable hn _),
      mfderiv_comp _ (hj.contMDiff.mdifferentiable hn _) (hfe.contMDiff.mdifferentiable hn _)] at hh
    exact hh
  · simp only [TauCeti.finrank_tangentSpace, Module.finrank_fin_fun]
    omega

end HodgeAtoms
