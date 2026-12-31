module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.transport
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hfEmb
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hfImm
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_incl_contMDiff
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_comm_exact
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hNormal_cast
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection.api
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.lambda_mul
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.cap_base_change
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.projective_restriction
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hc(" X "," j ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j)
local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j).hom
local notation "cup(" X "," q "," a "," b ")" =>
  (TopCat.singularCup X ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 q (2 + q) rfl a b)

/-- **Projection formula for the finite Borel complex Gysin pushforward.** For an equivariant
holomorphic smooth embedding `f : F → W` between compact complex manifolds with finite Borel stage
complex manifold structures, pushing forward the product of the equivariant parameter on `F`
with a Borel cohomology class `y` is the product of the equivariant parameter on `W` with the
pushforward of `y`. -/
theorem finiteBorelComplexGysin_lambda_mul {F W : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (d e : ℕ) (hle : d ≤ e) (hde : d < e)
    [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) W]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω W]
    (f : C(F, W)) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hW : BorelStageComplexManifolds W e)
    (y : BorelCohomologyRing F ℂ) :
    finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW (borelLambda F ℂ * y) =
      borelLambda W ℂ * finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW y := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add x z hx hz =>
      rw [mul_add, map_add, hx, hz, map_add, mul_add]
  | of k a =>
      set s : ℕ := k + 2 * (e - d) with hsdef
      -- stage `2 + s` chart data
      letI := (hF (2 + s)).choose
      letI := (hF (2 + s)).choose_spec.choose
      letI := (hF (2 + s)).choose_spec.choose_spec.choose
      letI := (hF (2 + s)).choose_spec.choose_spec.choose_spec.1
      letI := (hW (2 + s)).choose
      letI := (hW (2 + s)).choose_spec.choose
      letI := (hW (2 + s)).choose_spec.choose_spec.choose
      letI := (hW (2 + s)).choose_spec.choose_spec.choose_spec.1
      letI := (complexChartTauOrientation (d + (2 + s))
        (borelApproximation F (2 + s))).choose
      letI := (complexChartTauOrientation (e + (2 + s))
        (borelApproximation W (2 + s))).choose
      -- stage `s` chart data
      letI := (hF s).choose
      letI := (hF s).choose_spec.choose
      letI := (hF s).choose_spec.choose_spec.choose
      letI := (hF s).choose_spec.choose_spec.choose_spec.1
      letI := (hW s).choose
      letI := (hW s).choose_spec.choose
      letI := (hW s).choose_spec.choose_spec.choose
      letI := (hW s).choose_spec.choose_spec.choose_spec.1
      letI := (complexChartTauOrientation (d + s) (borelApproximation F s)).choose
      letI := (complexChartTauOrientation (e + s) (borelApproximation W s)).choose
      -- arithmetic side conditions
      have hkn : k ≤ 2 + k := by omega
      have hk_s : k ≤ s := by omega
      have h2k_n : 2 + k ≤ 2 + s := by omega
      have hk_n : k ≤ 2 + s := by omega
      have hs_n : s ≤ 2 + s := by omega
      -- compatibility of the stability lifts with finite model inclusions
      have lift_compat :
          ∀ {m n : ℕ} (hmn : m ≤ n) (hkm : k ≤ m) (hkn' : k ≤ n),
            pull(finiteModelInclusion F m n hmn, k)
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k n hkn').symm a) =
            (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k m hkm).symm a := by
        intro m n hmn hkm hkn'
        have hL :
            (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k m hkm)
              (pull(finiteModelInclusion F m n hmn, k)
                ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k n hkn').symm a)) = a := by
          rw [borelStabilityEquiv_apply]
          rw [← TopCat.singularCohomologyMap_comp_apply,
            finiteModelInclusion_trans F hkm hmn]
          have h := LinearEquiv.apply_symm_apply
            (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k n hkn') a
          rw [borelStabilityEquiv_apply] at h
          exact h
        have hR :
            (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k m hkm)
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k m hkm).symm a) = a :=
          LinearEquiv.apply_symm_apply _ a
        exact (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k m hkm).injective
          (hL.trans hR.symm)
      -- compatibility of the projective projection with finite model inclusions
      have projL_incl :
          ∀ {m n : ℕ} (hmn : m ≤ n),
            pull(finiteModelInclusion F m n hmn, 2)
              (pull(TopCat.ofHom (finiteModelProjectiveProjection F n), 2)
                (weightOneChernClass n)) =
            pull(TopCat.ofHom (finiteModelProjectiveProjection F m), 2)
              (weightOneChernClass m) := by
        intro m n hmn
        have h1 : pull(finiteModelInclusion F m n hmn, 2)
              (pull(TopCat.ofHom (finiteModelProjectiveProjection F n), 2)
                (weightOneChernClass n)) =
            pull(finiteModelInclusion F m n hmn ≫
              TopCat.ofHom (finiteModelProjectiveProjection F n), 2)
              (weightOneChernClass n) :=
          (TopCat.singularCohomologyMap_comp_apply
            (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion F m n hmn)
            (TopCat.ofHom (finiteModelProjectiveProjection F n)) 2
            (weightOneChernClass n)).symm
        have h2 : pull(finiteModelInclusion F m n hmn ≫
              TopCat.ofHom (finiteModelProjectiveProjection F n), 2)
              (weightOneChernClass n) =
            pull(TopCat.ofHom (finiteModelProjectiveProjection F m) ≫
              TopCat.ofHom (cpIncl hmn), 2) (weightOneChernClass n) :=
          congrArg (fun φ => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) φ 2).hom (weightOneChernClass n))
            (finiteModelInclusion_proj (Z := F) hmn)
        have h3 : pull(TopCat.ofHom (finiteModelProjectiveProjection F m) ≫
              TopCat.ofHom (cpIncl hmn), 2) (weightOneChernClass n) =
            pull(TopCat.ofHom (finiteModelProjectiveProjection F m), 2)
              (pull(TopCat.ofHom (cpIncl hmn), 2) (weightOneChernClass n)) :=
          TopCat.singularCohomologyMap_comp_apply
            (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection F m))
            (TopCat.ofHom (cpIncl hmn)) 2 (weightOneChernClass n)
        exact h1.trans (h2.trans (h3.trans (by rw [weightOneChernClass_cpIncl hmn])))
      -- step 1: lift `a` to stage `2 + k` and rewrite `λ_F * of k a`
      let a₁ : Hc(borelApproximation F (2 + k), k) :=
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k (2 + k) hkn).symm a
      have hb : pull(finiteModelInclusion F k (2 + k) hkn, k) a₁ = a := by
        have h := LinearEquiv.apply_symm_apply
          (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k (2 + k) hkn) a
        rw [borelStabilityEquiv_apply] at h
        exact h
      let W₀ : (borelCohomology (ModuleCat.of ℂ ℂ) F (2 + k) : Type) :=
        cup(borelApproximation F (2 + k), k,
          pull(TopCat.ofHom (finiteModelProjectiveProjection F (2 + k)), 2)
            (weightOneChernClass (2 + k)), a₁)
      have hlam :
          borelLambda F ℂ *
              DirectSum.of (fun j : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) F j : Type)) k a =
            DirectSum.of (fun j : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F j : Type)) (2 + k) W₀ := by
        simpa [W₀] using borelLambda_mul_of (Z := F) k a a₁ hb
      -- step 2: lift the product to stage `2 + s`
      let a_n : Hc(borelApproximation F (2 + s), k) :=
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k (2 + s) hk_n).symm a
      let projL_F_n : Hc(borelApproximation F (2 + s), 2) :=
        pull(TopCat.ofHom (finiteModelProjectiveProjection F (2 + s)), 2)
          (weightOneChernClass (2 + s))
      let projL_W_n : Hc(borelApproximation W (2 + s), 2) :=
        pull(TopCat.ofHom (finiteModelProjectiveProjection W (2 + s)), 2)
          (weightOneChernClass (2 + s))
      let C_n : Hc(borelApproximation F (2 + s), 2 + k) :=
        cup(borelApproximation F (2 + s), k, projL_F_n, a_n)
      have hC_pull :
          pull(finiteModelInclusion F (2 + k) (2 + s) h2k_n, 2 + k) C_n = W₀ := by
        have hnat := TopCat.singularCup_naturality
          (finiteModelInclusion F (2 + k) (2 + s) h2k_n) ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 k (2 + k) rfl
          projL_F_n a_n
        have h1 := hnat.symm
        dsimp only [C_n, W₀, projL_F_n, a_n, a₁] at h1 ⊢
        have hpa : pull(finiteModelInclusion F (2 + k) (2 + s) h2k_n, 2)
              (pull(TopCat.ofHom (finiteModelProjectiveProjection F (2 + s)), 2)
                (weightOneChernClass (2 + s))) =
            pull(TopCat.ofHom (finiteModelProjectiveProjection F (2 + k)), 2)
              (weightOneChernClass (2 + k)) := projL_incl h2k_n
        have hpb : pull(finiteModelInclusion F (2 + k) (2 + s) h2k_n, k)
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k (2 + s) hk_n).symm a) =
            (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k (2 + k) hkn).symm a :=
          lift_compat h2k_n hkn hk_n
        have hx := congrArg
          (fun x => (TopCat.singularCup (borelApproximation F (2 + k)) ℂ
            (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 k (2 + k) rfl)
            x (pull(finiteModelInclusion F (2 + k) (2 + s) h2k_n, k)
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k (2 + s) hk_n).symm a))) hpa
        have hy := congrArg
          (fun y => (TopCat.singularCup (borelApproximation F (2 + k)) ℂ
            (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 k (2 + k) rfl)
            (pull(TopCat.ofHom (finiteModelProjectiveProjection F (2 + k)), 2)
              (weightOneChernClass (2 + k))) y) hpb
        exact h1.trans (hx.trans hy)
      let liftW : Hc(borelApproximation F (2 + s), 2 + k) :=
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F (2 + k) (2 + s) h2k_n).symm W₀
      have hliftW : liftW = C_n := by
        apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F (2 + k) (2 + s) h2k_n).injective
        change (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F (2 + k) (2 + s) h2k_n)
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F (2 + k) (2 + s) h2k_n).symm W₀) =
          (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F (2 + k) (2 + s) h2k_n) C_n
        rw [LinearEquiv.apply_symm_apply, borelStabilityEquiv_apply]
        exact hC_pull.symm
      -- step 3: apply the stage formula for the Gysin pushforward
      let g2k : (borelCohomology (ModuleCat.of ℂ ℂ) W (2 + s) : Type) :=
        bettiOrientedGysinPushforward ℂ (2 * (d + (2 + s))) (2 * (e + (2 + s)))
          (borelApproximation F (2 + s)) (borelApproximation W (2 + s))
          (complexChartTauOrientation (d + (2 + s))
            (borelApproximation F (2 + s))).choose_spec.choose
          (complexChartTauOrientation (e + (2 + s))
            (borelApproximation W (2 + s))).choose_spec.choose
          (borelApproximationMap f hf (2 + s)) (2 + k) (2 + s) (by omega) liftW
      have hstage2k :
          finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW
              (DirectSum.lof ℂ ℕ (fun j : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) F j : Type)) (2 + k) W₀) =
            DirectSum.lof ℂ ℕ (fun j : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) W j : Type)) (2 + s) g2k := by
        have h := finiteBorelComplexGysin_apply_of_stage_general
          d e hle f hf hF hW (2 + k) W₀ (2 + s) (by omega)
        simpa [g2k, liftW] using h
      -- step 4: the Gysin lift from stage `s` to stage `2 + s`
      let a_s : Hc(borelApproximation F s, k) :=
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k s hk_s).symm a
      let g_s : (borelCohomology (ModuleCat.of ℂ ℂ) W s : Type) :=
        bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (e + s))
          (borelApproximation F s) (borelApproximation W s)
          (complexChartTauOrientation (d + s) (borelApproximation F s)).choose_spec.choose
          (complexChartTauOrientation (e + s) (borelApproximation W s)).choose_spec.choose
          (borelApproximationMap f hf s) k s (by omega) a_s
      let g_k_n : Hc(borelApproximation W (2 + s), s) :=
        bettiOrientedGysinPushforward ℂ (2 * (d + (2 + s))) (2 * (e + (2 + s)))
          (borelApproximation F (2 + s)) (borelApproximation W (2 + s))
          (complexChartTauOrientation (d + (2 + s))
            (borelApproximation F (2 + s))).choose_spec.choose
          (complexChartTauOrientation (e + (2 + s))
            (borelApproximation W (2 + s))).choose_spec.choose
          (borelApproximationMap f hf (2 + s)) k s (by omega) a_n
      have hgysin_pull :
          pull(finiteModelInclusion W s (2 + s) hs_n, s) g_k_n = g_s := by
        have h := bettiOrientedGysinPullback_finiteModelInclusion
          (D := F) (Y := W) (d := d) (e := e) (s := s) (t := 2 + s)
          hde hs_n f hf hF hW
          (fun m =>
            borelApproximationMap_smoothEmbedding_stage_real f hf hfemb hF hW m)
          (fun m x =>
            borelApproximationMap_smoothEmbedding_stage_real_apply f hf hfemb hF hW m x)
          (fun m =>
            borelApproximationMap_isImmersion_cast_stage hle f hf hfemb hF hW m)
          (fun {a b} hab => contMDiff_finiteModelInclusion_stage hW hab)
          (fun x => finiteModelInclusion_borelApproximationMap_comm f hf hs_n x)
          (range_borelApproximationMap_eq_preimage_finiteModelInclusion f hf hs_n)
          (borelApproximationMap_tangentRange_mapQ_bijective_cast_stage hle f hf hfemb hF hW
            hs_n)
          (by omega : k ≤ 2 * (d + s))
          (by omega : k ≤ 2 * (d + (2 + s))) a_n
        dsimp only [g_k_n, g_s, a_n, a_s] at h ⊢
        rw [lift_compat hs_n hk_s hk_n] at h
        exact h
      let g_s_lift : Hc(borelApproximation W (2 + s), s) :=
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) W s (2 + s) hs_n).symm g_s
      have hg_s_lift : g_s_lift = g_k_n := by
        apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) W s (2 + s) hs_n).injective
        change (borelStabilityEquiv (ModuleCat.of ℂ ℂ) W s (2 + s) hs_n)
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) W s (2 + s) hs_n).symm g_s) =
          (borelStabilityEquiv (ModuleCat.of ℂ ℂ) W s (2 + s) hs_n) g_k_n
        rw [LinearEquiv.apply_symm_apply, borelStabilityEquiv_apply]
        exact hgysin_pull.symm
      -- step 5: the stage projection formula
      have hproj_map :
          pull(borelApproximationMap f hf (2 + s), 2) projL_W_n = projL_F_n := by
        have hcomp : TopCat.ofHom (finiteModelProjectiveProjection F (2 + s)) =
            borelApproximationMap f hf (2 + s) ≫
              TopCat.ofHom (finiteModelProjectiveProjection W (2 + s)) := by
          ext x
          obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep x
          change finiteModelProjectiveProjection F (2 + s)
              (TauCeti.BalancedProduct.mk ℂˣ v y) =
            finiteModelProjectiveProjection W (2 + s)
              (borelApproximationMap f hf (2 + s)
                (TauCeti.BalancedProduct.mk ℂˣ v y))
          rw [borelApproximationMap_mk]
          exact finiteModelProjectiveProjection_mk_eq (F := F) (F' := W) (2 + s) v y (f y)
        rw [← TopCat.singularCohomologyMap_comp_apply]
        exact congrArg (fun φ => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) φ 2).hom (weightOneChernClass (2 + s)))
          hcomp.symm
      have hproj_formula :
          bettiOrientedGysinPushforward ℂ (2 * (d + (2 + s))) (2 * (e + (2 + s)))
              (borelApproximation F (2 + s)) (borelApproximation W (2 + s))
              (complexChartTauOrientation (d + (2 + s))
                (borelApproximation F (2 + s))).choose_spec.choose
              (complexChartTauOrientation (e + (2 + s))
                (borelApproximation W (2 + s))).choose_spec.choose
              (borelApproximationMap f hf (2 + s)) (2 + k) (2 + s) (by omega)
              (cup(borelApproximation F (2 + s), k, projL_F_n, a_n)) =
            cup(borelApproximation W (2 + s), s, projL_W_n, g_k_n) := by
        have h := bettiOrientedGysin_projection
          (d := 2 * (d + (2 + s))) (x := 2 * (e + (2 + s)))
          (D := borelApproximation F (2 + s))
          (X := borelApproximation W (2 + s))
          (oD := (complexChartTauOrientation (d + (2 + s))
            (borelApproximation F (2 + s))).choose_spec.choose)
          (oX := (complexChartTauOrientation (e + (2 + s))
            (borelApproximation W (2 + s))).choose_spec.choose)
          (k := k) (t := s)
          (borelApproximationMap f hf (2 + s))
          (by omega) (by omega) (by omega) projL_W_n a_n
        rw [hproj_map] at h
        simpa [g_k_n] using h
      have hg2k : g2k = cup(borelApproximation W (2 + s), s, projL_W_n, g_k_n) := by
        have h2 : g2k =
            bettiOrientedGysinPushforward ℂ (2 * (d + (2 + s))) (2 * (e + (2 + s)))
              (borelApproximation F (2 + s)) (borelApproximation W (2 + s))
              (complexChartTauOrientation (d + (2 + s))
                (borelApproximation F (2 + s))).choose_spec.choose
              (complexChartTauOrientation (e + (2 + s))
                (borelApproximation W (2 + s))).choose_spec.choose
              (borelApproximationMap f hf (2 + s)) (2 + k) (2 + s) (by omega) C_n := by
          change bettiOrientedGysinPushforward ℂ (2 * (d + (2 + s))) (2 * (e + (2 + s)))
              (borelApproximation F (2 + s)) (borelApproximation W (2 + s))
              (complexChartTauOrientation (d + (2 + s))
                (borelApproximation F (2 + s))).choose_spec.choose
              (complexChartTauOrientation (e + (2 + s))
                (borelApproximation W (2 + s))).choose_spec.choose
              (borelApproximationMap f hf (2 + s)) (2 + k) (2 + s) (by omega) liftW =
            bettiOrientedGysinPushforward ℂ (2 * (d + (2 + s))) (2 * (e + (2 + s)))
              (borelApproximation F (2 + s)) (borelApproximation W (2 + s))
              (complexChartTauOrientation (d + (2 + s))
                (borelApproximation F (2 + s))).choose_spec.choose
              (complexChartTauOrientation (e + (2 + s))
                (borelApproximation W (2 + s))).choose_spec.choose
              (borelApproximationMap f hf (2 + s)) (2 + k) (2 + s) (by omega) C_n
          rw [hliftW]
        rw [h2]
        exact hproj_formula
      -- step 6: evaluate the right hand side at stage `2 + s`
      have hstage_k :
          finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW
              (DirectSum.lof ℂ ℕ (fun j : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) F j : Type)) k a) =
            DirectSum.lof ℂ ℕ (fun j : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) W j : Type)) s g_s := by
        have h := finiteBorelComplexGysin_apply_of_stage_general
          d e hle f hf hF hW k a s hsdef
        simpa [g_s, a_s] using h
      have hb_s : pull(finiteModelInclusion W s (2 + s) hs_n, s) g_s_lift = g_s := by
        have h := LinearEquiv.apply_symm_apply
          (borelStabilityEquiv (ModuleCat.of ℂ ℂ) W s (2 + s) hs_n) g_s
        rw [borelStabilityEquiv_apply] at h
        exact h
      have hlamW := borelLambda_mul_of (Z := W) s g_s g_s_lift hb_s
      -- assemble the goal
      rw [hlam]
      change (finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW
          (DirectSum.lof ℂ ℕ (fun j : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) F j : Type)) (2 + k) W₀)) =
        borelLambda W ℂ *
          (finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW
            (DirectSum.lof ℂ ℕ (fun j : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F j : Type)) k a))
      rw [hstage2k, hg2k]
      change (DirectSum.lof ℂ ℕ (fun j : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) W j : Type)) (2 + s)
          (cup(borelApproximation W (2 + s), s, projL_W_n, g_k_n))) =
        borelLambda W ℂ *
          (finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW
            (DirectSum.lof ℂ ℕ (fun j : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F j : Type)) k a))
      rw [hstage_k]
      change (DirectSum.lof ℂ ℕ (fun j : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) W j : Type)) (2 + s)
          (cup(borelApproximation W (2 + s), s, projL_W_n, g_k_n))) =
        borelLambda W ℂ * (DirectSum.of (fun j : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) W j : Type)) s g_s)
      rw [hlamW]
      change (DirectSum.of (fun j : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) W j : Type)) (2 + s)
          (cup(borelApproximation W (2 + s), s, projL_W_n, g_k_n))) =
        DirectSum.of (fun j : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) W j : Type)) (2 + s)
          (cup(borelApproximation W (2 + s), s, projL_W_n, g_s_lift))
      rw [hg_s_lift]

end HodgeAtoms
