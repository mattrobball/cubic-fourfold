module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.integral_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_smul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
public import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.gysin_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_helpers
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.stage_cap_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.injective.exceptional_projective_bundle_power_pushforward.unit_fiber_power_integrals.top_fiber_integral_normalization.point_evaluation.api
import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass
import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClass
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.Topology.Category.TopPair

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open scoped DirectSum Manifold ContDiff

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- **Integration over the one-point stage.** The stage of dimension zero is one point with its
complex orientation; the virtual push forward of a class of a smooth projective variety to it, taken
with the fundamental class, is the integral of the class times the unit. -/
@[blueprint "virtual_borel_pushforward_point_stage"]
theorem virtualBorelPushforward_point_stage (Y : Over S) (t : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension t Y.hom] [IsProjective Y.hom]
    [T2Space (borelApproximation PUnit.{1} 0)] [CompactSpace (borelApproximation PUnit.{1} 0)]
    [ChartedSpace (Fin (2 * 0) → ℝ) (borelApproximation PUnit.{1} 0)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} 0) (Fin (2 * 0) → ℝ) (2 * 0))
    (ho : BorelStageComplexOrientation 0 o)
    (c : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (borelApproximation PUnit.{1} 0))
    (w : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) :
    (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} 0)).inv 0).hom
      (virtualBorelPushforward ℂ (2 * 0) (2 * t) o c
        (qToCHomology _ (2 * t) (rationalFundamentalClass t Y)) w 0) =
      tauCetiPoincarePairing t Y w 1 •
        (1 : OrdinaryCohomologyRing (borelApproximation PUnit.{1} 0) ℂ) 0 := by
  classical
  -- The stage is a point: transport the needed structure from complex projective space of
  -- dimension zero along the finite-model projection, which is a homeomorphism.
  have e : ↥(borelApproximation PUnit.{1} 0) ≃ₜ TauCeti.ComplexProjectiveSpace 0 :=
    IsHomeomorph.homeomorph _ (finiteModelProjectiveProjection_point_isHomeomorph 0)
  have : Nonempty ↥(borelApproximation PUnit.{1} 0) :=
    ⟨e.symm (Classical.arbitrary (TauCeti.ComplexProjectiveSpace 0))⟩
  have : Subsingleton ↥(borelApproximation PUnit.{1} 0) :=
    ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
  have : PathConnectedSpace ↥(borelApproximation PUnit.{1} 0) := e.symm.pathConnectedSpace
  have : PathConnectedSpace ↥(TopCat.of (borelApproximation PUnit.{1} 0)) :=
    inferInstanceAs (PathConnectedSpace ↥(borelApproximation PUnit.{1} 0))
  obtain ⟨x₀⟩ := ‹Nonempty ↥(borelApproximation PUnit.{1} 0)›
  simp only [Nat.mul_zero]
  -- Both sides are `ℂ`-linear in `w`; the only interesting case is a pure class in degree `2 * t`.
  induction w using DirectSum.induction_on with
  | zero =>
      have hv : virtualBorelPushforward ℂ 0 (2 * t) o c
          (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y))
          (0 : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) = 0 := by
        obtain ⟨L, hL⟩ := virtualBorelPushforward_linear ℂ 0 (2 * t) o c
          (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y))
        rw [← hL (0 : OrdinaryCohomologyRing (ComplexPoint Y) ℂ), map_zero]
      rw [hv, DFinsupp.zero_apply, map_zero, tauCetiPoincarePairing_apply,
        zero_mul, map_zero, map_zero, zero_smul]
  | add w₁ w₂ ih₁ ih₂ =>
      have hv : virtualBorelPushforward ℂ 0 (2 * t) o c
          (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y))
          (w₁ + w₂) =
          virtualBorelPushforward ℂ 0 (2 * t) o c
            (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y)) w₁ +
          virtualBorelPushforward ℂ 0 (2 * t) o c
            (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y)) w₂ :=
        virtualBorelPushforward_add ℂ 0 (2 * t) o c
          (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y)) w₁ w₂
      rw [hv, DFinsupp.add_apply,
        map_add ((HomologicalComplex.homologyMap
          ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} 0)).inv 0).hom),
        map_add (tauCetiPoincarePairing t Y) w₁ w₂,
        LinearMap.add_apply, add_smul, ih₁, ih₂]
  | of j x =>
      by_cases hj : j = 2 * t
      · subst hj
        rw [show Exists.choose (betti_hc_cochain_comparison ℂ)
            (borelApproximation PUnit.{1} 0) =
            bettiHcCochainIso ℂ (borelApproximation PUnit.{1} 0) from
          chosen_betti_hc_cochain_comparison_eq ℂ (borelApproximation PUnit.{1} 0)]
        -- The virtual pushforward of a pure class in top degree.
        set y : Homology ℂ (TopCat.of (borelApproximation PUnit.{1} 0)) 0 :=
          homologyMap ℂ 0 c
            (((TopCat.of (ComplexPoint Y)).singularCap ℂ
              (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * t) 0 (2 * t) (Nat.add_zero (2 * t)) x).hom
              (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y)))
        have htu : (ModuleCat.of ℂ ℂ : ModuleCat ℂ) = 𝟙_ (ModuleCat ℂ) := rfl
        have hv' : virtualBorelPushforward ℂ 0 (2 * t) o c
            (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y))
            (DirectSum.of (fun j => ((TopCat.of (ComplexPoint Y)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) (2 * t) x) =
            DirectSum.of (fun k => ↥(Cohomology ℂ (TopCat.of (borelApproximation PUnit.{1} 0)) k)) 0
              (poincareDual ℂ 0 (borelApproximation PUnit.{1} 0) o 0 (Nat.zero_le 0) y) := by
          have h := virtualBorelPushforward_of_remaining
            (X := TopCat.of (ComplexPoint Y)) (B := borelApproximation PUnit.{1} 0)
            (b := 0) o c (v := 2 * t) (i := 2 * t) (r := 0)
            (Nat.add_zero (2 * t)) (Nat.zero_le 0)
            (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t)
              (rationalFundamentalClass t Y)) x
          simpa [y] using h
        rw [hv', DirectSum.of_eq_same]
        set E : (TopCat.of (borelApproximation PUnit.{1} 0)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0 :=
          cohomologyModelInvFun ℂ (TopCat.of (borelApproximation PUnit.{1} 0)) 0
            (poincareDual ℂ 0 (borelApproximation PUnit.{1} 0) o 0 (Nat.zero_le 0) y)
        change E = tauCetiPoincarePairing t Y
          (DirectSum.of (fun n => ((TopCat.of (ComplexPoint Y)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * t) x) 1 •
            (1 : OrdinaryCohomologyRing (borelApproximation PUnit.{1} 0) ℂ) 0
        -- Step d/e: the fundamental class of the stage is the positive point class, and its
        -- augmentation is one.
        have hB : coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o =
            (TauCeti.singularHomology₀Section (ModuleCat.of ℂ ℂ) x₀).hom 1 := by
          let Btop : TopCat := TopCat.of (borelApproximation PUnit.{1} 0)
          let CP0 := TauCeti.ComplexProjectiveSpace 0
          let Ctop : TopCat := TopCat.of CP0
          let p : Btop ⟶ Ctop := TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 0)
          letI : ChartedSpace (Fin (2 * 0) → ℝ) CP0 := complexChartRealCharts 0 CP0
          let oCP : TauCeti.HomologicalOrientation CP0 (Fin (2 * 0) → ℝ) (2 * 0) :=
            complexChartTauOrientationData 0 CP0
          let zB : Homology ℤ Btop 0 :=
            (TauCeti.uliftIntHomologyIso Btop 0).hom
              (o.fundamentalClass (Module.finrank_fin_fun ℝ))
          let zCP : Homology ℤ Ctop 0 :=
            (TauCeti.uliftIntHomologyIso Ctop 0).hom
              (oCP.fundamentalClass (Module.finrank_fin_fun ℝ))
          -- The pushed-forward integral fundamental class of the stage is the complex
          -- fundamental class of `ℂP⁰`.
          have hpz : homologyMap ℤ 0 p zB = zCP := by
            let γ : ((TopCat.toSSet.obj Ctop).homology
                (ModuleCat.of ℤ (ULift.{0} ℤ)) 0 : ModuleCat.{0} ℤ) :=
              (TauCeti.uliftIntHomologyIso Ctop 0).inv (homologyMap ℤ 0 p zB)
            have hγmap : (TauCeti.uliftIntHomologyIso Ctop 0).hom γ =
                homologyMap ℤ 0 p zB := by
              dsimp [γ]
              exact (TauCeti.uliftIntHomologyIso Ctop 0).inv_hom_id_apply
                (homologyMap ℤ 0 p zB)
            have hγ : γ = oCP.fundamentalClass (Module.finrank_fin_fun ℝ) := by
              refine eq_fundamentalClass_of_relativeHomologyProjection (n := 0) oCP γ ?_
              intro x
              have hφ : chartAt (Fin 0 → ℂ) x ∈
                  IsManifold.maximalAtlas 𝓘(ℂ, Fin 0 → ℂ) ω CP0 :=
                IsManifold.chart_mem_maximalAtlas x
              have hx : x ∈ (chartAt (Fin 0 → ℂ) x).source := mem_chart_source _ x
              have hL := borelStageComplexOrientation_apply 0 o ho x
                (chartAt (Fin 0 → ℂ) x) hφ hx
              have hR := complexChartTauOrientationData_spec 0 CP0 x
                (chartAt (Fin 0 → ℂ) x) hφ hx
              rw [hγmap]
              exact hL.trans hR.symm
            have hγ' := congrArg (TauCeti.uliftIntHomologyIso Ctop 0).hom hγ
            rwa [hγmap] at hγ'
          -- The augmentation of the integral fundamental class of the stage is one.
          have hεzB : (Btop.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom zB = 1 := by
            have hnat : (Btop.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom zB =
                (Ctop.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom
                  (homologyMap ℤ 0 p zB) := by
              have h := TauCeti.singularHomologyMap_singularHomology₀ε
                (C := ModuleCat.{0} ℤ) (R := ModuleCat.of ℤ ℤ) p
              have happ := congrArg (fun m : Homology ℤ Btop 0 ⟶ ModuleCat.of ℤ ℤ =>
                m.hom zB) h
              have h1 : (Ctop.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom
                    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
                      (ModuleCat.of ℤ ℤ)).map p).hom zB)
                  = (Btop.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom zB := by
                simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, Function.comp_apply] using happ
              exact h1.symm
            rw [hnat, hpz]
            -- The same holds for the complex fundamental class of `ℂP⁰`, using its
            -- complex-chart orientation.
            have hεCP : (Ctop.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom zCP = 1 := by
              let yCP : CP0 := e x₀
              let φc : ℤ →+* ℂ := Int.castRingHom ℂ
              let εz : ℤ := (Ctop.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom zCP
              have hsection : zCP = εz •
                  (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) yCP).hom 1 := by
                rw [← int_smul_eq_zsmul]
                exact TauCeti.singularHomology₀_eq_smul_singularHomology₀Section
                  (k := ℤ) (X := Ctop) yCP zCP
              have hcc_expand :
                  (generalChainCoefficientChange.1 φc).2.2.2.1 Ctop 0 zCP =
                    εz • (TauCeti.singularHomology₀Section (ModuleCat.of ℂ ℂ) yCP).hom 1 := by
                rw [hsection, map_zsmul, vertex_coefficientChange φc Ctop yCP]
                simp
              have hCoeffCP := coefficientFundamentalClass_value ℂ 0 CP0 oCP
              have hEps := coefficientFundamentalClass_complexChart_zero_epsilon (D := CP0)
              change coefficientFundamentalClass ℂ 0 CP0 oCP =
                  (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 Ctop 0 zCP
                at hCoeffCP
              rw [hCoeffCP, hcc_expand, map_zsmul] at hEps
              have hsec1 : Ctop.singularHomology₀ε (ModuleCat.of ℂ ℂ)
                  (TauCeti.singularHomology₀Section (ModuleCat.of ℂ ℂ) yCP 1) = 1 :=
                TauCeti.singularHomology₀Section_singularHomology₀ε_apply ℂ Ctop
                  (ModuleCat.of ℂ ℂ) yCP 1
              rw [hsec1] at hEps
              have hcast : (εz : ℂ) = 1 := by
                simpa only [zsmul_eq_mul, mul_one] using hEps
              exact_mod_cast hcast
            exact hεCP
          have hzB : zB = (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) x₀).hom 1 := by
            let εz : ℤ := (Btop.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom zB
            have h : zB = εz •
                (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) x₀).hom 1 := by
              rw [← int_smul_eq_zsmul]
              exact TauCeti.singularHomology₀_eq_smul_singularHomology₀Section
                (k := ℤ) (X := Btop) x₀ zB
            rw [show εz = 1 from hεzB] at h
            simpa only [one_smul] using h
          have hcoeff : coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o =
              (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 Btop 0 zB := by
            simpa only [Btop, zB] using coefficientFundamentalClass_value ℂ 0
              (borelApproximation PUnit.{1} 0) o
          change coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o =
            (TauCeti.singularHomology₀Section (ModuleCat.of ℂ ℂ) x₀).hom 1
          rw [hcoeff, hzB, vertex_coefficientChange (Int.castRingHom ℂ) Btop x₀, map_one]
        have hεB : (TopCat.of (borelApproximation PUnit.{1} 0)).singularHomology₀ε
            (ModuleCat.of ℂ ℂ)
            (coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o) = 1 := by
          rw [hB]
          exact TauCeti.singularHomology₀Section_singularHomology₀ε_apply ℂ
            (TopCat.of (borelApproximation PUnit.{1} 0)) (ModuleCat.of ℂ ℂ) x₀ 1
        -- Step b: capping the inverse comparison of the Poincaré dual with `[B]` gives `y`.
        have hcap : ((TopCat.of (borelApproximation PUnit.{1} 0)).singularCap ℂ
            (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 0 0 0 (by omega)
            E).hom (coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o) = y := by
          change ((TopCat.of (borelApproximation PUnit.{1} 0)).singularCap ℂ
              (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 0 0 0 (by omega)
              (cohomologyModelInvFun ℂ (TopCat.of (borelApproximation PUnit.{1} 0)) 0
                (poincareDual ℂ 0 (borelApproximation PUnit.{1} 0) o 0 (Nat.zero_le 0) y))).hom
              (coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o) = y
          have h1 := tauCap_eInv_poincareDual_capFundamentalClass ℂ 0
            (borelApproximation PUnit.{1} 0) o 0 (Nat.zero_le 0) y
          have h2 : ((TopCat.of (borelApproximation PUnit.{1} 0)).singularCap ℂ
              (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 0 0 0 (by omega)
              (cohomologyModelInvFun ℂ (TopCat.of (borelApproximation PUnit.{1} 0)) 0
                (poincareDual ℂ 0 (borelApproximation PUnit.{1} 0) o 0 (Nat.zero_le 0) y))).hom
              (coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o) =
              capFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o 0 0 (by omega)
                (poincareDual ℂ 0 (borelApproximation PUnit.{1} 0) o 0 (Nat.zero_le 0) y) := by
            exact h1
          have hPD : capFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o 0 0 (by omega)
              (poincareDual ℂ 0 (borelApproximation PUnit.{1} 0) o 0 (Nat.zero_le 0) y) = y := by
            rw [capFundamentalClass_standard]
            simpa only [eq_mp_eq_cast, Nat.sub_zero] using poincareDual_spec ℂ 0
              (borelApproximation PUnit.{1} 0) o 0 (Nat.zero_le 0) y
          exact h2.trans hPD
        -- Step c: the value of `E` at `x₀` is the augmentation of `y`.
        have hEval : TauCeti.singularCohomologyZeroEval x₀ E =
            (TopCat.of (borelApproximation PUnit.{1} 0)).singularHomology₀ε
              (ModuleCat.of ℂ ℂ) y := by
          have hcomp := TopCat.singularCap_comp_singularHomology₀ε (C := ModuleCat.{0} ℂ)
            (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.of (borelApproximation PUnit.{1} 0)) ℂ 0 (by omega) E
          have hcomp' : ((TopCat.of (borelApproximation PUnit.{1} 0)).singularCap ℂ
              (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 0 0 0 (by omega)
              E) ≫ (TopCat.of (borelApproximation PUnit.{1} 0)).singularHomology₀ε
                (ModuleCat.of ℂ ℂ) =
              (TopCat.of (borelApproximation PUnit.{1} 0)).singularKronecker ℂ 0 E := by
            simpa only [show (λ_ (ModuleCat.of ℂ ℂ)).inv = (ρ_ (ModuleCat.of ℂ ℂ)).inv
              from unitors_inv_equal, show (λ_ (ModuleCat.of ℂ ℂ)).hom =
                (ρ_ (ModuleCat.of ℂ ℂ)).hom from unitors_equal] using hcomp
          have hkr : ((TopCat.of (borelApproximation PUnit.{1} 0)).singularKronecker ℂ 0 E).hom
              (coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o) =
              (TopCat.of (borelApproximation PUnit.{1} 0)).singularHomology₀ε
                (ModuleCat.of ℂ ℂ) y := by
            have happ := congrArg (fun m : Homology ℂ (TopCat.of (borelApproximation PUnit.{1} 0)) 0 ⟶
                ModuleCat.of ℂ ℂ => m.hom
                  (coefficientFundamentalClass ℂ 0 (borelApproximation PUnit.{1} 0) o)) hcomp'
            simpa [ModuleCat.hom_comp, LinearMap.comp_apply, Function.comp_apply, hcap]
              using happ.symm
          rw [TauCeti.singularCohomologyZeroEval_apply, ModuleCat.hom_comp,
            LinearMap.comp_apply]
          have hsec : (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat ℂ)) x₀).hom 1 =
              (TauCeti.singularHomology₀Section (ModuleCat.of ℂ ℂ) x₀).hom 1 := rfl
          rw [hsec, ← hB]
          exact hkr
        -- Step e: compute the augmentation of `y` as the Poincaré pairing of `x` with `1`.
        have hεy : (TopCat.of (borelApproximation PUnit.{1} 0)).singularHomology₀ε
            (ModuleCat.of ℂ ℂ) y =
            tauCetiPoincarePairing t Y
              (DirectSum.of (fun n => ((TopCat.of (ComplexPoint Y)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * t) x) 1 := by
          set w0 : Homology ℂ (TopCat.of (ComplexPoint Y)) 0 :=
            (((TopCat.of (ComplexPoint Y)).singularCap ℂ
              (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * t) 0 (2 * t) (Nat.add_zero (2 * t)) x).hom
              (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t)
                (rationalFundamentalClass t Y)))
          -- Naturality of the augmentation along `c`.
          have hnat : (TopCat.of (borelApproximation PUnit.{1} 0)).singularHomology₀ε
              (ModuleCat.of ℂ ℂ) y =
              (TopCat.of (ComplexPoint Y)).singularHomology₀ε (ModuleCat.of ℂ ℂ) w0 := by
            dsimp [y]
            have h := TauCeti.singularHomologyMap_singularHomology₀ε
              (C := ModuleCat.{0} ℂ) (R := ModuleCat.of ℂ ℂ) c
            have happ := congrArg (fun m : Homology ℂ (TopCat.of (ComplexPoint Y)) 0 ⟶
              ModuleCat.of ℂ ℂ => m.hom w0) h
            have h1 : ((TopCat.of (borelApproximation PUnit.{1} 0)).singularHomology₀ε
                  (ModuleCat.of ℂ ℂ)).hom
                  ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 0).obj
                    (ModuleCat.of ℂ ℂ)).map c).hom w0)
                = ((TopCat.of (ComplexPoint Y)).singularHomology₀ε
                    (ModuleCat.of ℂ ℂ)).hom w0 := by
              simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, Function.comp_apply] using happ
            simpa only [AlgebraicTopology.Singular.homologyMap] using h1
          rw [hnat]
          -- The augmentation of the cap is the Kronecker pairing.
          have hcompY := TopCat.singularCap_comp_singularHomology₀ε (C := ModuleCat.{0} ℂ)
            (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.of (ComplexPoint Y)) ℂ (2 * t)
            (by omega) x
          have hcompY' : ((TopCat.of (ComplexPoint Y)).singularCap ℂ
              (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              (2 * t) 0 (2 * t) (by omega) x) ≫
              (TopCat.of (ComplexPoint Y)).singularHomology₀ε (ModuleCat.of ℂ ℂ) =
              (TopCat.of (ComplexPoint Y)).singularKronecker ℂ (2 * t) x := by
            simpa only [show (λ_ (ModuleCat.of ℂ ℂ)).inv = (ρ_ (ModuleCat.of ℂ ℂ)).inv
              from unitors_inv_equal, show (λ_ (ModuleCat.of ℂ ℂ)).hom =
                (ρ_ (ModuleCat.of ℂ ℂ)).hom from unitors_equal] using hcompY
          have hεcap : (TopCat.of (ComplexPoint Y)).singularHomology₀ε (ModuleCat.of ℂ ℂ) w0 =
              ((TopCat.of (ComplexPoint Y)).singularKronecker ℂ (2 * t) x).hom
                (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t)
                  (rationalFundamentalClass t Y)) := by
            have happ := congrArg (fun m : Homology ℂ (TopCat.of (ComplexPoint Y)) (2 * t) ⟶
                ModuleCat.of ℂ ℂ => m.hom
                  (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t)
                    (rationalFundamentalClass t Y))) hcompY'
            rw [ModuleCat.hom_comp] at happ
            change (TopCat.of (ComplexPoint Y)).singularHomology₀ε (ModuleCat.of ℂ ℂ)
                (((TopCat.of (ComplexPoint Y)).singularCap ℂ
                  (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
                  (2 * t) 0 (2 * t) (by omega) x).hom
                  (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t)
                    (rationalFundamentalClass t Y))) =
                ((TopCat.of (ComplexPoint Y)).singularKronecker ℂ (2 * t) x).hom
                  (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t)
                    (rationalFundamentalClass t Y)) at happ
            simpa [w0] using happ
          rw [hεcap]
          rw [← rationalToKHomology_complex_apply (TopCat.of (ComplexPoint Y)) (2 * t)
            (rationalFundamentalClass t Y)]
          rw [← mixedKroneckerPairing_apply ℂ (TopCat.of (ComplexPoint Y)) (2 * t) x
            (rationalFundamentalClass t Y)]
          -- Simplify the Poincaré pairing to the integration of the comparison class.
          rw [tauCetiPoincarePairing_apply, mul_one]
          rw [DirectSum.lmap_of]
          rw [← DirectSum.lof_eq_of (R := ℂ)]
          exact (integration_lof_complexBettiCompare t Y x).symm
        -- Assemble.
        rw [TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ E,
          hEval, hεy]
        have hone : (1 : OrdinaryCohomologyRing (borelApproximation PUnit.{1} 0) ℂ) 0 =
            (TopCat.of (borelApproximation PUnit.{1} 0)).singularCohomologyZeroOne := by
          rw [one_ordinaryCohomologyRing]
          rw [DirectSum.of_eq_same]
        rw [hone]
      · have hv := virtualBorelPushforward_of (K := ℂ) 0 (2 * t) o c
          (qToCHomology (TopCat.of (ComplexPoint Y)) (2 * t) (rationalFundamentalClass t Y)) j x
        have hneg : ¬ (j ≤ 2 * t ∧ 2 * t - j ≤ 0) := fun ⟨h1, h2⟩ => hj (by omega)
        rw [hv, dite_eq_right hneg, DFinsupp.zero_apply, map_zero,
          tauCetiPoincarePairing_apply, mul_one]
        have h1 : (DirectSum.lmap (fun n => (complexBettiCompare (TopCat.of (ComplexPoint Y)) n).toLinearMap)
            (DirectSum.of _ j x)) (2 * t) = 0 := by
          rw [DirectSum.lmap_apply, DirectSum.of_apply, dite_eq_right hj, map_zero]
        rw [integration_eq_mixedKroneckerPairing, h1]
        simp only [map_zero, LinearMap.zero_apply, zero_smul]

end HodgeAtoms
