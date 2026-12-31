module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.setup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.convolution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ample_degree_represented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.extend_homogeneous_basis
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Interval

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

namespace HodgeAtoms

/-- The divisor equation and the string equation in a common homogeneous
basis for an arbitrary line bundle, including vanishing first Chern class. -/
theorem exists_line_divisor_basis (Z : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom]
    [T2Space (ComplexPoint Z.over)] [SecondCountableTopology (ComplexPoint Z.over)]
    (detN : InvertibleSheaf Z.scheme)
    (ρ_C : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (heq : ρ_C = DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)))
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Z.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2
        ((integralCoefficientMap (TopCat.of (ComplexPoint Z.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z.over)) 2).hom
            (algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) detN))))) :
    let D := effectiveNumericalCurveClasses Z.structureMap
    let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
    let ρd (d : D) := degreeOnNumericalQuotient Z.over.hom detN d.val
    ∃ (N_b : ℕ) (b : Module.Basis (Fin N_b) ℂ H) (deg : Fin N_b → ℕ)
      (B_pair : H ≃ₗ[ℂ] Module.Dual ℂ H)
      (cor : D → ℕ → List H → Module.Dual ℂ H)
      (u r₀ : Fin N_b) (δ : D → ℂ) (N_op : H →ₗ[ℂ] H) (ηr_coeff : ℂ),
      OrdinaryFundamentalSolutionInputs Z B_pair cor ∧
      b u = 1 ∧ deg u = 0 ∧ Even (deg r₀) ∧
      (∀ t, ∃ c : ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
        b t = DirectSum.of
          (fun n : ℕ => ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (deg t) c) ∧
      (∀ t d (P : Fin N_b →₀ ℕ) k,
        ((P u : ℂ) + 1) • basisSolution Z B_pair cor b deg t (d, P + Finsupp.single u 1) k =
          if k = 0 then 0 else basisSolution Z B_pair cor b deg t (d, P) (k - 1)) ∧
      (∀ t d (P : Fin N_b →₀ ℕ) k,
        ((P r₀ : ℂ) + 1) • basisSolution Z B_pair cor b deg t (d, P + Finsupp.single r₀ 1) k =
          δ d • basisSolution Z B_pair cor b deg t (d, P) k +
            if k = 0 then 0 else N_op (basisSolution Z B_pair cor b deg t (d, P) (k - 1))) ∧
      (ηr_coeff ≠ 0 → deg r₀ = 2) ∧
      (∀ d : D, -(ρd d : ℂ) = δ d * ηr_coeff) ∧
      (∀ (i : ℕ) (x : H), (ηr_coeff ^ i) • ((N_op ^ i) x) = ((-1 : ℂ) ^ i) • (ρ_C ^ i * x)) := by
  dsimp only
  let D := effectiveNumericalCurveClasses Z.structureMap
  let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
  let ρd (d : D) := degreeOnNumericalQuotient Z.over.hom detN d.val
  let ρ_Z := algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) detN
  let ρ_Q : (TopCat.of (ComplexPoint Z.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (integralCoefficientMap (TopCat.of (ComplexPoint Z.over)) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z.over)) 2).hom ρ_Z)
  have hρ_C_eq : ρ_C = DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)))
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Z.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2 ρ_Q) := heq
  obtain ⟨B_pair, cor, hIn⟩ := ordinaryFSInputsExist Z
  by_cases hρ0 : ρ_C = 0
  · -- Case `ρ_C = 0`: then `ρ_Q = 0`, so `ρd d = 0` for all `d`, and the string relation suffices.
    have hρ_Q0 : ρ_Q = 0 := by
      have h1 : DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Z.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)) 2 ρ_Q) = 0 := by
        have h2 := hρ_C_eq.symm.trans hρ0
        rwa [DirectSum.map_of] at h2
      have h3 : rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)) 2 ρ_Q = 0 :=
        DirectSum.of_injective 2 (h1.trans (map_zero _).symm)
      exact HodgeAtoms.Stack.rationalToComplexCohomology_injective'
        (TopCat.of (ComplexPoint Z.over)) 2 (h3.trans (map_zero _).symm)
    have hρd0 : ∀ d : D, ρd d = 0 := by
      intro d
      unfold ρd
      have : IsLocallyNoetherian Z.over.left := inferInstanceAs (IsLocallyNoetherian Z.scheme)
      have : LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Z.structureMap)
      obtain ⟨α, hα⟩ := QuotientAddGroup.mk'_surjective
        (⨅ L : InvertibleSheaf Z.scheme, (oneCyclePairing Z.over.hom L).ker) d.val
      have hnd := numericalPairingDegreeRational Z.over (TopologicalSpace.dim Z.over.left) detN α
      dsimp only at hnd
      have hρQ_det : ((integralCoefficientMap (TopCat.of (ComplexPoint Z.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z.over)) 2).hom
            (algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) detN))) = 0 := by
        exact hρ_Q0
      rw [hρQ_det] at hnd
      have hkron := mixedKroneckerPairing_rat_apply (TopCat.of (ComplexPoint Z.over)) 2 0
        (((projectiveCycleClass Z.over 1).toAddMonoidHom.comp
          (((TensorProduct.mk ℤ ℚ (Chow.ChowGroup Z.over.left 1)) 1).toAddMonoidHom.comp
            (cycleClass.comp (AddSubgroup.inclusion
              (show oneCycleGroup Z.scheme ≤ cyclesOfDimension Z.scheme 1 from
                fun _ hZ => mem_cyclesOfDimension_iff.mpr
                  (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))))) α)
      have h0eq : (0 : ℚ) = ((oneCyclePairing Z.over.hom detN α : ℤ) : ℚ) := by
        rw [← hnd]
        have h0k : (0 : ℚ) = (((TopCat.of (ComplexPoint Z.over)).singularKronecker
            (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 0).hom
          (((projectiveCycleClass Z.over 1).toAddMonoidHom.comp
            (((TensorProduct.mk ℤ ℚ (Chow.ChowGroup Z.over.left 1)) 1).toAddMonoidHom.comp
              (cycleClass.comp (AddSubgroup.inclusion
                (show oneCycleGroup Z.scheme ≤ cyclesOfDimension Z.scheme 1 from
                  fun _ hZ => mem_cyclesOfDimension_iff.mpr
                    (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))))) α)) := by
          rw [map_zero]
          rfl
        exact h0k.trans hkron.symm
      have hpair0 : oneCyclePairing Z.over.hom detN α = 0 := by exact_mod_cast h0eq.symm
      have hmk := degreeOnNumericalQuotient_mk Z.over.hom detN α
      rw [hα, hpair0] at hmk
      exact hmk
    obtain ⟨N_b, b, deg, u, hbu, hdu, hb⟩ := exists_homogeneousBasis_with_one Z
    refine ⟨N_b, b, deg, B_pair, cor, u, u, fun _ => 0, LinearMap.id, 0, hIn, hbu, hdu,
      hdu ▸ Even.zero, hb,
      fun t d P k => basisSolution_string Z b deg hb B_pair cor hIn u hbu hdu t d P k,
      fun t d P k => by
        rw [zero_smul, zero_add]
        have h := basisSolution_string Z b deg hb B_pair cor hIn u hbu hdu t d P k
        simpa using h,
      fun h => absurd rfl h,
      fun d => by
        change -(ρd d : ℂ) = 0 * 0
        rw [hρd0 d]
        simp,
      fun i x => by
        cases i with
        | zero => simp
        | succ i => simp [hρ0]⟩
  · -- Case `ρ_C ≠ 0`: extend `[1, ρ_C]` to a homogeneous basis and use `basisSolution_divisor`.
    let V : ℕ → Type := fun n =>
      ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
    obtain ⟨M_b, bH, _⟩ := bulkExistsHomogeneousBasis Z
    have : FiniteDimensional ℂ H := Module.Finite.of_basis bH
    have : Nonempty (ComplexPoint Z.over) := inferInstance
    have h1ne : (1 : H) ≠ 0 := by
      intro h10
      have h10' : (DirectSum.of V 0
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z.over)))) = 0 := by
        rw [← one_ordinaryCohomologyRing (ComplexPoint Z.over)]
        exact h10
      have hu := DirectSum.of_injective (β := V) 0 (h10'.trans (map_zero _).symm)
      obtain ⟨x⟩ := (inferInstance : Nonempty (ComplexPoint Z.over))
      have hev := congrArg (TauCeti.singularCohomologyZeroEval x) hu
      simp at hev
    let v2 : Fin 2 → DirectSum ℕ V := ![1, ρ_C]
    let d2 : Fin 2 → ℕ := ![0, 2]
    have hv2_homog : ∀ j : Fin 2, ∃ a : V (d2 j), v2 j = DirectSum.of V (d2 j) a := by
      intro j
      fin_cases j
      · exact ⟨TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z.over)),
          one_ordinaryCohomologyRing (ComplexPoint Z.over)⟩
      · refine ⟨rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)) 2 ρ_Q, ?_⟩
        change ρ_C = DirectSum.of V 2 (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)) 2 ρ_Q)
        have h := hρ_C_eq
        rw [DirectSum.map_of] at h
        exact h
    have hv2_li : LinearIndependent ℂ v2 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • (1 : H) + c 1 • ρ_C = 0 := by
        simpa [Fin.sum_univ_two, v2] using hc
      have hc0 : c 0 = 0 := by
        obtain ⟨a0, ha0⟩ := hv2_homog 0
        obtain ⟨a2, ha2⟩ := hv2_homog 1
        change (1 : H) = DirectSum.of V 0 a0 at ha0
        change ρ_C = DirectSum.of V 2 a2 at ha2
        have hsum' : c 0 • DirectSum.of V 0 a0 + c 1 • DirectSum.of V 2 a2 = 0 := by
          rw [← ha0, ← ha2]
          exact hsum
        have hcomp := congrArg (fun x : DirectSum ℕ V => x 0) hsum'
        change c 0 • (DirectSum.of V 0 a0) 0 + c 1 • (DirectSum.of V 2 a2) 0 = 0 at hcomp
        rw [DirectSum.of_eq_same 0 a0, DirectSum.of_eq_of_ne 2 0 a2 (by decide), smul_zero,
          add_zero] at hcomp
        have ha0ne : a0 ≠ 0 := fun h => h1ne (by rw [ha0, h]; exact map_zero (DirectSum.of V 0))
        exact (smul_eq_zero.mp hcomp).resolve_right ha0ne
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right hρ0
      intro j
      fin_cases j
      · exact hc0
      · exact hc1
    obtain ⟨L', h1L', b, deg, hb, hbv, hbd⟩ :=
      exists_homogeneousBasis_extending (K := ℂ) (V := V) 1 v2 d2 hv2_homog hv2_li
    let emb : Fin 2 ↪ Fin (L' + 1) := Fin.castLEEmb (Nat.add_le_add_right h1L' 1)
    let u : Fin (L' + 1) := emb 0
    let r₀ : Fin (L' + 1) := emb 1
    have hbu : b u = 1 := hbv 0
    have hdu : deg u = 0 := hbd 0
    have hbr' : b r₀ = ρ_C := hbv 1
    have hbr : b r₀ = DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)))
        (DirectSum.of _ 2 ρ_Q) := hbr'.trans hρ_C_eq
    have hdr : deg r₀ = 2 := hbd 1
    have hδ : ∀ d : D, ∀ β ∈ representedStableMapHomologyClasses Z.over d,
        ((TopCat.of (ComplexPoint Z.over)).singularKronecker
          (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ_Q).hom
            ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
              (TopCat.of (ComplexPoint Z.over)) 2
              (HodgeAtoms.IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint Z.over)) 2 β)) = (ρd d : ℚ) := by
      intro d β hβ
      have : IsLocallyNoetherian Z.over.left := inferInstanceAs (IsLocallyNoetherian Z.scheme)
      have : LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Z.structureMap)
      have : LocallyOfFiniteType (CategoryTheory.Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
        inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
      obtain ⟨n, F, hF⟩ := hβ
      have hcl := numericalPairingStableMapCycleClass Z.over (TopologicalSpace.dim Z.over.left) F
      have hnd := numericalPairingDegreeRational Z.over (TopologicalSpace.dim Z.over.left) detN
        (markedMapPointImageCycle Z.over.hom F.toStableMap.obj)
      dsimp only at hnd
      rw [hcl] at hnd
      have hkron := mixedKroneckerPairing_rat_apply (TopCat.of (ComplexPoint Z.over)) 2
        ρ_Q
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (ComplexPoint Z.over)) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison
            (TopCat.of (ComplexPoint Z.over)) 2 β))
      rw [← hkron]
      have hρQ_eq : ρ_Q = (integralCoefficientMap (TopCat.of (ComplexPoint Z.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z.over)) 2).hom
            (algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) detN)) := by
        rfl
      rw [hρQ_eq, hnd]
      unfold ρd
      have hmk := degreeOnNumericalQuotient_mk Z.over.hom detN
        (markedMapPointImageCycle Z.over.hom F.toStableMap.obj)
      have h3 : QuotientAddGroup.mk'
          (⨅ B : InvertibleSheaf Z.scheme, (oneCyclePairing Z.over.hom B).ker)
          (markedMapPointImageCycle Z.over.hom F.toStableMap.obj) = d.1 := hF
      rw [h3] at hmk
      rw [← hmk]
    have hδ0 : (ρd 0 : ℚ) = 0 := by
      unfold ρd
      change ((degreeOnNumericalQuotient Z.over.hom detN 0 : ℤ) : ℚ) = 0
      rw [map_zero, Int.cast_zero]
    have hmul_pow : ∀ (i : ℕ) (x : H), ((LinearMap.mulLeft ℂ ρ_C) ^ i) x = ρ_C ^ i * x := by
      intro i
      induction i with
      | zero => intro x; simp
      | succ i ih =>
        intro x
        rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, ← mul_assoc, ← pow_succ]
    refine ⟨L' + 1, b, deg, B_pair, cor, u, r₀, fun d => (ρd d : ℂ), LinearMap.mulLeft ℂ ρ_C, -1,
      hIn, hbu, hdu, hdr ▸ even_two, hb,
      fun t d P k => basisSolution_string Z b deg hb B_pair cor hIn u hbu hdu t d P k,
      fun t d P k => by
        have h := basisSolution_divisor Z b deg hb B_pair cor hIn u hbu hdu r₀ hdr ρ_Q hbr
          (fun d => (ρd d : ℚ)) hδ hδ0 t d P k
        simpa [hbr'] using h,
      fun _ => hdr,
      fun d => by ring,
      fun i x => by rw [hmul_pow]⟩

end HodgeAtoms
