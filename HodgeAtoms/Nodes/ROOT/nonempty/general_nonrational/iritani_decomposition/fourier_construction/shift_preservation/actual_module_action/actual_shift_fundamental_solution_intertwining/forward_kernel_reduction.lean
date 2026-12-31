module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.kernel_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pos_kernel_reduction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api

import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.component_apply.api
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.kernel_spec.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_components
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.effective_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

/-- Reduction of the positive shift intertwining `S(θ) ∘ M_W(θ) = M_W(θ) ∘ 𝕊(θ)`
directly to the kernel-level convolution identity on polynomial Borel loops, without inverting
`M_W(θ)`. -/
theorem iritaniShiftIntertwining_of_kernel_eq_on_loops
    (ω : AmpleRealDivisorClass (W[X, I]).scheme)
    (degree : Index → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      Index → BorelCohomologyRing F[X, I] ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
    (hstar :
      letI := masterTargetModObj g
      letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
      let KM : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
        fun q m =>
          (equivariantFundamentalSolutionCoefficient W[X, I]
            (masterTarget_action_coordinates g) degree bulk hbulk q
            (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
      let KS : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
        masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk false
      ∀ (q : D[X, I]) (mb : BulkMonomial[degree]) (p : loop[X, I]),
        (∑ e ∈ Finset.antidiagonal q, ∑ p0 ∈ Finset.antidiagonal mb.1,
          ∑ t ∈ mb.2.powerset,
            oddMonomialSign degree (mb.2 \ t) t •
              (KM e.1 (p0.1, t)).comp (KS e.2 (p0.2, mb.2 \ t)))
          (borelLoopToRational F[X, I] p) =
          masterRationalShiftComp X I r hr hcodim g degree (1 : ℤ)
            (fun q' m' => KM q' m' (borelLoopToRational F[X, I] p)) q mb) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let M := @equivariantFundamentalSolutionOperator W[X, I]
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree bulk hbulk
    let S := masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk false
    let xS := masterRationalBulkShift X I r hr hcodim g ω degree (1 : ℤ)
    xS.comp M = M.comp S := by
  classical
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  let M := @equivariantFundamentalSolutionOperator W[X, I]
    (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
    (masterTarget_action_coordinates g) ω degree bulk hbulk
  let S := masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk false
  let xS := masterRationalBulkShift X I r hr hcodim g ω degree (1 : ℤ)
  let KM_A : D[X, I] → BulkMonomial[degree] →
      (L[X, I] →ₗ[HomogeneousParameterLocalization ℂ] L[X, I]) :=
    fun q m =>
      equivariantFundamentalSolutionCoefficient W[X, I]
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m)
  let KM : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
    fun q m => (KM_A q m).restrictScalars ℂ
  let KS : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
    masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk false
  let KM_star_KS : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
    fun q mb =>
      ∑ e ∈ Finset.antidiagonal q, ∑ p0 ∈ Finset.antidiagonal mb.1,
        ∑ t ∈ mb.2.powerset,
          oddMonomialSign degree (mb.2 \ t) t •
            (KM e.1 (p0.1, t)).comp (KS e.2 (p0.2, mb.2 \ t))
  obtain ⟨a, ha⟩ := (masterEffectiveOrdinaryCoordinate_exists_fibre X I r hr hcodim g).1
  obtain ⟨b_fib, hb⟩ := (masterEffectiveOrdinaryCoordinate_exists_fibre X I r hr hcodim g).2
  let CX := masterBulkShiftComponentX X I r hr hcodim g 1
  let CZ := masterBulkShiftComponentZ X I r hr hcodim g 1
  let CXt := masterBulkShiftComponentXt X I r hr hcodim g 1
  let ShKM : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]) :=
    fun q m =>
      CXt.comp (KM q m) +
        CX.comp (curveTranslate (masterRationalInfinityLine X I r hr hcodim g) KM q m) +
        CZ.comp (curveTranslate b_fib KM q m)
  have hcan : ∀ x y z : D[X, I], x + z = y + z → x = y := fun _ _ _ h => add_right_cancel h
  have hct_eval : ∀ (δ : D[X, I]) (q : D[X, I]) (m : BulkMonomial[degree]) (v : L[X, I]),
      curveTranslate δ KM q m v = curveTranslate δ (fun q' m' => KM q' m' v) q m := by
    intro δ q m v
    by_cases h : ∃ q', q' + δ = q
    · obtain ⟨q', rfl⟩ := h
      rw [curveTranslate_add hcan, curveTranslate_add hcan]
    · rw [curveTranslate_eq_zero δ KM q m h, curveTranslate_eq_zero δ _ q m h,
        LinearMap.zero_apply]
  have hkeyFine : b_fib + a = masterRationalInfinityLine X I r hr hcodim g := by
    apply masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    rw [masterEffectiveOrdinaryCoordinate_add, hb, ha, add_sub_cancel]
    exact (Subtype.ext (masterRationalInfinityLine_coord X I r hr hcodim g)).symm
  have hShKM_apply : ∀ (q : D[X, I]) (m : BulkMonomial[degree]) (v : L[X, I]),
      ShKM q m v =
        masterRationalShiftComp X I r hr hcodim g degree (1 : ℤ) (fun q' m' => KM q' m' v) q m := by
    intro q m v
    rw [masterRationalShiftComp_one_eq_translate X I r hr hcodim g degree b_fib hb]
    simp only [ShKM, CX, CZ, CXt, LinearMap.add_apply, LinearMap.comp_apply, hct_eval]
    ac_rfl
  have hKM_smul : ∀ (q : D[X, I]) (m : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      KM q m (s • v) = s • KM q m v := by
    intro q m s v
    exact (KM_A q m).map_smul s v
  have hct_KM_smul : ∀ (δ : D[X, I]) (q : D[X, I]) (m : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      curveTranslate δ KM q m (s • v) = s • curveTranslate δ KM q m v := by
    intro δ q m s v
    by_cases h : ∃ q', q' + δ = q
    · obtain ⟨q', rfl⟩ := h
      rw [curveTranslate_add hcan]
      exact hKM_smul q' m s v
    · simp only [curveTranslate_eq_zero δ KM q m h, LinearMap.zero_apply, smul_zero]
  have hKS_smul : ∀ (q : D[X, I]) (m : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      KS q m (s • v) = homogeneousParameterTranslationAlgEquiv ℂ (1 : ℤ) s • KS q m v := by
    intro q m s v
    simpa [KS] using masterLocalizedSeidelKernel_smul X I r hr hcodim g degree bulk hbulk
      false q m s v
  have hLHS_smul : ∀ (q : D[X, I]) (mb : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      KM_star_KS q mb (s • v) =
        homogeneousParameterTranslationAlgEquiv ℂ (1 : ℤ) s • KM_star_KS q mb v := by
    intro q mb s v
    simp only [KM_star_KS, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p0 _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [hKS_smul, hKM_smul e.1 (p0.1, t), smul_comm]
  have hRHS_smul : ∀ (q : D[X, I]) (mb : BulkMonomial[degree])
      (s : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      ShKM q mb (s • v) =
        homogeneousParameterTranslationAlgEquiv ℂ (1 : ℤ) s • ShKM q mb v := by
    intro q mb s v
    simp only [ShKM, CX, CZ, CXt, LinearMap.add_apply, LinearMap.comp_apply, hKM_smul, hct_KM_smul,
      masterBulkShiftComponentX_semilinear, masterBulkShiftComponentZ_semilinear,
      masterBulkShiftComponentXt_semilinear, smul_add]
  have hkernel : KM_star_KS = ShKM := by
    refine funext₂ fun q mb => LinearMap.ext fun v => ?_
    induction v using TensorProduct.inductionOn with
    | tmul s p =>
      have htmul : s ⊗ₜ[MvPolynomial Bool ℂ] p = s • borelLoopToRational F[X, I] p := by
        rw [borelLoopToRational_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [htmul, hLHS_smul, hRHS_smul, hShKM_apply, hstar q mb p]
    | add v₁ v₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
  refine LinearMap.ext fun f => ?_
  refine gradedNovikovBulkCoeff_ext ℂ L[X, I] Grading[X, I] D[X, I]
    (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree fun q mb => ?_
  let cf : D[X, I] → BulkMonomial[degree] → L[X, I] :=
    fun q' m' => coeff[X, I, ω, degree] q' m' f
  have hM_coeff : ∀ (u : C[X, I, ω, degree]) (q' : D[X, I]) (m' : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q' m' (M u) =
        bulkKernelConvolution degree KM (fun q'' m'' => coeff[X, I, ω, degree] q'' m'' u) q' m' := by
    intro u q' m'
    rw [bulkKernelConvolution_def]
    refine (@equivariantFundamentalSolutionOperator_coeff W[X, I]
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree bulk hbulk u q' m').trans ?_
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p0 _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rfl
  have hB_coeff : ∀ (q' : D[X, I]) (m' : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q' m' (S f) = bulkKernelConvolution degree KS cf q' m' := by
    intro q' m'
    rw [bulkKernelConvolution_def]
    exact masterLocalizedSeidelShift_coefficients X I r hr hcodim g ω degree bulk hbulk
      false f q' m'
  have hLHS : coeff[X, I, ω, degree] q mb ((M.comp S) f) =
      bulkKernelConvolution degree KM_star_KS cf q mb := by
    rw [LinearMap.comp_apply, hM_coeff]
    have hfun : (fun q' m' => coeff[X, I, ω, degree] q' m' (S f)) =
        bulkKernelConvolution degree KS cf := funext₂ hB_coeff
    rw [hfun, bulkKernelConvolution_assoc]
  have hRHS : coeff[X, I, ω, degree] q mb ((xS.comp M) f) =
      bulkKernelConvolution degree ShKM cf q mb := by
    rw [LinearMap.comp_apply,
      masterRationalBulkShift_one_coeff_translate X I r hr hcodim g ω degree a b_fib ha hb]
    have hfunM : (fun q' m' => coeff[X, I, ω, degree] q' m' (M f)) =
        bulkKernelConvolution degree KM cf := funext₂ (hM_coeff f)
    rw [hM_coeff, hfunM, hkeyFine,
      ← bulkKernelConvolution_translate_kernel degree hcan (masterRationalInfinityLine X I r hr hcodim g) KM cf q mb,
      ← bulkKernelConvolution_translate_kernel degree hcan b_fib KM cf q mb,
      map_bulkKernelConvolution, map_bulkKernelConvolution, map_bulkKernelConvolution,
      ← bulkKernelConvolution_add_kernel, ← bulkKernelConvolution_add_kernel]
  rw [hRHS, hLHS, hkernel]

end HodgeAtoms
