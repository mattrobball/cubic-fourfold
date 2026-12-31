module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.degree
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

section ConcreteForward

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct

set_option quotPrecheck false

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index'" => {a : ℕ // 0 < a}
local notation "W'[" X ", " I "]" => masterEquivariantTarget X I
local notation "F'[" X ", " I "]" => ComplexPoint (W'[X, I]).over
local notation "D'[" X ", " I "]" => effectiveNumericalCurveClasses (W'[X, I]).structureMap
local notation "L'[" X ", " I "]" => LocalizedBorelLoopCohomology F'[X, I] ℂ
local notation "loop'[" X ", " I "]" => BorelLoopCohomologyRing F'[X, I] ℂ
local notation "BulkMonomial'[" degree "]" =>
  (({a : Index' // Even (degree a)} →₀ ℕ) × Finset {a : Index' // Odd (degree a)})

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T', projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- Conditional form of the forward-shift kernel identity from localized unitarity and the
section pairing formula, with the parity hypothesis separated. -/
theorem forward_kernel_identity_of_unitarity_and_section
    (ω : AmpleRealDivisorClass (W'[X, I]).scheme) (degree : Index' → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      Index' → BorelCohomologyRing (ComplexPoint (W'[X, I]).over) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
    let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
    let KS : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk false
    let Q : L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ]
        L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ] HomogeneousParameterLocalization ℂ :=
      masterLocalizedPairing X I r hr hcodim g
    let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopFlip F'[X, I]).toLinearMap
    let Sh := masterRationalShiftComp X I r hr hcodim g degree (1 : ℤ)
    (∀ (v : L'[X, I]) (p' : loop'[X, I]) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb =
        if q = 0 ∧ mb = (0, ∅) then
          Q v (flip (borelLoopToRational F'[X, I] p')) else 0) →
    (∀ (p p' : loop'[X, I]) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      Q (KS q mb (borelLoopToRational F'[X, I] p))
        (flip (borelLoopToRational F'[X, I] p')) =
        bulkPairingConvolution degree Q par flip
          (Sh (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p)))
          (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb) →
    (∀ (q : D'[X, I]) (m : BulkMonomial'[degree]) (v : L'[X, I]),
      par (KM q m v) = ((-1 : ℤ) ^ m.2.card) • KM q m (par v)) →
    ∀ (q : D'[X, I]) (mb : BulkMonomial'[degree]) (p : loop'[X, I]),
      (∑ e ∈ Finset.antidiagonal q, ∑ p0 ∈ Finset.antidiagonal mb.1,
        ∑ t ∈ mb.2.powerset,
          oddMonomialSign degree (mb.2 \ t) t •
            (KM e.1 (p0.1, t)).comp (KS e.2 (p0.2, mb.2 \ t)))
        (borelLoopToRational F'[X, I] p) =
        Sh (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p)) q mb := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
  refine fun hunit hsec hKpar => ?_
  intro q mb p
  let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
    fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
      (masterTarget_action_coordinates g) degree bulk hbulk q
      (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
  let KS : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
    masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk false
  let Q : L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ]
      L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ] HomogeneousParameterLocalization ℂ :=
    masterLocalizedPairing X I r hr hcodim g
  let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
    (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
  let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
    (localizedBorelLoopFlip F'[X, I]).toLinearMap
  let Sh := masterRationalShiftComp X I r hr hcodim g degree (1 : ℤ)
  let test : loop'[X, I] → L'[X, I] := fun p' => borelLoopToRational F'[X, I] p'
  have hK0 : KM 0 (0, ∅) = LinearMap.id := by
    dsimp only [KM]
    rw [bulkIndexExponent_zero, equivariantFundamentalSolutionCoefficient_zero_zero]
    ext x
    rfl
  have hpar : ∀ v, par (par v) = v := fun v => localizedBorelLoopParity_invol F'[X, I] v
  have hwtpos : ∀ q : D'[X, I], q ≠ 0 →
      0 < ((ampleCurveEnergy (W'[X, I]).structureMap ω).comp (D'[X, I]).subtype) q :=
    fun q hq => (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
      (W'[X, I]).structureMap ω).1 q hq
  have hwt : ∀ q : D'[X, I],
      0 ≤ ((ampleCurveEnergy (W'[X, I]).structureMap ω).comp (D'[X, I]).subtype) q := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp
    · exact le_of_lt (hwtpos q hq)
  have hQ : ∀ u : L'[X, I],
      (∀ i, Q u (flip (test i)) = 0) → u = 0 := by
    intro u hu
    exact masterLocalizedPairing_nondegenerate X I r hr hcodim g u
      (fun p' => by simpa [Q, flip, test] using hu p')
  have hmain := kernel_identity_of_unitarity_and_section
    (d := degree)
    ((ampleCurveEnergy (W'[X, I]).structureMap ω).comp (D'[X, I]).subtype)
    hwt hwtpos (fun _ _ _ h => add_right_cancel h)
    Q par flip hpar KM KS hKpar hK0 test hQ Sh
    (borelLoopToRational F'[X, I] p)
    (by
      intro i q' mb'
      simpa [Q, flip, test, Sh, KS, KM] using hsec p i q' mb')
    (by
      intro w i
      have h := hunit w i 0 (0, ∅)
      simpa [Q, par, flip, test, KM] using h)
    (by
      intro w i q' mb' hne
      have h := hunit w i q' mb'
      rw [if_neg hne] at h
      simpa [Q, par, flip, test, KM] using h)
    q mb
  simpa [Q, par, flip, Sh, KM, KS, test] using hmain

end ConcreteForward

end HodgeAtoms
