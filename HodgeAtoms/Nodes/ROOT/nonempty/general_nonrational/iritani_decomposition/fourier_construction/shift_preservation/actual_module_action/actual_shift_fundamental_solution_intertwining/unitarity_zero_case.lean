module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.degree
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_equiv

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct

set_option quotPrecheck false
set_option linter.style.haveILetI false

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
  (ω : AmpleRealDivisorClass (W'[X, I]).scheme) (degree : Index' → ℕ)
  (bulk : letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    Index' → BorelCohomologyRing F'[X, I] ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

/-- The identity corner `(q, mb) = (0, ∅)` of localized unitarity of the
fundamental-solution kernel coefficient: the signed pairing convolution of the two
kernel-coefficient families at the zero curve class and empty bulk monomial is the
localized pairing of the two localized loops. -/
theorem masterKernelUnitarity_zero :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
    let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
    let Q : L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ]
        L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ] HomogeneousParameterLocalization ℂ :=
      masterLocalizedPairing X I r hr hcodim g
    let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopFlip F'[X, I]).toLinearMap
    ∀ (v : L'[X, I]) (p' : loop'[X, I]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) 0 (0, ∅) =
        Q v (flip (borelLoopToRational F'[X, I] p')) := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
  let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
    fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
      (masterTarget_action_coordinates g) degree bulk hbulk q
      (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
  let Q : L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ]
      L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ] HomogeneousParameterLocalization ℂ :=
    masterLocalizedPairing X I r hr hcodim g
  let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
    (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
  let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
    (localizedBorelLoopFlip F'[X, I]).toLinearMap
  change ∀ (v : L'[X, I]) (p' : loop'[X, I]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) 0 (0, ∅) =
        Q v (flip (borelLoopToRational F'[X, I] p'))
  intro v p'
  have hKM0 : KM 0 (0, ∅) = LinearMap.id := by
    dsimp only [KM]
    rw [bulkIndexExponent_zero, equivariantFundamentalSolutionCoefficient_zero_zero]
    ext x
    rfl
  rw [bulkPairingConvolution_def, effectiveCurveAntidiagonal_zero (W'[X, I]).structureMap ω,
    Finsupp.antidiagonal_zero]
  simp only [Finset.sum_singleton, Finset.sdiff_empty, Finset.powerset_empty,
    Finset.card_empty, pow_zero, oddMonomialSign_empty_right, one_zsmul]
  rw [hKM0]
  simp

end HodgeAtoms
