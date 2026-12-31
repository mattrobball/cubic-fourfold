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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_constant_reduction
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api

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
local notation "A" => HomogeneousParameterLocalization ℂ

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

/-- Localized unitarity for arbitrary local loops follows from the same identity
tested only on homogeneous constant unlocalized Borel classes. -/
theorem masterKernelUnitarity_of_homogeneous_constant :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
    let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
    let Q : L'[X, I] →ₗ[A] L'[X, I] →ₗ[A] A :=
      masterLocalizedPairing X I r hr hcodim g
    let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopFlip F'[X, I]).toLinearMap
    (∀ (a b : BorelCohomologyRing F'[X, I] ℂ) (na nb : ℕ),
        (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
        ∀ (q : D'[X, I]) (mb : BulkMonomial'[degree]),
          bulkPairingConvolution degree Q par flip
              (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C a)))
              (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C b))) q mb =
            if q = 0 ∧ mb = (0, ∅) then
              Q (borelLoopToRational F'[X, I] (Polynomial.C a))
                (flip (borelLoopToRational F'[X, I] (Polynomial.C b))) else 0) →
    ∀ (v : L'[X, I]) (p' : loop'[X, I]) (q : D'[X, I])
      (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb =
        if q = 0 ∧ mb = (0, ∅) then
          Q v (flip (borelLoopToRational F'[X, I] p')) else 0 := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
  let H := BorelCohomologyRing F'[X, I] ℂ
  let L := L'[X, I]
  let KM : D'[X, I] → BulkMonomial'[degree] → (L →ₗ[ℂ] L) :=
    fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
      (masterTarget_action_coordinates g) degree bulk hbulk q
      (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
  let Q : L →ₗ[A] L →ₗ[A] A :=
    masterLocalizedPairing X I r hr hcodim g
  let par : L →ₗ[ℂ] L :=
    (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
  let flip : L →ₗ[ℂ] L :=
    (localizedBorelLoopFlip F'[X, I]).toLinearMap
  change (∀ (a b : H) (na nb : ℕ),
        (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
        ∀ (q : D'[X, I]) (mb : BulkMonomial'[degree]),
          bulkPairingConvolution degree Q par flip
              (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C a)))
              (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C b))) q mb =
            if q = 0 ∧ mb = (0, ∅) then
              Q (borelLoopToRational F'[X, I] (Polynomial.C a))
                (flip (borelLoopToRational F'[X, I] (Polynomial.C b))) else 0) →
    ∀ (v : L) (p' : loop'[X, I]) (q : D'[X, I])
      (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb =
        if q = 0 ∧ mb = (0, ∅) then
          Q v (flip (borelLoopToRational F'[X, I] p')) else 0
  intro hhom
  let const : H → L := fun a => borelLoopToRational F'[X, I] (Polynomial.C a)
  have hconst_add : ∀ x y : H, const (x + y) = const x + const y := by
    intro x y
    simp [const, map_add]
  have hconst_zero : const (0 : H) = 0 := by
    simp [const]
  have hBA_add_left : ∀ (gseq : D'[X, I] → BulkMonomial'[degree] → L)
      (v₁ v₂ : L) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' (v₁ + v₂))
          gseq q mb =
        bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v₁) gseq q mb +
          bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v₂) gseq q mb := by
    intro gseq v₁ v₂ q mb
    simp only [bulkPairingConvolution_def, map_add, LinearMap.add_apply, smul_add,
      Finset.sum_add_distrib]
  have hBA_add_right : ∀ (fseq : D'[X, I] → BulkMonomial'[degree] → L)
      (w₁ w₂ : L) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip fseq
          (fun q' m' => KM q' m' (w₁ + w₂)) q mb =
        bulkPairingConvolution degree Q par flip fseq
            (fun q' m' => KM q' m' w₁) q mb +
          bulkPairingConvolution degree Q par flip fseq
            (fun q' m' => KM q' m' w₂) q mb := by
    intro fseq w₁ w₂ q mb
    simp only [bulkPairingConvolution_def, map_add, LinearMap.add_apply, smul_add,
      Finset.sum_add_distrib]
  have hleft_all : ∀ (b : H) (nb : ℕ), (∀ q, q ≠ nb → b q = 0) →
      ∀ (a : H) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
        bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' (const a))
            (fun q' m' => KM q' m' (const b)) q mb =
          if q = 0 ∧ mb = (0, ∅) then Q (const a) (flip (const b)) else 0 := by
    intro b nb hb a q mb
    induction a using DirectSum.induction_on with
    | zero =>
      rw [hconst_zero]
      by_cases hc : q = 0 ∧ mb = (0, ∅)
      · rw [ite_eq_left hc]
        simp [bulkPairingConvolution_def]
      · rw [ite_eq_right hc]
        simp [bulkPairingConvolution_def]
    | of n x =>
      exact hhom (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F'[X, I] k : Type)) n x) b n nb
        (fun k hk => DirectSum.of_eq_of_ne _ _ _ hk) hb q mb
    | add x y hx hy =>
      rw [hconst_add, hBA_add_left]
      by_cases hc : q = 0 ∧ mb = (0, ∅)
      · rw [ite_eq_left hc] at hx hy ⊢
        rw [hx, hy, map_add, LinearMap.add_apply]
      · rw [ite_eq_right hc] at hx hy ⊢
        rw [hx, hy, add_zero]
  have hconst_all : ∀ (a b : H) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' (const a))
          (fun q' m' => KM q' m' (const b)) q mb =
        if q = 0 ∧ mb = (0, ∅) then Q (const a) (flip (const b)) else 0 := by
    intro a b q mb
    induction b using DirectSum.induction_on with
    | zero =>
      rw [hconst_zero]
      by_cases hc : q = 0 ∧ mb = (0, ∅)
      · rw [ite_eq_left hc]
        simp [bulkPairingConvolution_def]
      · rw [ite_eq_right hc]
        simp [bulkPairingConvolution_def]
    | of n x =>
      exact hleft_all (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F'[X, I] k : Type)) n x) n
        (fun k hk => DirectSum.of_eq_of_ne _ _ _ hk) a q mb
    | add x y hx hy =>
      rw [hconst_add, hBA_add_right]
      by_cases hc : q = 0 ∧ mb = (0, ∅)
      · rw [ite_eq_left hc] at hx hy ⊢
        rw [hx, hy, map_add, map_add]
      · rw [ite_eq_right hc] at hx hy ⊢
        rw [hx, hy, add_zero]
  exact masterKernelUnitarity_of_constant X I r hr hcodim g ω degree bulk hbulk hconst_all

end HodgeAtoms
