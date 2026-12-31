module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_components

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj Classical TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})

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
local notation "Zc[" X ", " I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X ", " I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ)

local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

/-- A rational slice has no coefficient away from the coordinates of effective classes. -/
theorem ambientMasterRationalBulkSlice_coeff_eq_zero :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f : C[X, I, ω, degree]) (m : BulkMonomial[degree])
      (l : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      (¬ ∃ q, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q = l) →
      (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
        (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff l = 0 := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f m l hl
  rw [ambientMasterRationalBulkSlice_coeff]
  exact dif_neg hl

/-- If the coefficients of an element are the sum of those of two elements and of the coefficients,
translated by a class `a`, of a third element whose coefficients vanish away from the translates by
`a`, then the same holds for the rational slices. -/
theorem ambientMasterRationalBulkSlice_coeff_sum (a : D[X, I]) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ V V₀ V₁ V₂ : C[X, I, ω, degree],
      (∀ q m, coeff[X, I, ω, degree] q m V = coeff[X, I, ω, degree] q m V₀ +
        coeff[X, I, ω, degree] q m V₁ + coeff[X, I, ω, degree] (q + a) m V₂) →
      (∀ q m, (¬ ∃ q', q' + a = q) → coeff[X, I, ω, degree] q m V₂ = 0) →
      ∀ (m : BulkMonomial[degree]) (l : masterOrdinaryCoordinateSubgroup N₁[X.over]),
        (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
          (masterRationalBulkSlice X I r hr hcodim g ω degree V m)).coeff l =
        (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
          (masterRationalBulkSlice X I r hr hcodim g ω degree V₀ m)).coeff l +
        (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
          (masterRationalBulkSlice X I r hr hcodim g ω degree V₁ m)).coeff l +
        (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
          (masterRationalBulkSlice X I r hr hcodim g ω degree V₂ m)).coeff
            (l + masterEffectiveOrdinaryCoordinate X I r hr hcodim g a) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro V V₀ V₁ V₂ hT h0 m l
  by_cases hl : ∃ q, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q = l
  · obtain ⟨q, rfl⟩ := hl
    rw [← masterEffectiveOrdinaryCoordinate_add, ambientMasterRationalBulkSlice_coeff_coordinate,
      ambientMasterRationalBulkSlice_coeff_coordinate, ambientMasterRationalBulkSlice_coeff_coordinate,
      ambientMasterRationalBulkSlice_coeff_coordinate]
    exact hT q m
  · rw [ambientMasterRationalBulkSlice_coeff_eq_zero X I r hr hcodim g ω degree V m l hl,
      ambientMasterRationalBulkSlice_coeff_eq_zero X I r hr hcodim g ω degree V₀ m l hl,
      ambientMasterRationalBulkSlice_coeff_eq_zero X I r hr hcodim g ω degree V₁ m l hl, add_zero,
      zero_add]
    symm
    by_cases hq : ∃ q, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q =
        l + masterEffectiveOrdinaryCoordinate X I r hr hcodim g a
    · obtain ⟨q, hq⟩ := hq
      rw [← hq, ambientMasterRationalBulkSlice_coeff_coordinate]
      refine h0 q m fun ⟨q', hq'⟩ => hl ⟨q', ?_⟩
      rw [← hq', masterEffectiveOrdinaryCoordinate_add] at hq
      exact add_right_cancel hq
    · exact ambientMasterRationalBulkSlice_coeff_eq_zero X I r hr hcodim g ω degree V₂ m _ hq

end HodgeAtoms
