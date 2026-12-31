module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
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
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree


variable (bulk : letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    Index → BorelCohomologyRing F[X, I] ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
  (a b : D[X, I])
  (ha : masterEffectiveOrdinaryCoordinate X I r hr hcodim g a =
    (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
  (hb : masterEffectiveOrdinaryCoordinate X I r hr hcodim g b =
    (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))

local notation "Ker[" X ", " I ", " g ", " degree ", " bulk ", " hbulk "]" =>
  (fun (q : D[X, I]) (m : BulkMonomial[degree]) =>
    (@equivariantFundamentalSolutionCoefficient W[X, I] (masterTargetModObj g)
      (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g)
      Index _ degree (fun a => bulk a) hbulk q (bulkIndexExponent (d := degree) m)).restrictScalars ℂ)
local notation "Sol[" X ", " I ", " g ", " ω ", " degree ", " bulk ", " hbulk "]" =>
  (@equivariantFundamentalSolutionEquiv W[X, I] (masterTargetModObj g) (masterTargetMulAction g)
    (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree
    (fun a => bulk a) hbulk)

/-- The coefficients of the fundamental solution of the master space applied to a series. -/
theorem masterFundamentalSolution_coeff_eq_convolution (f : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    coeff[X, I, ω, degree] q m (Sol[X, I, g, ω, degree, bulk, hbulk] f) =
      bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
        (fun q m => coeff[X, I, ω, degree] q m f) q m := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  exact equivariantFundamentalSolutionEquiv_coeff_eq_convolution W[X, I]
    (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk f q m

/-- The fundamental solution applied to a conjugated shift is the shift applied to the fundamental
solution, in coefficients. -/
theorem masterConjugatedRationalBulkShift_convolution (k : ℤ) (f : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
        (fun q m => coeff[X, I, ω, degree] q m
          (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk k f)) q m =
      coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree k
        (Sol[X, I, g, ω, degree, bulk, hbulk] f)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  refine (masterFundamentalSolution_coeff_eq_convolution X I g ω degree bulk hbulk _ q m).symm.trans
    (congrArg (coeff[X, I, ω, degree] q m) ?_)
  exact (congrArg _ (masterConjugatedRationalBulkShift_apply X I r hr hcodim g ω degree bulk hbulk
    k f)).trans (LinearEquiv.apply_symm_apply _ _)

include ha hb in
/-- The unit shift of the fundamental solution applied to a series, in terms of the convolution. -/
theorem masterRationalBulkShift_one_convolution (f : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree 1
        (Sol[X, I, g, ω, degree, bulk, hbulk] f)) =
      masterBulkShiftComponentXt X I r hr hcodim g 1
          (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => coeff[X, I, ω, degree] q m f) q m) +
        masterBulkShiftComponentX X I r hr hcodim g 1
          (curveTranslate (b + a) (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => coeff[X, I, ω, degree] q m f)) q m) +
        masterBulkShiftComponentZ X I r hr hcodim g 1
          (curveTranslate b (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => coeff[X, I, ω, degree] q m f)) q m) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  have h : (fun q m => coeff[X, I, ω, degree] q m (Sol[X, I, g, ω, degree, bulk, hbulk] f)) =
      bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
        (fun q m => coeff[X, I, ω, degree] q m f) :=
    funext₂ (masterFundamentalSolution_coeff_eq_convolution X I g ω degree bulk hbulk f)
  have h1 := masterRationalBulkShift_one_coeff_translate X I r hr hcodim g ω degree a b ha hb
    (Sol[X, I, g, ω, degree, bulk, hbulk] f) q m
  rw [h, congrFun (congrFun h q) m] at h1
  exact h1

include ha hb in
/-- The inverse unit shift, multiplied by `x`, of the fundamental solution applied to a series, in
terms of the convolution. -/
theorem masterRationalBulkShift_neg_one_convolution (f : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree (-1)
        (Sol[X, I, g, ω, degree, bulk, hbulk] f)) =
      masterBulkShiftComponentX X I r hr hcodim g (-1)
          (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => coeff[X, I, ω, degree] q m f) q m) +
        masterBulkShiftComponentZ X I r hr hcodim g (-1)
          (curveTranslate a (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => coeff[X, I, ω, degree] q m f)) q m) +
        masterBulkShiftComponentXt X I r hr hcodim g (-1)
          (curveTranslate (b + a) (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => coeff[X, I, ω, degree] q m f)) q m) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  have h : (fun q m => coeff[X, I, ω, degree] q m (Sol[X, I, g, ω, degree, bulk, hbulk] f)) =
      bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
        (fun q m => coeff[X, I, ω, degree] q m f) :=
    funext₂ (masterFundamentalSolution_coeff_eq_convolution X I g ω degree bulk hbulk f)
  have h1 := masterRationalBulkShift_neg_one_coeff_translate X I r hr hcodim g ω degree a b ha hb
    (Sol[X, I, g, ω, degree, bulk, hbulk] f) q m
  rw [h, congrFun (congrFun h q) m] at h1
  exact h1

end HodgeAtoms
