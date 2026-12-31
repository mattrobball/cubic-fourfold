module

public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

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

include X I r hr hcodim g ω degree

/-- The bulk shift of order zero is the identity. -/
theorem masterRationalBulkShift_zero :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ f : C[X, I, ω, degree], masterRationalBulkShift X I r hr hcodim g ω degree 0 f = f := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  refine fun f => gradedNovikovBulkCoeff_ext _ _ _ _ _ _ _ fun q m => ?_
  obtain ⟨h, hval, hser⟩ := iritaniGiventalShift_val_pure X.over I r hr hcodim g
    (masterBlowup_left X.over I ▸ ω) 0 (masterRationalBulkSlice X I r hr hcodim g ω degree f m)
  have hh : h = masterRationalBulkSlice X I r hr hcodim g ω degree f m :=
    localizedRationalGiventalToSeries_injective X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) (hser.trans
      (iritaniNormalizedShiftSeries_pure_zero X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω) _))
  rw [masterRationalBulkShift_coeff X I r hr hcodim g ω degree 0 f q m, hval, hh,
    TauCeti.NovikovSeries.coeff_single_mul, one_mul, neg_add_eq_sub, add_sub_cancel_right]
  exact masterRationalBulkSlice_coeff X I r hr hcodim g ω degree f m q

end HodgeAtoms
