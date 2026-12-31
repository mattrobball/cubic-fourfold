module

public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import all HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open TauCeti.AlgebraicGeometry
open scoped MonObj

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

include X I r hr hcodim g ω degree in
/-- The coefficients of the bulk shift are those of the normalized actual shift of the slices. -/
theorem masterRationalBulkShift_coeff :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (k : ℤ) (f : C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree k f) =
        (iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
          ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k))
          (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).val.coeff
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
              (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])) :=
  fun k => masterRationalBulkShift_coefficients X I r hr hcodim g ω degree k

variable (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

/-- The conjugated shift applies the fundamental solution, then the rational shift, then the
inverse fundamental solution. -/
theorem masterConjugatedRationalBulkShift_apply (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ f : C[X, I, ω, degree],
      let M := @equivariantFundamentalSolutionEquiv W[X, I]
        (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
        (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk
      masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk k f =
        M.symm (masterRationalBulkShift X I r hr hcodim g ω degree k (M f)) := by
  intros
  rfl

end HodgeAtoms
