module

public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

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

/-- The shift exists and is unique once the kernel is homogeneous with shift `s`: the coefficient
formula of the shift specification is the completed convolution of the kernel. -/
theorem shift_existsUnique_of_kernel (s : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (K : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]))
      (hK : ∀ (q : D[X, I]) (mb : BulkMonomial[degree]) (w : ℤ) (v : L[X, I]),
      v ∈ Grading[X, I].piece w →
      K q mb v ∈
        Grading[X, I].piece (w + s - novikovCurveDegree W[X, I] q -
          (CountableSuperPolynomialAlgebra.monomialBidegree degree mb).1)),
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    ∃! M : C[X, I, ω, degree] →ₗ[ℂ] C[X, I, ω, degree],
      ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (mb : BulkMonomial[degree]),
        coeff[X, I, ω, degree] q mb (M f) =
          ∑ e ∈ Finset.antidiagonal q,
            ∑ p ∈ Finset.antidiagonal mb.1,
              ∑ t ∈ mb.2.powerset,
                let oddInput := mb.2 \ t
                oddMonomialSign degree oddInput t •
                  K e.1 (p.1, t)
                    (coeff[X, I, ω, degree] e.2 (p.2, oddInput) f) := by
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro K hK
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  have hwt : ∀ q : D[X, I], 0 ≤ Energy[X, I, ω] q := by
    intro q
    by_cases hq : q = 0
    · rw [hq, map_zero]
    · exact ((BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
        (W[X, I]).structureMap ω).1 q hq).le
  have hfin : ∀ B : ℝ,
      {q : D[X, I] | Energy[X, I, ω] q < B ∧
        ∃ mb : BulkMonomial[degree],
          K q mb ≠ 0}.Finite := by
    intro B
    refine Set.Finite.subset
      ((BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite (W[X, I]).structureMap ω).2 B) ?_
    intro q hq
    exact hq.1
  exact gradedNovikovBulkConvolution_existsUnique (R := ℂ) (H := L[X, I]) (Grading[X, I])
    (novikovCurveDegree W[X, I]) (Energy[X, I, ω]) degree hwt
    K s hK hfin

end HodgeAtoms
