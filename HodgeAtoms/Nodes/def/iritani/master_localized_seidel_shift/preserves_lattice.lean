module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map.range
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api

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
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

variable (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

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

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ

include X I r hr hcodim g degree bulk hbulk

include ω

/-- The two actual localized Seidel shifts, the second one normalized by `x`, preserve the
lattice of series with polynomial-loop coefficients. -/
theorem masterLocalizedSeidelShift_mem_range (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let incl := rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree W[X, I])
      Energy[X, I, ω] degree
    ∀ f, masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk inverse (incl f) ∈
      Set.range incl := by
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  intro incl f
  have hincl : incl = gradedNovikovBulkMap (borelLoopIntegerGrading F[X, I]) Grading[X, I] D[X, I]
      (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree (borelLoopToRational F[X, I])
      (borelLoopLocalization_preservesDegree F[X, I]) :=
    rationalBulkLatticeInclusion_eq_map F[X, I] D[X, I] (novikovCurveDegree W[X, I])
      Energy[X, I, ω] degree
  rw [hincl]
  refine gradedNovikovBulkMap_mem_range (borelLoopIntegerGrading F[X, I]) Grading[X, I] D[X, I]
    (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree (borelLoopToRational F[X, I])
    (borelLoopLocalization_preservesDegree F[X, I]) _ ?_
  intro q mb
  have hcoeff : ∀ q' mb', coeff[X, I, ω, degree] q' mb' (gradedNovikovBulkMap (borelLoopIntegerGrading F[X, I])
        Grading[X, I] D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree
        (borelLoopToRational F[X, I]) (borelLoopLocalization_preservesDegree F[X, I]) f) =
      borelLoopToRational F[X, I] (gradedNovikovBulkCoeff ℂ loop[X, I]
        (borelLoopIntegerGrading F[X, I]) D[X, I] (novikovCurveDegree W[X, I])
        Energy[X, I, ω] degree q' mb' f) := fun q' mb' =>
    gradedNovikovBulkMap_coeff (borelLoopIntegerGrading F[X, I]) Grading[X, I] D[X, I]
      (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree (borelLoopToRational F[X, I])
      (borelLoopLocalization_preservesDegree F[X, I]) f q' mb'
  suffices hmem : coeff[X, I, ω, degree] q mb
      (masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk inverse
        (gradedNovikovBulkMap (borelLoopIntegerGrading F[X, I]) Grading[X, I] D[X, I]
          (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree (borelLoopToRational F[X, I])
          (borelLoopLocalization_preservesDegree F[X, I]) f)) ∈
        (borelLoopToRational F[X, I]).range by
    obtain ⟨u, hu⟩ := hmem
    exact ⟨u, hu.symm⟩
  rw [masterLocalizedSeidelShift_coefficients X I r hr hcodim g ω degree bulk hbulk inverse
    _ q mb]
  refine Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun p _ =>
    Submodule.sum_mem _ fun s _ => ?_
  refine zsmul_mem ?_ _
  rw [hcoeff]
  obtain ⟨y, hy⟩ := masterLocalizedSeidelKernel_polynomial X I r hr hcodim g degree bulk hbulk
    inverse e.1 (p.1, s) (gradedNovikovBulkCoeff ℂ loop[X, I]
      (borelLoopIntegerGrading F[X, I]) D[X, I] (novikovCurveDegree W[X, I])
      Energy[X, I, ω] degree e.2 (p.2, mb.2 \ s) f)
  exact ⟨y, hy.symm⟩

end HodgeAtoms
