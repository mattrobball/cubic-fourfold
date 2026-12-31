module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_loop_pairing

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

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

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ

local notation "A" => HomogeneousParameterLocalization ℂ
local notation "P" => MvPolynomial Bool ℂ


/-- The constant pairing comparison suffices to compute inverse kernel tests
against any flipped polynomial loop by the section coefficient at k = 1. -/
theorem masterLocalizedSeidelKernel_inverse_test :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let coordinates := masterCurveCoordinates X.over I r hr hcodim g
    let β : EquivariantNumericalCurveGroup (W[X, I]).over :=
      masterCocharacterClass X I r hr hcodim g (-1)
    let coord (e : D[X, I]) := (MasterCurveCoordinate.finAddEquiv _).symm
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
    let ordinary (e : D[X, I]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
      coordinates.symm (coord e)
    let E := seidelVarietyOf 1 W[X, I] (masterTarget_action_coordinates g)
    let Q := masterLocalizedPairing X I r hr hcodim g
    (∀ a b : BorelCohomologyRing F[X, I] ℂ,
      Q (borelLoopToRational F[X, I] (Polynomial.C a))
          (borelLoopToRational F[X, I] (Polynomial.C b)) =
        algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization W[X, I]
            (masterTarget_action_coordinates g)).2.choose a b))) →
    ∀ (q : D[X, I]) (mb : BulkMonomial[degree]) (p p' : loop[X, I]),
      Q (masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk true q mb
        (borelLoopToRational F[X, I] p))
        (localizedBorelLoopFlip F[X, I] (borelLoopToRational F[X, I] p')) =
      homogeneousParameterTranslationAlgEquiv ℂ (-1) (algebraMap P A
        (seidelSectionCoefficient E bulk (fun a => decide (degree a % 2 = 1))
          (-β + ordinary q - ordinary (masterRationalInfinityLine X I r hr hcodim g))
          (bulkIndexExponent (d := degree) mb) (seidelFibreFromLoop 0 F[X, I] p)
          (seidelTransport 1 F[X, I]
            (seidelFibreFromLoop 0 F[X, I] (borelLoopNegateZ F[X, I] p'))))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  refine fun hc q mb p p' => ?_
  obtain ⟨y, hy, hp⟩ :=
    masterLocalizedSeidelKernel_inverse_pairing X I r hr hcodim g degree bulk hbulk q mb p
  rw [hy, localizedBorelLoopFlip_borelLoopToRational]
  exact (seidelFibrePairing_loop_of_constant W[X, I] (masterTarget_action_coordinates g)
    (masterLocalizedPairing X I r hr hcodim g) hc y (borelLoopNegateZ F[X, I] p')).trans
    (hp _)

end HodgeAtoms
