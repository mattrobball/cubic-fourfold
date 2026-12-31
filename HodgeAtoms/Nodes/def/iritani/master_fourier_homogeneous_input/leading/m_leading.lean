module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.k0_identity
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}
local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ)
  (bulk : letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    Index → BorelCohomologyRing F[X, I] ℂ)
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
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

include X I r hr hcodim g ω degree bulk hbulk in
/-- The descendant fundamental solution has leading term the identity: its
coefficient at curve class `0` and trivial bulk monomial is the identity. -/
theorem equivariantFundamentalSolutionOperator_coeff_zero :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ u : C[X, I, ω, degree],
      let M := @equivariantFundamentalSolutionOperator W[X, I]
        (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
        (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk
      coeff[X, I, ω, degree] 0 (0, ∅) (M u) = coeff[X, I, ω, degree] 0 (0, ∅) u := by
  intro u
  dsimp only
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  have hspec := @equivariantFundamentalSolutionOperator_coefficients W[X, I]
    (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
    (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk
  have hspec' : ∀ (f : C[X, I, ω, degree]) (q : D[X, I])
      (mb : (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})),
      coeff[X, I, ω, degree] q mb
        ((@equivariantFundamentalSolutionOperator W[X, I]
          (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
          (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) f) =
        ∑ e ∈ Finset.antidiagonal q,
          ∑ p ∈ Finset.antidiagonal mb.1,
            ∑ s ∈ mb.2.powerset,
              let oddInput := mb.2 \ s
              let m := bulkIndexExponent (d := degree) (p.1, s)
              oddMonomialSign degree oddInput s •
                equivariantFundamentalSolutionCoefficient W[X, I]
                  (masterTarget_action_coordinates g) degree (fun a => bulk a) hbulk e.1 m
                  (coeff[X, I, ω, degree] e.2 (p.2, oddInput) f) :=
    (EquivariantFundamentalSolutionOperatorSpec_def W[X, I]
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk _).mp hspec
  have h := hspec' u 0 (0, ∅)
  have hantiD : Finset.antidiagonal (0 : D[X, I]) = {(0, 0)} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    constructor
    · simp
    · intro e he
      rw [Finset.mem_antidiagonal] at he
      have h0 := effectiveNumericalCurveClasses_eq_zero_of_add_eq_zero W[X, I] ω he
      exact Prod.ext h0.1 h0.2
  have hantiB : Finset.antidiagonal (0 : {a : Index // Even (degree a)} →₀ ℕ) = {(0, 0)} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    constructor
    · simp
    · intro e he
      rw [Finset.mem_antidiagonal] at he
      have h0 : e.1 = 0 ∧ e.2 = 0 := by
        constructor <;> [exact (add_eq_zero.mp he).1; exact (add_eq_zero.mp he).2]
      exact Prod.ext h0.1 h0.2
  rw [hantiD, hantiB, Finset.powerset_empty] at h
  simp only [Finset.sum_singleton, Finset.sdiff_empty] at h
  have hsign : oddMonomialSign degree (∅ : Finset {a : Index // Odd (degree a)})
      (∅ : Finset {a : Index // Odd (degree a)}) = 1 := by
    simp [oddMonomialSign_def, TauCeti.koszulExponent_apply]
  have hbulk0 : bulkIndexExponent (d := degree)
      ((0 : {a : Index // Even (degree a)} →₀ ℕ), (∅ : Finset {a : Index // Odd (degree a)})) = 0 :=
    bulkIndexExponent_zero_pair
  rw [hsign, hbulk0] at h
  simp only [one_smul] at h
  rw [h]
  exact equivariantFundamentalSolutionCoefficient_zero_apply W[X, I]
    (masterTarget_action_coordinates g) degree (fun a => bulk a) hbulk _

end HodgeAtoms
