module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaFamily
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaTheta.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms.EquivariantConnection

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}

/-- For a coefficient family homogeneous of total degree `w`, the coefficients of
`z∇_{ξQ∂_Q}` are again homogeneous, of total degree `w + 2`. -/
theorem nablaQ_mem_borelLoopIntegerDegree
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (w : ℤ)
    (f : EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx)
    (hf : ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
      f d m ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        (w - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m)) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
        List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      ∀ (ξ : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 : Type))
        (character : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℂ)
        (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
          (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
          correlator ξ character f d m ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
            (w + 2 - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro pairing correlator hinputs ξ character d m
  have hodd_eq : (fun j : Idx => decide (Odd (equivariantBulkDegree degree j))) =
      equivariantBulkOdd degree := by
    funext j
    exact (equivariantBulkOdd_apply degree j).symm
  have hX_mul_mem : ∀ (L : ℤ) (p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ),
      p ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) L →
      Polynomial.X * p ∈
        borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) (L + 2) := by
    intro L p hp
    rw [mem_borelLoopIntegerDegree_iff] at hp ⊢
    intro n k hk
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.coeff_X_mul]
      apply hp n k
      intro h
      apply hk
      push_cast
      linarith
  unfold EquivariantConnection.nablaQ EquivariantConnection.star
  rw [hodd_eq]
  apply (borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) _).add_mem
  · have hX := hX_mul_mem _ _ (Submodule.smul_mem _ (character d) (hf d m))
    convert hX using 2
    ring
  · have h := gradedStar_mem_borelLoopIntegerDegree Y ω degree φ w f hf
      pairing correlator hinputs 2 ξ d m
    rw [Nat.cast_ofNat] at h
    exact h

/-- If the bulk monomial `m` is not odd-squarefree and the coefficient of `f` at `(d, m)`
is zero, then the coefficient of `z∇_{ξQ∂_Q}(f)` at `(d, m)` is zero. -/
theorem nablaQ_apply_eq_zero_of_not_oddSquarefree
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (f : EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx)
    (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ)
    (hf : f d m = 0)
    (hm : ¬ TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
        List H → Module.Dual (Polynomial ℂ) H)
      (ξ : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 : Type))
      (character : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℂ),
      EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
        (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
        correlator ξ character f d m = 0 := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro pairing correlator ξ character
  have hodd_eq : (fun j : Idx => decide (Odd (equivariantBulkDegree degree j))) =
      equivariantBulkOdd degree := by
    funext j
    exact (equivariantBulkOdd_apply degree j).symm
  unfold EquivariantConnection.nablaQ EquivariantConnection.star
    EquivariantConnection.gradedStar
  rw [hodd_eq, if_neg hm, hf, smul_zero, mul_zero, add_zero]

end HodgeAtoms.EquivariantConnection
