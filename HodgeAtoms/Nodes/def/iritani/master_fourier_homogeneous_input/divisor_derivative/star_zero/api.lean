module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.repr_degree
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.lambda_translate_degree
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.lambda_translate_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.repr_degree
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.CategoryTheory.Monoidal.Mod

public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}

open scoped Classical in
/-- A constant section whose bulk monomial is not odd-squarefree gives the zero
quantum product: a repeated odd coordinate kills the product outright. -/
theorem star_constFam_eq_zero_of_repeated_odd
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    : let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
      letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval
        (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
        effectiveCurveAntidiagonal Y.structureMap ω
      ∀ (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H)
        (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (correlator : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
          List H → Module.Dual (Polynomial ℂ) H)
        (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
        (i : Fin (L + 1)) (d : ↥(effectiveNumericalCurveClasses Y.structureMap))
        (m : Idx →₀ ℕ) (j : Idx),
        Odd (2 - (equivariantBulkDegree degree j : ℤ)) → 1 < m j →
        EquivariantConnection.star pairing (equivariantBulkDegree degree)
          (fun j' => equivariantBulkClass Y φ j' (equivariantBulkDegree degree j'))
          correlator 2 ξ
          (fun d' m' => if d' = 0 ∧ m' = 0 then Polynomial.C (φ i) else 0) d m = 0 := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval
    (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro φ pairing correlator ξ i d m j hodd hm
  have hpar : decide (Odd (equivariantBulkDegree degree j)) = true := by
    rw [decide_eq_true_eq]
    obtain ⟨t, ht⟩ := hodd
    have hnn : (0 : ℤ) ≤ -t := by omega
    refine ⟨(-t).toNat, ?_⟩
    have hcast : ((2 * (-t).toNat + 1 : ℕ) : ℤ) = 2 * -t + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        Int.toNat_of_nonneg hnn]
    omega
  have hsq : ¬ TauCeti.OddSquarefree
      (EquivariantConnection.parity (fun j' => decide (Odd (equivariantBulkDegree degree j'))))
      m := by
    intro hm1
    rw [TauCeti.oddSquarefree_iff] at hm1
    have h1 : (EquivariantConnection.parity
        (fun j' => decide (Odd (equivariantBulkDegree degree j')))) j = 1 := by
      simp [EquivariantConnection.parity_apply, hpar]
    have h2 := hm1 j h1
    omega
  show EquivariantConnection.star pairing (equivariantBulkDegree degree)
      (fun j' => equivariantBulkClass Y φ j' (equivariantBulkDegree degree j'))
      correlator 2 ξ
      (fun d' m' => if d' = 0 ∧ m' = 0 then Polynomial.C (φ i) else 0) d m = 0
  unfold EquivariantConnection.star
  show EquivariantConnection.gradedStar pairing (fun j' => decide (Odd (equivariantBulkDegree degree j')))
      (fun j' => DirectSum.of (fun t : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
        (equivariantBulkDegree degree j')
        (equivariantBulkClass Y φ j' (equivariantBulkDegree degree j')))
      correlator (decide (Odd (2 : ℕ)))
      (DirectSum.of (fun t : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 ξ)
      (fun d' m' => if d' = 0 ∧ m' = 0 then Polynomial.C (φ i) else 0) d m = 0
  unfold EquivariantConnection.gradedStar
  generalize hc : TauCeti.OddSquarefree
    (EquivariantConnection.parity (fun j' => decide (Odd (equivariantBulkDegree degree j'))))
    m = c
  have hsq' : ¬c := by rw [hc] at hsq; exact hsq
  split_ifs <;> rfl

end HodgeAtoms
