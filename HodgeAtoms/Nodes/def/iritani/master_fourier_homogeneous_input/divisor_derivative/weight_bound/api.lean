module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.repr_degree
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.lambda_translate_degree
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.star_constant.api
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.constant.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_bulk_step
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.api

public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}

open scoped Classical in
/-- The degree-two graded product coefficient of a degree-two class with a constant
section of total degree `degree i` is homogeneous of degree `degree i + 2`: the
coefficient of `λ^k` in the `a`-coordinate forces
`curve d + Σ_j m_j (2 - deg bulk_j) + deg a + 2 k = deg φ_i + 2`. -/
theorem star_constFam_repr_degree
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    : let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
      letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval
        (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
        effectiveCurveAntidiagonal Y.structureMap ω
      ∀ (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H)
        (hhomog : ∀ j k, k ≠ degree j → (φ j) k = 0)
        (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (correlator : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
          List H → Module.Dual (Polynomial ℂ) H)
        (hinputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator)
        (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
        (i : Fin (L + 1)) (a : Fin (L + 1))
        (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ) (k : ℕ),
        (φ.repr (EquivariantConnection.gradedProductCoefficient pairing
          (fun j => decide (Odd (equivariantBulkDegree degree j)))
          (fun j => DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
            (equivariantBulkDegree degree j)
            (equivariantBulkClass Y φ j (equivariantBulkDegree degree j)))
          correlator false
          (DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 ξ)
          (φ i) d m) a).coeff k ≠ 0 →
        (novikovCurveDegree Y d : ℤ) + equivariantBulkMonomialWeight degree m +
          (degree a : ℤ) + 2 * (k : ℤ) = ((degree i + 2 : ℕ) : ℤ) := by
  intro H
  dsimp only [H]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro φ hhomog pairing correlator hinputs ξ i a d m k hk
  letI : DecidableEq {a : ℕ // 0 < a} := LinearOrder.toDecidableEq (α := {a : ℕ // 0 < a})
  let constFam : EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) {a : ℕ // 0 < a} :=
    fun d' m' => if d' = 0 ∧ m' = 0 then Polynomial.C (φ i) else 0
  set g : H := EquivariantConnection.gradedProductCoefficient pairing
    (fun j => decide (Odd (equivariantBulkDegree degree j)))
    (fun j => DirectSum.of (fun t : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
      (equivariantBulkDegree degree j)
      (equivariantBulkClass Y φ j (equivariantBulkDegree degree j)))
    correlator false
    (DirectSum.of (fun t : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 ξ)
    (φ i) d m with hg_def
  have hconst : ∀ d' m',
      constFam d' m'
        ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
          ((degree i : ℤ) - novikovCurveDegree Y d' - equivariantBulkMonomialWeight degree m') := by
    intro d' m'
    change (if d' = 0 ∧ m' = 0 then Polynomial.C (φ i) else 0) ∈
      borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        ((degree i : ℤ) - novikovCurveDegree Y d' - equivariantBulkMonomialWeight degree m')
    by_cases hd : d' = 0 ∧ m' = 0
    · obtain ⟨rfl, rfl⟩ := hd
      rw [if_pos ⟨rfl, rfl⟩, map_zero, equivariantBulkMonomialWeight_zero]
      simp only [sub_zero]
      exact Polynomial_C_mem_borelLoopIntegerDegree (degree i) (φ i)
        (fun j hj => hhomog i j hj)
    · rw [if_neg hd]
      exact Submodule.zero_mem _
  have hchar0 : equivariantDegreeTwoCharacter Y ξ 0 = 0 := by
    rw [equivariantDegreeTwoCharacter_apply]
    exact map_zero _
  have hX0 : Polynomial.X * (equivariantDegreeTwoCharacter Y ξ d • constFam d m) = 0 := by
    change Polynomial.X * (equivariantDegreeTwoCharacter Y ξ d •
      (if d = 0 ∧ m = 0 then Polynomial.C (φ i) else 0)) = 0
    by_cases hd : d = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hd
      rw [if_pos ⟨rfl, rfl⟩, hchar0, zero_smul, mul_zero]
    · rw [if_neg hd, smul_zero, mul_zero]
  have hmem : EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
      (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
      correlator ξ (equivariantDegreeTwoCharacter Y ξ)
      constFam d m ∈
      borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        ((degree i : ℤ) + 2 - novikovCurveDegree Y d -
          equivariantBulkMonomialWeight degree m) :=
    nablaQ_mem_borelLoopIntegerDegree Y ω degree φ (degree i : ℤ) constFam hconst
      pairing correlator hinputs ξ d m
  have h1 : EquivariantConnection.star pairing (equivariantBulkDegree degree)
      (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
      correlator 2 ξ constFam d m ∈
      borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        ((degree i : ℤ) + 2 - novikovCurveDegree Y d -
          equivariantBulkMonomialWeight degree m) := by
    have hmem' := hmem
    change Polynomial.X * (equivariantDegreeTwoCharacter Y ξ d • constFam d m) +
      EquivariantConnection.star pairing (equivariantBulkDegree degree)
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
        correlator 2 ξ constFam d m ∈
      borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        ((degree i : ℤ) + 2 - novikovCurveDegree Y d -
          equivariantBulkMonomialWeight degree m) at hmem'
    rw [hX0, zero_add] at hmem'
    exact hmem'
  rw [mem_borelLoopIntegerDegree_iff] at h1
  have hstarC : EquivariantConnection.star pairing (equivariantBulkDegree degree)
      (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
      correlator 2 ξ constFam d m =
      Polynomial.C (EquivariantConnection.gradedProductCoefficient pairing
        (fun j => decide (Odd (equivariantBulkDegree degree j)))
        (fun j => DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
          (equivariantBulkDegree degree j)
          (equivariantBulkClass Y φ j (equivariantBulkDegree degree j)))
        correlator false
        (DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 ξ)
        (φ i) d m) := by
    show EquivariantConnection.gradedStar pairing
      (fun j => decide (Odd (equivariantBulkDegree degree j)))
      (fun j => DirectSum.of (fun t : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
        (equivariantBulkDegree degree j)
        (equivariantBulkClass Y φ j (equivariantBulkDegree degree j)))
      correlator (decide (Odd (2 : ℕ)))
      (DirectSum.of (fun t : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 ξ)
      constFam d m = _
    rw [show decide (Odd (2 : ℕ)) = false from by decide]
    dsimp only [constFam]
    unfold EquivariantConnection.gradedStar
    split
    · rw [Finset.sum_eq_single_of_mem (0,d)
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d))]
      · refine (Finset.sum_eq_single_of_mem (0,m)
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)) ?_).trans ?_
        · rintro ⟨p,q⟩ hp hn
          have h : p ≠ 0 := by
            rintro rfl
            exact hn (Prod.ext rfl ((zero_add q).symm.trans
              (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)))
          simp [h]
        · have hs : EquivariantConnection.mergeSign
              (fun j => decide (Odd (equivariantBulkDegree degree j))) 0 m = 1 := by
            unfold EquivariantConnection.mergeSign
            rw [fsKap_eq_pow]
            simp
          simp only [hs, Bool.false_eq_true, if_false, pow_zero, mul_one, one_smul,
            and_self, if_true]
          rw [Polynomial.sum_C_index, Polynomial.monomial_zero_left]
          rw [EquivariantConnection.gradedProductCoefficient_zero, map_zero]
      · rintro ⟨e,f⟩ he hn
        have h : e ≠ 0 := by
          rintro rfl
          exact hn (Prod.ext rfl ((zero_add f).symm.trans
            (Finset.HasAntidiagonal.mem_antidiagonal.mp he)))
        simp [h]
    · rename_i h
      have hr : ∃ j ∈ m.support,
          (fun j => decide (Odd (equivariantBulkDegree degree j))) j = true ∧ 1 < m j := by
        by_contra hh
        apply h
        rw [TauCeti.oddSquarefree_iff]
        intro j hj
        by_contra! hj'
        exact hh ⟨j, Finsupp.mem_support_iff.mpr (by omega), by
          simpa [EquivariantConnection.parity_apply] using hj, hj'⟩
      simp only [EquivariantConnection.gradedProductCoefficient,
        descendantBulkCoefficient_of_repeated
          (fun j => decide (Odd (equivariantBulkDegree degree j))) m _ hr,
        smul_zero, Finset.sum_const_zero, map_zero]
  have hCcoeff := fun n : ℕ =>
    congrArg (fun p : Polynomial H => p.coeff n) hstarC.symm
  have hCmem : Polynomial.C g ∈
      borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        ((degree i : ℤ) + 2 - novikovCurveDegree Y d -
          equivariantBulkMonomialWeight degree m) := by
    rw [mem_borelLoopIntegerDegree_iff]
    intro n k hnw
    rw [hg_def, hCcoeff n]
    exact h1 n k hnw
  rw [mem_borelLoopIntegerDegree_iff] at hCmem
  have hsmul : ∀ (p : Polynomial ℂ) (y : H),
      p • y = Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) p * y := by
    intro p y
    change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) p * y =
      Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) p * y
    rfl
  set w' := (degree i : ℤ) + 2 - novikovCurveDegree Y d -
      equivariantBulkMonomialWeight degree m with hw'_def
  by_cases hw' : 0 ≤ w'
  · have hx : ∀ t : ℕ, t ≠ w'.toNat → g t = 0 := by
      intro t ht
      have hne : (t : ℤ) + 2 * ((0 : ℕ) : ℤ) ≠ w' := by
        push_cast
        intro hcon
        replace hcon : (t : ℤ) = w' := by omega
        apply ht
        have hcast : (w'.toNat : ℤ) = w' := Int.toNat_of_nonneg (by omega)
        have h2 : (t : ℤ) = (w'.toNat : ℤ) := hcon.trans hcast.symm
        exact_mod_cast h2
      have hPC := hCmem 0 t hne
      simpa [Polynomial.coeff_C] using hPC
    have hnat : degree a + 2 * k = w'.toNat :=
      borelBasis_repr_degree hsmul φ degree hhomog g w'.toNat hx a k hk
    have hw'' : (w'.toNat : ℤ) = w' := Int.toNat_of_nonneg hw'
    have hnatZ : (degree a : ℤ) + 2 * (k : ℤ) = w' := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) hnat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
      rw [hw''] at h
      exact h
    rw [hw'_def] at hnatZ
    push_cast
    omega
  · push_neg at hw'
    have hg0 : g = 0 := by
      apply DirectSum.ext
      intro j
      have hne : (j : ℤ) + 2 * ((0 : ℕ) : ℤ) ≠ w' := by
        push_cast
        intro hcon
        replace hcon : (j : ℤ) = w' := by omega
        omega
      have hPC := hCmem 0 j hne
      simpa [Polynomial.coeff_C] using hPC
    rw [hg0] at hk
    simp at hk

end HodgeAtoms
