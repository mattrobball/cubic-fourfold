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

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms.EquivariantConnection

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}

/-- For a coefficient family homogeneous of total degree `w` and a homogeneous class of
degree `aDeg`, the coefficients of `gradedStar` are homogeneous of total degree `w + aDeg`. -/
theorem gradedStar_mem_borelLoopIntegerDegree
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
      ∀ (aDeg : ℕ)
        (a' : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) aDeg : Type))
        (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        EquivariantConnection.gradedStar pairing (equivariantBulkOdd degree)
          (fun j => DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
            (equivariantBulkDegree degree j)
            (equivariantBulkClass Y φ j (equivariantBulkDegree degree j)))
          correlator (decide (Odd aDeg))
          (DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
            aDeg a') f d m ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
            (w + (aDeg : ℤ) - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro pairing correlator hinputs aDeg a' d' m'
  let M : ℕ → Type := fun t =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)
  let bulkDeg : Idx → ℕ := equivariantBulkDegree degree
  have hcorr_a : ∀ (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n0 : ℕ)
      (x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator d0 n0 (DirectSum.of M aDeg a' :: (x + y) :: rest) =
        correlator d0 n0 (DirectSum.of M aDeg a' :: x :: rest) +
          correlator d0 n0 (DirectSum.of M aDeg a' :: y :: rest) := by
    intro d0 n0 x y rest
    have hlin := (geometricBorelCorrelator_slot_linear Y pairing correlator hinputs).1
    exact hlin d0 n0 [DirectSum.of M aDeg a'] x y rest
  have hG_add : ∀ (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap))
      (m0 : Idx →₀ ℕ) (c1 c2 : DirectSum ℕ M),
      gradedProductCoefficient pairing (equivariantBulkOdd degree)
        (fun j => DirectSum.of M (bulkDeg j)
          (equivariantBulkClass Y φ j (bulkDeg j)))
        correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a') (c1 + c2)
        d0 m0 =
      gradedProductCoefficient pairing (equivariantBulkOdd degree)
          (fun j => DirectSum.of M (bulkDeg j)
            (equivariantBulkClass Y φ j (bulkDeg j)))
          correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a') c1 d0 m0 +
        gradedProductCoefficient pairing (equivariantBulkOdd degree)
          (fun j => DirectSum.of M (bulkDeg j)
            (equivariantBulkClass Y φ j (bulkDeg j)))
          correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a') c2 d0 m0 := by
    intro d0 m0 c1 c2
    exact gradedProductCoefficient_add pairing (equivariantBulkOdd degree)
      (fun j => DirectSum.of M (bulkDeg j)
        (equivariantBulkClass Y φ j (bulkDeg j)))
      correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
      hcorr_a c1 c2 d0 m0
  have hG_sum : ∀ (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap))
      (m0 : Idx →₀ ℕ) (S : Finset ℕ) (g : ℕ → DirectSum ℕ M),
      gradedProductCoefficient pairing (equivariantBulkOdd degree)
        (fun j => DirectSum.of M (bulkDeg j)
          (equivariantBulkClass Y φ j (bulkDeg j)))
        correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
        (∑ k ∈ S, g k) d0 m0 =
      ∑ k ∈ S, gradedProductCoefficient pairing (equivariantBulkOdd degree)
        (fun j => DirectSum.of M (bulkDeg j)
          (equivariantBulkClass Y φ j (bulkDeg j)))
        correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
        (g k) d0 m0 := by
    intro d0 m0 S g
    induction S using Finset.induction with
    | empty =>
      simp [gradedProductCoefficient_zero]
    | insert b S hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, hG_add d0 m0, ih]
  have hprod_sum : ∀ (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap))
      (m0 : Idx →₀ ℕ) (c : DirectSum ℕ M),
      gradedProductCoefficient pairing (equivariantBulkOdd degree)
        (fun j => DirectSum.of M (bulkDeg j)
          (equivariantBulkClass Y φ j (bulkDeg j)))
        correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
        c d0 m0 =
      ∑ k ∈ c.support,
        gradedProductCoefficient pairing (equivariantBulkOdd degree)
          (fun j => DirectSum.of M (bulkDeg j)
            (equivariantBulkClass Y φ j (bulkDeg j)))
          correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
          (DirectSum.of M k (c k)) d0 m0 := by
    intro d0 m0 c
    conv_lhs => rw [← DirectSum.sum_support_of c]
    exact hG_sum d0 m0 c.support (fun k => DirectSum.of M k (c k))
  have hprod_component : ∀ (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap))
      (m0 : Idx →₀ ℕ) (c : DirectSum ℕ M) (l0 : ℕ),
      (gradedProductCoefficient pairing (equivariantBulkOdd degree)
        (fun j => DirectSum.of M (bulkDeg j)
          (equivariantBulkClass Y φ j (bulkDeg j)))
        correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
        c d0 m0) l0 ≠ 0 →
      ∃ k ∈ c.support,
        (l0 : ℤ) = (aDeg : ℤ) + (k : ℤ) - novikovCurveDegree Y d0 -
          equivariantBulkMonomialWeight degree m0 := by
    intro d0 m0 c l0 hl0
    by_contra hno
    push_neg at hno
    apply hl0
    rw [hprod_sum d0 m0 c]
    have hcomp : ∀ k ∈ c.support,
        (gradedProductCoefficient pairing (equivariantBulkOdd degree)
          (fun j => DirectSum.of M (bulkDeg j)
            (equivariantBulkClass Y φ j (bulkDeg j)))
          correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
          (DirectSum.of M k (c k)) d0 m0) l0 = 0 := by
      intro k hk
      by_contra hkne
      have hrel := productCoefficient_component_eq (Y := Y) (degree := degree) (φ := φ)
        pairing correlator hinputs.1
        (fun d1 xs b => by
          have h := hinputs.2 d1 0 xs b
          simpa using h)
        d0 m0 aDeg k a' (c k) l0 hkne
      exact hno k hk hrel
    change (DirectSum.component ℂ ℕ M l0)
      (∑ k ∈ c.support,
        gradedProductCoefficient pairing (equivariantBulkOdd degree)
          (fun j => DirectSum.of M (bulkDeg j)
            (equivariantBulkClass Y φ j (bulkDeg j)))
          correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
          (DirectSum.of M k (c k)) d0 m0) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    exact hcomp k hk
  unfold gradedStar
  by_cases hm' : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m'
  · rw [if_pos hm']
    apply Submodule.sum_mem
    intro e he
    apply Submodule.sum_mem
    intro q hq
    apply zsmul_mem
    rw [mem_borelLoopIntegerDegree_iff]
    intro n0 l0 hnl0
    have hcoeff_sum : ((f e.1 q.1).sum fun n1 c =>
          Polynomial.monomial n1
            (gradedProductCoefficient pairing (equivariantBulkOdd degree)
              (fun j => DirectSum.of M (bulkDeg j)
                (equivariantBulkClass Y φ j (bulkDeg j)))
              correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
              c e.2 q.2)).coeff n0 =
        gradedProductCoefficient pairing (equivariantBulkOdd degree)
          (fun j => DirectSum.of M (bulkDeg j)
            (equivariantBulkClass Y φ j (bulkDeg j)))
          correlator (decide (Odd aDeg)) (DirectSum.of M aDeg a')
          ((f e.1 q.1).coeff n0) e.2 q.2 := by
      rw [Polynomial.coeff_sum, Polynomial.sum_def]
      by_cases hn0 : n0 ∈ (f e.1 q.1).support
      · rw [Finset.sum_eq_single n0]
        · simp [Polynomial.coeff_monomial]
        · intro b hb hbn
          simp [Polynomial.coeff_monomial, hbn]
        · intro hnot
          exact absurd hn0 hnot
      · have hp0 : (f e.1 q.1).coeff n0 = 0 :=
          Polynomial.notMem_support_iff.mp hn0
        rw [hp0, gradedProductCoefficient_zero]
        apply Finset.sum_eq_zero
        intro b hb
        have hbn : b ≠ n0 := fun h => hn0 (h ▸ hb)
        simp [Polynomial.coeff_monomial, hbn]
    rw [hcoeff_sum]
    by_contra hne0
    obtain ⟨k, hk, hrel⟩ := hprod_component e.2 q.2 ((f e.1 q.1).coeff n0) l0 hne0
    have hck : ((f e.1 q.1).coeff n0) k ≠ 0 := DFinsupp.mem_support_iff.mp hk
    have hkdeg : (k : ℤ) + 2 * (n0 : ℤ) =
        w - novikovCurveDegree Y e.1 - equivariantBulkMonomialWeight degree q.1 := by
      have hmem := hf e.1 q.1
      rw [mem_borelLoopIntegerDegree_iff] at hmem
      by_contra hne_deg
      exact hck (hmem n0 k hne_deg)
    have heq_d : e.1 + e.2 = d' := by simpa using he
    have hq_m : q.1 + q.2 = m' := by simpa using hq
    have htarget : (l0 : ℤ) + 2 * (n0 : ℤ) =
        w + (aDeg : ℤ) - novikovCurveDegree Y d' -
          equivariantBulkMonomialWeight degree m' := by
      have hdegadd : novikovCurveDegree Y d' =
          novikovCurveDegree Y e.1 + novikovCurveDegree Y e.2 := by
        rw [← heq_d, map_add]
      have hwtadd : equivariantBulkMonomialWeight degree m' =
          equivariantBulkMonomialWeight degree q.1 +
            equivariantBulkMonomialWeight degree q.2 := by
        rw [← hq_m, equivariantBulkMonomialWeight_add]
      rw [hdegadd, hwtadd]
      linarith
    exact hnl0 htarget
  · rw [if_neg hm']
    exact (borelLoopIntegerDegree _ _).zero_mem

/-- For a coefficient family homogeneous of total degree `w`, the coefficients of
`z∇_{θ^a}` are again homogeneous, of total degree `w + equivariantBulkDegree degree a`. -/
theorem nablaTheta_mem_borelLoopIntegerDegree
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
      ∀ (a : Idx)
        (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        EquivariantConnection.nablaTheta pairing (equivariantBulkDegree degree)
          (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
          correlator a f d m ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
            (w + (equivariantBulkDegree degree a : ℤ) - novikovCurveDegree Y d -
              equivariantBulkMonomialWeight degree m) := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro pairing correlator hinputs a d m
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
  unfold EquivariantConnection.nablaTheta EquivariantConnection.derivative
    EquivariantConnection.star
  rw [hodd_eq]
  apply (borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) _).add_mem
  · rw [x_mul_smul]
    apply zsmul_mem
    have hmem := hf d (m + Finsupp.single a 1)
    have hX := hX_mul_mem _ _ hmem
    convert hX using 2
    rw [equivariantBulkMonomialWeight_add, equivariantBulkMonomialWeight_single degree a 1]
    ring
  · have h := gradedStar_mem_borelLoopIntegerDegree Y ω degree φ w f hf
      pairing correlator hinputs (equivariantBulkDegree degree a)
      (equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) d m
    exact h

/-- If the bulk monomial `m` is not odd-squarefree, then the coefficient at `(d, m)` of
`z∇_{θ^a}(f)` is zero. -/
theorem nablaTheta_apply_eq_zero_of_not_oddSquarefree
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (f : EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx)
    (a : Idx)
    (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ)
    (hm : ¬ TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
        List H → Module.Dual (Polynomial ℂ) H),
      EquivariantConnection.nablaTheta pairing (equivariantBulkDegree degree)
        (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
        correlator a f d m = 0 := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro pairing correlator
  have hodd_eq : (fun j : Idx => decide (Odd (equivariantBulkDegree degree j))) =
      equivariantBulkOdd degree := by
    funext j
    exact (equivariantBulkOdd_apply degree j).symm
  unfold EquivariantConnection.nablaTheta EquivariantConnection.derivative
    EquivariantConnection.star EquivariantConnection.gradedStar
  rw [hodd_eq, if_neg hm]
  have hrep : ∃ i : Idx,
      Odd ((fun k : Idx => if equivariantBulkOdd degree k then (1 : ℤ) else 0) i) ∧
        1 < m i + Finsupp.single a 1 i := by
    rw [TauCeti.oddSquarefree_iff] at hm
    push_neg at hm
    obtain ⟨i, hpar, hgt⟩ := hm
    have hodd_i : equivariantBulkOdd degree i = true := by
      cases h : equivariantBulkOdd degree i with
      | false =>
        rw [EquivariantConnection.parity_apply, h] at hpar
        simp at hpar
      | true => rfl
    refine ⟨i, ?_, ?_⟩
    · show Odd (if equivariantBulkOdd degree i then (1 : ℤ) else 0)
      rw [hodd_i]
      exact odd_one
    · have h1 : 1 < m i := by omega
      have h2 : 0 ≤ Finsupp.single a 1 i := Nat.zero_le _
      omega
  rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd _ a m hrep]
  simp

end HodgeAtoms.EquivariantConnection

