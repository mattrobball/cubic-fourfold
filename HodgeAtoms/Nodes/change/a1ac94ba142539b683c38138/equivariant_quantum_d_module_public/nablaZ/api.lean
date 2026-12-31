module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaFamily
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.degree_shift
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import Mathlib.Algebra.Polynomial.Derivative

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms.EquivariantConnection

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}

/-- For a coefficient family homogeneous of total degree `w`, the coefficients of
`z∇_{z∂_z}` are again homogeneous, of total degree `w + 2`. -/
theorem nablaZ_mem_borelLoopIntegerDegree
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
      ∀ (dim : ℕ)
        (c₁ : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 : Type))
        (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        EquivariantConnection.nablaZ pairing (equivariantBulkDegree degree)
          (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
          correlator dim 2 c₁ f d m ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
            (w + 2 - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro pairing correlator hinputs dim c₁ d m
  let M : ℕ → Type := fun t =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)
  let bulkDeg : Idx → ℕ := equivariantBulkDegree degree
  let bulk : Idx → DirectSum ℕ M := fun j =>
    DirectSum.of M (bulkDeg j) (equivariantBulkClass Y φ j (bulkDeg j))
  let bulkOdd : Idx → Bool := equivariantBulkOdd degree
  have hodd_eq : (fun j : Idx => decide (Odd (equivariantBulkDegree degree j))) =
      bulkOdd := by
    funext j
    exact (equivariantBulkOdd_apply degree j).symm
  -- Basic degree bookkeeping for the three summands of `nablaZ`.
  have hderiv_mem : ∀ (L : ℤ) (p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ),
      p ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) L →
      Polynomial.derivative p ∈
        borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) (L - 2) := by
    intro L p hp
    rw [mem_borelLoopIntegerDegree_iff] at hp ⊢
    intro n k hk
    rw [Polynomial.coeff_derivative]
    have hcast : ((n : BorelCohomologyRing (ComplexPoint Y.over) ℂ) + 1) =
        ((n + 1 : ℕ) : BorelCohomologyRing (ComplexPoint Y.over) ℂ) := by
      push_cast
      ring
    have hpk : (p.coeff (n + 1)) k = 0 := by
      apply hp (n + 1) k
      intro h
      apply hk
      push_cast at h
      linarith
    have hscalar : p.coeff (n + 1) *
          ((n : BorelCohomologyRing (ComplexPoint Y.over) ℂ) + 1) =
        (n + 1) • p.coeff (n + 1) := by
      rw [hcast]
      exact (nsmul_eq_mul' (p.coeff (n + 1)) (n + 1)).symm
    rw [hscalar]
    have hcomp : ((n + 1) • p.coeff (n + 1)) k =
        (n + 1) • ((p.coeff (n + 1)) k) := by
      change (DirectSum.component ℂ ℕ M k ((n + 1) • p.coeff (n + 1))) =
        (n + 1) • (DirectSum.component ℂ ℕ M k (p.coeff (n + 1)))
      exact map_nsmul (DirectSum.component ℂ ℕ M k) (n + 1) (p.coeff (n + 1))
    rw [hcomp, hpk, nsmul_zero]
  have hX_mul_mem : ∀ (L : ℤ) (p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ),
      p ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) L →
      Polynomial.X * p ∈
        borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) (L + 2) := by
    intro L p hp
    rw [mem_borelLoopIntegerDegree_iff] at hp ⊢
    intro n k hk
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [Polynomial.coeff_X_mul]
      apply hp n k
      intro h
      apply hk
      push_cast
      linarith
  have hgrad_coeff : ∀ (p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) (n : ℕ),
      (gradedGradingOperator dim p).coeff n =
        gradedDegreeOperator dim (p.coeff n) := by
    intro p n
    unfold gradedGradingOperator
    rw [Polynomial.coeff_sum, Polynomial.sum_def]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp [Polynomial.coeff_monomial]
      · intro b hb hbn
        simp [Polynomial.coeff_monomial, hbn]
      · intro hnot
        exact absurd hn hnot
    · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hp0, map_zero]
      apply Finset.sum_eq_zero
      intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      simp [Polynomial.coeff_monomial, hbn]
  have hdeg_formula : ∀ (x : DirectSum ℕ M) (k : ℕ),
      gradedDegreeOperator dim x k = ((k : ℂ) / 2 - (dim : ℂ) / 2) • x k := by
    intro x k
    unfold gradedDegreeOperator
    rw [DirectSum.lmap_apply]
    rfl
  have hdeg_support : ∀ (a : DirectSum ℕ M) (k : ℕ), (∀ j ≠ k, a j = 0) →
      ∀ j ≠ k + 0, (gradedDegreeOperator dim a) j = 0 := by
    intro a k ha j hj
    rw [hdeg_formula]
    have hjk : j ≠ k := by simpa using hj
    rw [ha j hjk, smul_zero]
  have hgrad_mem : ∀ (L : ℤ) (p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ),
      p ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) L →
      gradedGradingOperator dim p ∈
        borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) L := by
    intro L p hp
    have hmap : gradedGradingOperator dim p =
        borelLoopMap (gradedDegreeOperator dim) p := by
      apply Polynomial.ext
      intro n
      rw [hgrad_coeff, borelLoopMap_coeff]
    rw [hmap]
    simpa using borelLoopMap_mem_borelLoopIntegerDegree_add
      (gradedDegreeOperator dim) 0 hdeg_support L p hp
  -- Homogeneity of the quantum product with a homogeneous class of degree `aDeg`.
  have hstar_mem : ∀ (aDeg : ℕ)
      (a' : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) aDeg : Type)),
      ∀ (f' : EquivariantConnection.Family (ComplexPoint Y.over)
        ↥(effectiveNumericalCurveClasses Y.structureMap) Idx),
      (∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        f' d m ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
          (w - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m)) →
      ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        gradedStar pairing (equivariantBulkOdd degree)
          (fun j => DirectSum.of M (bulkDeg j)
            (equivariantBulkClass Y φ j (bulkDeg j)))
          correlator (decide (Odd aDeg))
          (DirectSum.of M aDeg a') f' d m ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
            (w + (aDeg : ℤ) - novikovCurveDegree Y d -
              equivariantBulkMonomialWeight degree m) := by
    intro aDeg a' f' hf' d' m'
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
      have hcoeff_sum : ((f' e.1 q.1).sum fun n1 c =>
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
            ((f' e.1 q.1).coeff n0) e.2 q.2 := by
        rw [Polynomial.coeff_sum, Polynomial.sum_def]
        by_cases hn0 : n0 ∈ (f' e.1 q.1).support
        · rw [Finset.sum_eq_single n0]
          · simp [Polynomial.coeff_monomial]
          · intro b hb hbn
            simp [Polynomial.coeff_monomial, hbn]
          · intro hnot
            exact absurd hn0 hnot
        · have hp0 : (f' e.1 q.1).coeff n0 = 0 :=
            Polynomial.notMem_support_iff.mp hn0
          rw [hp0, gradedProductCoefficient_zero]
          apply Finset.sum_eq_zero
          intro b hb
          have hbn : b ≠ n0 := fun h => hn0 (h ▸ hb)
          simp [Polynomial.coeff_monomial, hbn]
      -- the coefficient at z-degree `n0` has Borel component `l0`
      rw [hcoeff_sum]
      by_contra hne0
      obtain ⟨k, hk, hrel⟩ := hprod_component e.2 q.2 ((f' e.1 q.1).coeff n0) l0 hne0
      have hck : ((f' e.1 q.1).coeff n0) k ≠ 0 := DFinsupp.mem_support_iff.mp hk
      have hkdeg : (k : ℤ) + 2 * (n0 : ℤ) =
          w - novikovCurveDegree Y e.1 - equivariantBulkMonomialWeight degree q.1 := by
        have hmem := hf' e.1 q.1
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
  -- Homogeneity of the bulk coordinate multiplication terms.
  have hbulk_coord_mem : ∀ (j : Idx)
      (g : EquivariantConnection.Family (ComplexPoint Y.over)
        ↥(effectiveNumericalCurveClasses Y.structureMap) Idx),
      (∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        g d m ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
          (w + (bulkDeg j : ℤ) - novikovCurveDegree Y d -
            equivariantBulkMonomialWeight degree m)) →
      ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        gradedMulCoordinate (equivariantBulkOdd degree) j g d m ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
            (w + 2 - novikovCurveDegree Y d -
              equivariantBulkMonomialWeight degree m) := by
    intro j g hg d' m'
    have hmul_apply :
        gradedMulCoordinate (equivariantBulkOdd degree) j g d' m' =
        if TauCeti.OddSquarefree
            (EquivariantConnection.parity (equivariantBulkOdd degree)) m' ∧
            m' j ≠ 0 then
          EquivariantConnection.mergeSign (equivariantBulkOdd degree)
              (Finsupp.single j 1) (m' - Finsupp.single j 1) •
            g d' (m' - Finsupp.single j 1)
        else 0 := by
      unfold gradedMulCoordinate
      rfl
    by_cases hcond : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m' ∧ m' j ≠ 0
    · rw [hmul_apply, if_pos hcond]
      apply zsmul_mem
      have hmem := hg d' (m' - Finsupp.single j 1)
      have hsub := equivariantBulkMonomialWeight_sub_single degree m' j hcond.2
      convert hmem using 2
      rw [hsub]
      ring
    · rw [hmul_apply, if_neg hcond]
      exact (borelLoopIntegerDegree _ _).zero_mem
  have hstar_bulk : ∀ (j : Idx) (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap))
      (m0 : Idx →₀ ℕ),
      gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) f d0 m0 ∈
        borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
          (w + (bulkDeg j : ℤ) - novikovCurveDegree Y d0 -
            equivariantBulkMonomialWeight degree m0) := by
    intro j d0 m0
    have h := hstar_mem (bulkDeg j)
      (equivariantBulkClass Y φ j (bulkDeg j)) f
      (by
        intro d1 m1
        simpa [bulkDeg] using hf d1 m1)
      d0 m0
    simpa [bulk, bulkDeg, bulkOdd, equivariantBulkOdd_apply] using h
  -- Unfold the operator and combine its terms.
  unfold EquivariantConnection.nablaZ EquivariantConnection.gradedNablaZ
  rw [hodd_eq]
  let target : ℤ := w + 2 - novikovCurveDegree Y d -
    equivariantBulkMonomialWeight degree m
  let P := borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) target
  have hLmem : f d m ∈
      borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        (w - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) :=
    hf d m
  have hderiv := hderiv_mem _ _ hLmem
  have hX1 : Polynomial.X * Polynomial.derivative (f d m) ∈
      borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        (w - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) := by
    convert hX_mul_mem _ _ hderiv using 2
    ring
  have hX2 : Polynomial.X * (Polynomial.X * Polynomial.derivative (f d m)) ∈ P := by
    convert hX_mul_mem _ _ hX1 using 2
    simp [P, target]
    ring
  have hgrad := hgrad_mem _ _ hLmem
  have hXgrad : Polynomial.X * gradedGradingOperator dim (f d m) ∈ P := by
    convert hX_mul_mem _ _ hgrad using 2
    simp [P, target]
    ring
  have hfirst : Polynomial.X *
      (Polynomial.X * Polynomial.derivative (f d m) +
        gradedGradingOperator dim (f d m)) ∈ P := by
    have hmul : Polynomial.X * (Polynomial.X * Polynomial.derivative (f d m) +
          gradedGradingOperator dim (f d m)) =
        Polynomial.X * (Polynomial.X * Polynomial.derivative (f d m)) +
          Polynomial.X * gradedGradingOperator dim (f d m) := by
      rw [mul_add]
    rw [hmul]
    exact P.add_mem hX2 hXgrad
  have hstar_c1 : gradedStar pairing bulkOdd bulk correlator
      (decide (Odd 2)) (DirectSum.of M 2 c₁) f d m ∈ P := by
    have h := hstar_mem 2 c₁ f hf d m
    simpa [P, target, bulk, bulkDeg, bulkOdd] using h
  have hbulkTerms : (∑ j ∈ m.support,
        (1 - (bulkDeg j : ℂ) / 2) •
          gradedMulCoordinate bulkOdd j
            (gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) f)
            d m) ∈ P := by
    apply P.sum_mem
    intro j hj
    apply P.smul_mem
    apply hbulk_coord_mem j _
    intro d0 m0
    exact hstar_bulk j d0 m0
  have hcomb : Polynomial.X *
      (Polynomial.X * Polynomial.derivative (f d m) +
        gradedGradingOperator dim (f d m)) -
      gradedStar pairing bulkOdd bulk correlator (decide (Odd 2))
        (DirectSum.of M 2 c₁) f d m -
      (∑ j ∈ m.support,
        (1 - (bulkDeg j : ℂ) / 2) •
          gradedMulCoordinate bulkOdd j
            (gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) f)
            d m) ∈ P := by
    exact P.sub_mem (P.sub_mem hfirst hstar_c1) hbulkTerms
  simpa [P, target] using hcomb

/-- If the coefficient at `(d, m)` of a family vanishes and the bulk monomial `m` is not
odd-squarefree, then the coefficient at `(d, m)` of `z∇_{z∂_z}` vanishes. -/
theorem nablaZ_apply_eq_zero_of_not_oddSquarefree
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
      (dim : ℕ)
      (c₁ : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 : Type)),
      EquivariantConnection.nablaZ pairing (equivariantBulkDegree degree)
        (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
        correlator dim 2 c₁ f d m = 0 := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro pairing correlator dim c₁
  let M : ℕ → Type := fun t =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)
  let bulkDeg : Idx → ℕ := equivariantBulkDegree degree
  let bulk : Idx → DirectSum ℕ M := fun j =>
    DirectSum.of M (bulkDeg j) (equivariantBulkClass Y φ j (bulkDeg j))
  have hodd_eq : (fun j : Idx => decide (Odd (equivariantBulkDegree degree j))) =
      equivariantBulkOdd degree := by
    funext j
    exact (equivariantBulkOdd_apply degree j).symm
  unfold EquivariantConnection.nablaZ EquivariantConnection.gradedNablaZ
  rw [hodd_eq]
  unfold gradedStar gradedMulCoordinate gradedGradingOperator
  simp [hf, hm, bulkDeg, bulk]

end HodgeAtoms.EquivariantConnection
