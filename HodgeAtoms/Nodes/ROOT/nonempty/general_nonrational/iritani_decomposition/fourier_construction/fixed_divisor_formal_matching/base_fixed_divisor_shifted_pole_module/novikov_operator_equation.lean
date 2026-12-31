module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.fundamental_solution_novikov_qde
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.novikov_tangent

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The empty-bulk Novikov equation with the classical product separated
from contributions of strictly nonzero curve degrees. -/
theorem masterNovikovOperatorEquation
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
    (degree : Fin (L + 1) → ℕ) :
    let W := masterEquivariantTarget X I
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap) :=
      effectiveCurveAntidiagonal W.structureMap ω
    ∀ (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H)
      (_ : φ 0 = 1) (_ : ∀ j k, k ≠ degree j → (φ j) k = 0)
      (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W pairing cor →
      let M (d : effectiveNumericalCurveClasses W.structureMap) (r : ℕ) (y : H) : H :=
        genusZeroFundamentalSolution pairing (equivariantBulkClass W φ)
          (equivariantBulkOdd degree) cor y false d 0 r
      ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2),
        let ξH : H := DirectSum.of
          (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) 2 ξ
        let ch := equivariantDegreeTwoCharacter W ξ
        ∀ d r y, ch d • M d (r + 1) y + ξH * M d r y - M d r (ξH * y) =
          ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
            ch p.2 • M p.1 r (M p.2 1 y) := by
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  intro W H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap) :=
    effectiveCurveAntidiagonal W.structureMap ω
  intro φ hunit hhom pairing cor hin M ξ ξH ch
  let lam := borelLambda (ComplexPoint W.over) ℂ
  have comm (p : Polynomial ℂ) : Commute (Polynomial.aeval lam p) ξH := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial n c =>
      rw [Polynomial.aeval_monomial]
      have h : Commute lam ξH := borelLambda_comm (ComplexPoint W.over) ℂ ξH
      exact Commute.mul_left (Algebra.commutes c ξH) (h.pow_left n)
  let T : H →ₗ[Polynomial ℂ] H := {
    toFun := fun y => ξH * y
    map_add' := fun x y => mul_add ξH x y
    map_smul' := by
      intro p y
      change ξH * (Polynomial.aeval lam p * y) = Polynomial.aeval lam p * (ξH * y)
      rw [← mul_assoc, ← (comm p).eq, mul_assoc]
  }
  let c := fun d => Polynomial.C (ch d)
  have hc : c 0 = 0 := by
    unfold c ch
    rw [equivariantDegreeTwoCharacter_apply]
    simp
  have sc (d) (x : H) : c d • x = ch d • x := by
    change Polynomial.aeval lam (Polynomial.C (ch d)) * x = _
    rw [Polynomial.aeval_C, Algebra.smul_def (R := ℂ) (A := H) (ch d) x]
  obtain ⟨ha, hs⟩ := geometricBorelCorrelator_slot_linear W pairing cor hin
  let bulk := equivariantBulkClass W φ
  let bo := fun j => decide (Odd (degree j))
  have hq := (fundamentalSolutionNovikovQDE).2 X I g ω degree φ hunit hhom pairing cor hin ξ
  have he := novikov_operator_of_tangent_equation pairing bulk (equivariantBulkOdd degree)
    cor φ bo (fun d k => ha d k []) (fun d k => hs d k []) T c hc (by
      intro j
      let f : EquivariantConnection.Family (ComplexPoint W.over)
          (effectiveNumericalCurveClasses W.structureMap) {a : ℕ // 0 < a} :=
        fun e w => if e = 0 ∧ w = 0 then Polynomial.C (φ j) else 0
      let u := EquivariantConnection.star pairing (equivariantBulkDegree degree)
        (fun t => bulk t (equivariantBulkDegree degree t)) cor 2 ξ f
      refine ⟨fun e w => (u e w).support.sum fun k =>
        ∑ l : Fin (L+1), Finsupp.single (l, k) (φ.repr ((u e w).coeff k) l), ?_, ?_⟩
      · intro e t ht
        obtain ⟨k, hk, htk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
        obtain ⟨l, _, htl⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum htk)
        have ht' : t = (l, k) := Finset.mem_singleton.mp (Finsupp.support_single_subset htl)
        rw [ht']
        have hf : ∀ e w, ∀ k ∈ (f e w).support, k ∈ ({0} : Set ℕ) := by
          intro e' w k' hk'
          unfold f at hk'
          split at hk'
          · by_cases hj : φ j = 0
            · simp [hj] at hk'
            · rw [Polynomial.support_C hj] at hk'
              exact Finset.mem_singleton.mp hk'
          · simp at hk'
        exact EquivariantConnection.star_support_of_support pairing (equivariantBulkDegree degree)
          (fun t => bulk t (equivariantBulkDegree degree t)) cor 2 ξ f {0} hf e 0 k hk
      · intro e r
        rw [sc]
        exact hq.2 j e 0 r)
  intro d r y
  have h := he d r y
  simp only [sc] at h
  convert h using 2
  congr 1

end HodgeAtoms
