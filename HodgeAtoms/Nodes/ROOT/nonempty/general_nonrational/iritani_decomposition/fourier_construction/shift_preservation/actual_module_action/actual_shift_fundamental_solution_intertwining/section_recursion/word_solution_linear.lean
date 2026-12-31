module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_expansion

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]

/-- The ordered solution is linear in its class, and it is the identity in class zero without
letters. -/
@[blueprint "HodgeAtoms.borelWordSolution_linear"]
theorem borelWordSolution_linear (action : IsRankOneTorusAction W) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (q : effectiveNumericalCurveClasses W.structureMap) (w : List H) (a a' : H)
        (p : Polynomial ℂ),
      borelWordSolution W B cor q w (a + a') =
        borelWordSolution W B cor q w a + borelWordSolution W B cor q w a' ∧
      borelWordSolution W B cor q w (p • a) =
        algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) p) •
          borelWordSolution W B cor q w a ∧
      borelWordSolution W B cor 0 [] a =
        (1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing (ComplexPoint W.over) ℂ) := by
  classical
  intro H B cor hinputs q w a a' p
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  have hin : ∀ (d : effectiveNumericalCurveClasses W.structureMap) (k : ℕ)
      (xs : List (BorelCohomologyRing (ComplexPoint W.over) ℂ))
      (b : BorelCohomologyRing (ComplexPoint W.over) ℂ),
      IsGeometricBorelDescendantValue W (xs ++ [b]).length d (xs ++ [b]).get
        (fun i => if i.val = xs.length then k else 0) (cor d k xs b) :=
    fun d k xs b => hinputs.2 d k xs b
  have hinj : Function.Injective
      (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)) :=
    borelLambda_aeval_punit_injective
  have hcoeff_add : ∀ i : ℤ,
      borelWordCoefficient W B cor q w (a + a') i =
        borelWordCoefficient W B cor q w a i + borelWordCoefficient W B cor q w a' i := by
    intro i
    have hadd : ∀ k : ℕ, cor q k ((a + a') :: w) = cor q k (a :: w) + cor q k (a' :: w) :=
      fun k => correlator_slot_add W cor hin hinj q k a a' w
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hs : q = 0 ∧ w = []
      · simp [borelWordCoefficient_apply, hs]
      · simp [borelWordCoefficient_apply, hs]
    · by_cases hneg : i < 0 ∧ ¬ (q = 0 ∧ w = [])
      · simp only [borelWordCoefficient_apply, if_neg hi0, if_pos hneg]
        rw [hadd, map_add]
      · simp only [borelWordCoefficient_apply, if_neg hi0, if_neg hneg, add_zero]
  have hcoeff_smul : ∀ i : ℤ,
      borelWordCoefficient W B cor q w (p • a) i =
        p • borelWordCoefficient W B cor q w a i := by
    intro i
    have hsmul : ∀ k : ℕ, cor q k ((p • a) :: w) = p • cor q k (a :: w) :=
      fun k => correlator_slot_smul W cor hin hinj q k p a w
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hs : q = 0 ∧ w = []
      · simp [borelWordCoefficient_apply, hs]
      · simp [borelWordCoefficient_apply, hs]
    · by_cases hneg : i < 0 ∧ ¬ (q = 0 ∧ w = [])
      · simp only [borelWordCoefficient_apply, if_neg hi0, if_pos hneg]
        rw [hsmul, map_smul]
      · simp only [borelWordCoefficient_apply, if_neg hi0, if_neg hneg, smul_zero]
  have hexp : ∀ z : BorelCohomologyRing (ComplexPoint W.over) ℂ,
      BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ
        (borelWordSolution W B cor q w z) (borelWordCoefficient W B cor q w z) :=
    fun z => borelWordSolution_expansion W action B cor hinputs q w z
  have hfirst : borelWordSolution W B cor q w (a + a') =
      borelWordSolution W B cor q w a + borelWordSolution W B cor q w a' := by
    refine borelWordSolution_eq W B cor q w (a + a') _ ?_
    have h := borelLoopExpansionAtInfinity_add (ComplexPoint W.over) ℂ (hexp a) (hexp a')
    rw [show (fun i => borelWordCoefficient W B cor q w a i +
          borelWordCoefficient W B cor q w a' i) =
        borelWordCoefficient W B cor q w (a + a') from
      funext fun i => (hcoeff_add i).symm] at h
    exact h
  have hXsmul : ∀ x : BorelCohomologyRing (ComplexPoint W.over) ℂ,
      (Polynomial.X : Polynomial ℂ) • x = borelLambda (ComplexPoint W.over) ℂ * x := by
    intro x
    show (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) Polynomial.X) • x = _
    rw [Polynomial.aeval_X, smul_eq_mul]
  have hCsmul : ∀ (c0 : ℂ) (x : BorelCohomologyRing (ComplexPoint W.over) ℂ),
      (Polynomial.C c0 : Polynomial ℂ) • x = c0 • x := by
    intro c0 x
    show (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)
      (Polynomial.C c0)) • x = _
    rw [Polynomial.aeval_C, smul_eq_mul, Algebra.smul_def]
  have hgen : ∀ {v : LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ}
      {c : ℤ → BorelCohomologyRing (ComplexPoint W.over) ℂ},
      BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ v c →
      BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ
        ((algebraMap P A (MvPolynomial.X true)) • v)
        (fun i => borelLambda (ComplexPoint W.over) ℂ * c i) := by
    intro v c hv
    obtain ⟨⟨N, hN⟩, s, pnum, hinj, hv_eq, hconv⟩ :=
      (borelLoopExpansionAtInfinity_iff (ComplexPoint W.over) ℂ v c).mp hv
    refine (borelLoopExpansionAtInfinity_iff (ComplexPoint W.over) ℂ _ _).mpr
      ⟨⟨N, fun i hi => by simp [hN i hi]⟩, s,
        (algebraMap P (BorelLoopCohomologyRing (ComplexPoint W.over) ℂ)
          (MvPolynomial.X true)) * pnum, hinj, ?_, ?_⟩
    · rw [hv_eq]
      calc (algebraMap P A (MvPolynomial.X true)) •
            (Localization.mk 1 s ⊗ₜ[P] pnum)
          = ((MvPolynomial.X true : P) • Localization.mk 1 s) ⊗ₜ[P] pnum := by
            rw [TensorProduct.smul_tmul']
            congr 1
            simp [Algebra.smul_def]
        _ = Localization.mk 1 s ⊗ₜ[P] ((MvPolynomial.X true : P) • pnum) :=
            TensorProduct.smul_tmul _ _ _
        _ = Localization.mk 1 s ⊗ₜ[P]
              (algebraMap P (BorelLoopCohomologyRing (ComplexPoint W.over) ℂ)
                (MvPolynomial.X true) * pnum) := by
            rw [Algebra.smul_def]
    · intro i
      have hsum : ((algebraMap P (BorelLoopCohomologyRing (ComplexPoint W.over) ℂ)) s.val).sum
            (fun j cc => cc * (borelLambda (ComplexPoint W.over) ℂ * c (i - (j : ℤ)))) =
          borelLambda (ComplexPoint W.over) ℂ *
            ((algebraMap P (BorelLoopCohomologyRing (ComplexPoint W.over) ℂ)) s.val).sum
              (fun j cc => cc * c (i - (j : ℤ))) := by
        rw [borelLoopExpansionAtInfinity_sum_range (ComplexPoint W.over) ℂ _
            (fun t => borelLambda (ComplexPoint W.over) ℂ * c t) i,
          borelLoopExpansionAtInfinity_sum_range (ComplexPoint W.over) ℂ _ c i,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc, borelLoopExpansionAtInfinity_coeff_comm, mul_assoc]
      rw [hsum, hconv i]
      by_cases hi : 0 ≤ i
      · rw [if_pos hi, if_pos hi, borelLoopAlgebra_algebraMap_X_true,
          Polynomial.coeff_C_mul]
      · rw [if_neg hi, if_neg hi, mul_zero]
  have hexp_gen : ∀ (r : Polynomial ℂ)
      {v : LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ}
      {c : ℤ → BorelCohomologyRing (ComplexPoint W.over) ℂ},
      BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ v c →
      BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ
        ((algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) r)) • v)
        (fun i => r • c i) := by
    intro r
    induction r using Polynomial.induction_on with
    | C c0 =>
      intro v c hv
      have hscalar : (algebraMap P A
            (Polynomial.aeval (MvPolynomial.X true : P) (Polynomial.C c0))) • v = c0 • v := by
        have e1 : Polynomial.aeval (MvPolynomial.X true : P) (Polynomial.C c0) =
            algebraMap ℂ P c0 := by simp
        calc (algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P)
              (Polynomial.C c0))) • v
            = (algebraMap ℂ P c0) • v := by
              rw [e1]
              exact IsScalarTower.algebraMap_smul A (algebraMap ℂ P c0) v
          _ = c0 • v := by
              exact IsScalarTower.algebraMap_smul P c0 v
      rw [hscalar]
      have h := borelLoopExpansionAtInfinity_smul (ComplexPoint W.over) ℂ c0 hv
      rw [show (fun i => (Polynomial.C c0 : Polynomial ℂ) • c i) =
          (fun i => c0 • c i) from funext fun i => hCsmul c0 (c i)]
      exact h
    | add p q ihp ihq =>
      intro v c hv
      have hscalar : algebraMap P A
            (Polynomial.aeval (MvPolynomial.X true : P) (p + q)) =
          algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) p) +
            algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) q) := by
        simp [map_add]
      rw [hscalar, add_smul]
      have h := borelLoopExpansionAtInfinity_add (ComplexPoint W.over) ℂ (ihp hv) (ihq hv)
      rw [show (fun i => (p + q) • c i) = (fun i => p • c i + q • c i) from
        funext fun i => add_smul p q (c i)]
      exact h
    | monomial n c0 ih =>
      intro v c hv
      have hring : (Polynomial.C c0 * Polynomial.X ^ (n + 1)) =
          Polynomial.X * (Polynomial.C c0 * Polynomial.X ^ n) := by
        rw [pow_succ]
        ring
      have hscalar : algebraMap P A
            (Polynomial.aeval (MvPolynomial.X true : P)
              (Polynomial.C c0 * Polynomial.X ^ (n + 1))) =
          algebraMap P A (MvPolynomial.X true) *
            algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P)
              (Polynomial.C c0 * Polynomial.X ^ n)) := by
        rw [hring]
        simp [map_mul]
      have h := hgen (ih hv)
      rw [hscalar, mul_smul]
      rw [show (fun i => (Polynomial.C c0 * Polynomial.X ^ (n + 1)) • c i) =
          (fun i => borelLambda (ComplexPoint W.over) ℂ *
            ((Polynomial.C c0 * Polynomial.X ^ n) • c i)) from
        funext fun i => by rw [hring, mul_smul, hXsmul]]
      exact h
  have hsecond : borelWordSolution W B cor q w (p • a) =
      algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) p) •
        borelWordSolution W B cor q w a := by
    refine borelWordSolution_eq W B cor q w (p • a) _ ?_
    have h := hexp_gen p (hexp a)
    rw [show (fun i => p • borelWordCoefficient W B cor q w a i) =
        borelWordCoefficient W B cor q w (p • a) from
      funext fun i => (hcoeff_smul i).symm] at h
    exact h
  have hthird : borelWordSolution W B cor 0 [] a =
      (1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing (ComplexPoint W.over) ℂ) := by
    refine borelWordSolution_eq W B cor 0 [] a _ ?_
    have hseq : borelWordCoefficient W B cor 0 [] a =
        (fun i => if 0 ≤ i then
          (Polynomial.C a : BorelLoopCohomologyRing (ComplexPoint W.over) ℂ).coeff
            i.toNat else 0) := by
      funext i
      by_cases hi0 : i = 0
      · subst hi0
        simp [borelWordCoefficient_apply]
      · by_cases hi : 0 ≤ i
        · have htn : i.toNat ≠ 0 := by
            rw [Ne, Int.toNat_eq_zero]
            omega
          simp [borelWordCoefficient_apply, hi0, hi, Polynomial.coeff_C, htn]
        · simp [borelWordCoefficient_apply, hi0, hi]
    rw [hseq]
    exact borelPolynomialExpansionAtInfinity (ComplexPoint W.over) ℂ (Polynomial.C a)
  exact ⟨hfirst, hsecond, hthird⟩

end HodgeAtoms
