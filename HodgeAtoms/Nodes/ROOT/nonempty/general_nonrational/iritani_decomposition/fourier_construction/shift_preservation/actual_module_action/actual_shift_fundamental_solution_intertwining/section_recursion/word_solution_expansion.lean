module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.expansion_of_recurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.clearing
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution.api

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

attribute [local instance] Classical.propDecidable

/-- The ordered fundamental solution is the expansion at infinity of a localized loop class. -/
@[blueprint "HodgeAtoms.borelWordSolution_expansion"]
theorem borelWordSolution_expansion (action : IsRankOneTorusAction W) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (q : effectiveNumericalCurveClasses W.structureMap) (w : List H) (a : H),
      BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ
        (borelWordSolution W B cor q w a) (borelWordCoefficient W B cor q w a) := by
  intro H B cor geom q w a
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let coeff : ℤ → H := fun i =>
    if i = 0 then (if q = 0 ∧ w = [] then a else 0)
    else if i < 0 ∧ ¬ (q = 0 ∧ w = []) then B.symm (cor q ((-i).toNat - 1) (a :: w))
    else 0
  have hcoeffeq : borelWordCoefficient W B cor q w a = coeff :=
    funext fun i => borelWordCoefficient_apply W B cor q w a i
  suffices h : ∃ v : LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ,
      BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ v (coeff) by
    obtain ⟨v, hv⟩ := h
    have hv' : BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ v
        (borelWordCoefficient W B cor q w a) := hcoeffeq ▸ hv
    have hsol : borelWordSolution W B cor q w a = v :=
      borelWordSolution_eq W B cor q w a v hv'
    rw [hsol]
    exact hv'
  by_cases h0 : q = 0 ∧ w = []
  · refine ⟨(1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      Polynomial.C a, ?_⟩
    have hp := borelPolynomialExpansionAtInfinity (ComplexPoint W.over) ℂ (Polynomial.C a)
    refine Eq.mp (congrArg _ (funext fun i => ?_)) hp
    rcases lt_trichotomy i 0 with hi | hi | hi
    · simp [coeff, h0, hi.ne, not_le.mpr hi]
    · subst i
      simp [coeff, h0]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, i.toNat = j + 1 := ⟨i.toNat - 1, by omega⟩
      simp [coeff, h0, hi.ne', hi.le, hj]
  · obtain ⟨D, raw, hD, hrec⟩ := descendantCorrelator_homogeneousRecurrence W
      action (w.length + 2) q
    let c := fun j => (raw D)⁻¹ * raw j
    have hc : c D = 1 := inv_mul_cancel₀ hD
    have hcD : c D ≠ 0 := by rw [hc]; exact one_ne_zero
    let aSeq := coeff
    have hsmul_C : ∀ (r : ℂ) (x : H), (Polynomial.C r) • x = r • x := by
      intro r x
      change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)
        (Polynomial.C r) * x = r • x
      rw [Polynomial.aeval_C]
      exact (Algebra.smul_def r x).symm
    have hsmul_X : ∀ x : H, (Polynomial.X : Polynomial ℂ) • x =
        borelLambda (ComplexPoint W.over) ℂ * x := by
      intro x
      change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)
        Polynomial.X * x = borelLambda (ComplexPoint W.over) ℂ * x
      rw [Polynomial.aeval_X]
    have hsmul_Xpow : ∀ (r : ℕ) (x : H),
        (Polynomial.X ^ r : Polynomial ℂ) • x =
          (borelLambda (ComplexPoint W.over) ℂ) ^ r * x := by
      intro r
      induction r with
      | zero => intro x; simp
      | succ r ih =>
        intro x
        rw [pow_succ, mul_smul, hsmul_X,
          ih (borelLambda (ComplexPoint W.over) ℂ * x), ← mul_assoc, ← pow_succ]
    have hCmul : ∀ (r : ℂ) (n : ℕ) (x : H),
        (Polynomial.C r * Polynomial.X ^ n : Polynomial ℂ) • x =
          (r • (borelLambda (ComplexPoint W.over) ℂ) ^ n) * x := by
      intro r n x
      rw [mul_smul, hsmul_C, hsmul_Xpow, Algebra.smul_def, Algebra.smul_def, mul_assoc]
    let Q : MvPolynomial Bool ℂ :=
      ∑ j ∈ Finset.range (D + 1),
        MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) * MvPolynomial.X false ^ j
    have hQmem : Q ∈ Submonoid.closure
        {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
      homogeneous_recurrence_poly_mem_denominators D c hcD
    let u : BorelLoopCohomologyRing (ComplexPoint W.over) ℂ :=
      algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing (ComplexPoint W.over) ℂ) Q
    have hXtrue : algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing (ComplexPoint W.over) ℂ)
        (MvPolynomial.X true) = Polynomial.C (borelLambda (ComplexPoint W.over) ℂ) := by
      change (borelLoopParamCenterHom (ComplexPoint W.over)
        ⟨borelLambda (ComplexPoint W.over) ℂ,
          Subring.mem_center_iff.mpr fun x =>
            (borelLambda_comm (ComplexPoint W.over) ℂ x).symm⟩
          (MvPolynomial.X true)).1 = _
      rw [borelLoopParamCenterHom_X_true]
    have hQeq : Q = (∑ j ∈ Finset.range (D + 1),
        MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) *
          MvPolynomial.X false ^ j) := rfl
    have hu : u = ∑ j ∈ Finset.range (D + 1),
        Polynomial.C ((c j) • (borelLambda (ComplexPoint W.over) ℂ) ^ (D - j)) *
          Polynomial.X ^ j := by
      dsimp only [u]
      rw [hQeq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow,
        borelLoopAlgebra_algebraMap_C, hXtrue, borelLoopAlgebra_algebraMap_X_false]
      rw [← Polynomial.C_pow, ← Polynomial.C_mul]
      rw [(Algebra.smul_def (c j)
        ((borelLambda (ComplexPoint W.over) ℂ) ^ (D - j))).symm]
    have hu_coeff : ∀ j ∈ Finset.range (D + 1),
        u.coeff j = (c j) • (borelLambda (ComplexPoint W.over) ℂ) ^ (D - j) := by
      intro j hj
      rw [hu, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp
      · intro m _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne' : j ≠ m := fun h => hne h.symm
        simp [hne']
      · intro hjnot
        exact absurd hj hjnot
    have hu_natdeg : u.natDegree ≤ D := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hu, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hjle : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : n ≠ j := by omega
      simp [hne]
    have hconv_expand : ∀ i : ℤ,
        u.sum (fun j coeff => coeff * aSeq (i - (j : ℤ))) =
          ∑ j ∈ Finset.range (D + 1),
            (c j • (borelLambda (ComplexPoint W.over) ℂ) ^ (D - j)) *
              aSeq (i - (j : ℤ)) := by
      intro i
      rw [borelLoopExpansionAtInfinity_sum_range (ComplexPoint W.over) ℂ u
        aSeq i]
      have hsub : Finset.range (u.natDegree + 1) ⊆ Finset.range (D + 1) :=
        Finset.range_mono (Nat.succ_le_succ hu_natdeg)
      refine Eq.trans (Finset.sum_subset hsub ?_) ?_
      · intro j _ hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          simp only [Finset.mem_range, not_lt] at hj; omega), zero_mul]
      · exact Finset.sum_congr rfl fun j hj => by rw [hu_coeff j hj]
    have hmonic : u.Monic := by
      refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one D hu_natdeg ?_
      rw [hu_coeff D (Finset.mem_range.mpr (Nat.lt_succ_self D)), hc, Nat.sub_self, pow_zero, one_smul]
    have hpos : ∀ i : ℤ, 0 < i → aSeq i = 0 := by
      intro i hi
      simp [aSeq, coeff, hi.ne', not_lt.mpr hi.le]
    have hneg : ∀ i : ℤ, i < 0 →
        u.sum (fun j t => t * aSeq (i - (j : ℤ))) = 0 := by
      intro i hi
      let k := (-i).toNat - 1
      have hs : ∀ j : ℕ, aSeq (i - (j : ℤ)) =
          B.symm (cor q (k + j) (a :: w)) := by
        intro j
        have hij : i - (j : ℤ) < 0 := by omega
        have he : (-(i - (j : ℤ))).toNat - 1 = k + j := by dsimp [k]; omega
        dsimp only [aSeq, coeff]
        rw [ite_eq_right hij.ne, ite_eq_left ⟨hij, h0⟩, he]
      rw [hconv_expand, ← B.map_eq_zero_iff, map_sum]
      apply LinearMap.ext
      intro b
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      have hr := hrec B cor geom (a :: w) (by simp) b k
      refine Eq.trans ?_ (show (Polynomial.C ((raw D)⁻¹)) * _ = 0 from
        (congrArg (fun t => (Polynomial.C ((raw D)⁻¹)) * t) hr).trans (mul_zero _))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hCmul, hs, map_smul, LinearMap.smul_apply,
        LinearEquiv.apply_symm_apply, smul_eq_mul]
      dsimp only [c]
      rw [map_mul]
      ring
    obtain ⟨num, hnum⟩ := borelLoopExpansionAtInfinity_of_monic_denominator
      (ComplexPoint W.over) Q hQmem hmonic aSeq hpos hneg
    exact ⟨_, hnum⟩

end HodgeAtoms
