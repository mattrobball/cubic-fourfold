module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_singleton_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_trr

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

/-- Recursion of the ordered fundamental solution in the length of its word. -/
@[blueprint "HodgeAtoms.borelWordSolution_recursion"]
theorem borelWordSolution_recursion (action : IsRankOneTorusAction W)
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap)] :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (a : H) (na : ℕ), (∀ q, q ≠ na → a q = 0) →
      ∀ (q : effectiveNumericalCurveClasses W.structureMap) (α : J) (w : List J),
      algebraMap P _ (MvPolynomial.X false) * borelWordSolution W B cor q (cls α :: w.map cls) a =
        ∑ p ∈ Finset.antidiagonal q, ∑ U : Finset (Fin w.length),
          let l := U.sort (· ≤ ·)
          let r := Uᶜ.sort (· ≤ ·)
          bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) (l ++ r).get •
            borelWordSolution W B cor p.2 ((r.map w.get).map cls)
              (B.symm (cor p.1 0 (a :: cls α :: (l.map w.get).map cls))) := by
  intro H B cor hinputs J _instLO cls deg hcls a na ha q α w
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  have hcons : ¬(q = 0 ∧ cls α :: w.map cls = []) := by
    rintro ⟨-, h⟩
    cases h
  have hsgn : ∀ {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (e : ℕ) (y : M),
      ((-1 : R) ^ e) • y = ((-1 : ℤ) ^ e) • y := by
    intro R M _ _ _ e y
    rcases Nat.even_or_odd e with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
    · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul]
  have hsign_cast : ∀ {m : ℕ} (ℓ : Fin m → Fin w.length) (y : H),
      ((bulkKoszulSign (fun j => (deg (w.get j) : ℤ)) ℓ : Polynomial ℂ)) • y =
        bulkKoszulSign (fun j => (deg (w.get j) : ℤ)) ℓ • y := by
    intro m ℓ y
    rw [bulkKoszulSign_pow_eq]
    push_cast
    exact hsgn _ y
  have hrne : ∀ U : Finset (Fin w.length), U ≠ Finset.univ →
      (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) ≠ [] := by
    intro U hU hnil
    rw [List.map_eq_nil_iff, List.map_eq_nil_iff] at hnil
    have hlen : (Uᶜ.sort (· ≤ ·)).length = Uᶜ.card := Finset.length_sort _
    rw [hnil] at hlen
    simp only [List.length_nil] at hlen
    have hcard : Uᶜ = ∅ := Finset.card_eq_zero.mp hlen.symm
    exact hU ((Finset.compl_eq_empty_iff U).mp hcard)
  have hsign_univ : bulkKoszulSign (fun j => (deg (w.get j) : ℤ))
      (((Finset.univ.sort (· ≤ ·)) ++ (Finset.univᶜ.sort (· ≤ ·))).get) = 1 := by
    have hcompl : (Finset.univ : Finset (Fin w.length))ᶜ.sort (· ≤ ·) = [] := by
      rw [Finset.compl_univ, Finset.sort_empty]
    rw [hcompl, List.append_nil, Fin.sort_univ, bulkKoszulSign_pow_eq]
    have hnot : ∀ a b : Fin (List.finRange w.length).length,
        ¬(a < b ∧ Odd ((fun j => (deg (w.get j) : ℤ)) ((List.finRange w.length).get a)) ∧
          Odd ((fun j => (deg (w.get j) : ℤ)) ((List.finRange w.length).get b)) ∧
          (List.finRange w.length).get b < (List.finRange w.length).get a) := by
      intro a b hab
      obtain ⟨hablt, -, -, hlt⟩ := hab
      rw [List.get_finRange, List.get_finRange] at hlt
      change b.val < a.val at hlt
      change a.val < b.val at hablt
      omega
    rw [show (1 : ℤ) = (-1 : ℤ) ^ 0 from (pow_zero _).symm]
    congr 1
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (hnot a b)
  have hexp : ∀ (q' : effectiveNumericalCurveClasses W.structureMap) (w' : List H) (a' : H),
      BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ
        (borelWordSolution W B cor q' w' a') (borelWordCoefficient W B cor q' w' a') :=
    fun q' w' a' => borelWordSolution_expansion W action B cor hinputs q' w' a'
  have hL := borelLoopExpansionAtInfinity_z_mul (ComplexPoint W.over) ℂ
    (hexp q (cls α :: w.map cls) a)
  have hsum := borelLoopExpansionAtInfinity_sum (ComplexPoint W.over) ℂ
    (Finset.antidiagonal q) _ _
    (fun p _hp => borelLoopExpansionAtInfinity_sum (ComplexPoint W.over) ℂ
      (Finset.univ : Finset (Finset (Fin w.length))) _ _
      (fun (U : Finset (Fin w.length)) _hU =>
        borelLoopExpansionAtInfinity_zsmul (ComplexPoint W.over) ℂ
          (bulkKoszulSign (fun j => (deg (w.get j) : ℤ))
            (((U.sort (· ≤ ·)) ++ (Uᶜ.sort (· ≤ ·))).get))
          (hexp p.2 (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)
            (B.symm (cor p.1 0 (a :: cls α :: ((U.sort (· ≤ ·)).map w.get).map cls))))))
  have hcoeff : ∀ i : ℤ,
      borelWordCoefficient W B cor q (cls α :: w.map cls) a (i - 1) =
        ∑ p ∈ Finset.antidiagonal q, ∑ U : Finset (Fin w.length),
          bulkKoszulSign (fun j => (deg (w.get j) : ℤ))
              (((U.sort (· ≤ ·)) ++ (Uᶜ.sort (· ≤ ·))).get) •
            borelWordCoefficient W B cor p.2 (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)
              (B.symm (cor p.1 0 (a :: cls α :: ((U.sort (· ≤ ·)).map w.get).map cls))) i := by
    intro i
    simp only [borelWordCoefficient_apply]
    rcases lt_trichotomy i 0 with hi | hi | hi
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = -(((k + 1 : ℕ)) : ℤ) := ⟨(-i).toNat - 1, by omega⟩
      have hi0 : i ≠ 0 := by omega
      have hi1_0 : i - 1 ≠ 0 := by omega
      have hi1_lt : i - 1 < 0 := by omega
      have h1 : (-i).toNat - 1 = k := by rw [hk]; simp
      have h2 : (-(i - 1)).toNat - 1 = k + 1 := by
        rw [hk]
        have e : -((-(((k + 1 : ℕ)) : ℤ)) - 1) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [e, Int.toNat_natCast]
        omega
      have hDual : cor q (k + 1) (a :: cls α :: w.map cls) =
          ∑ p ∈ Finset.antidiagonal q, ∑ U : Finset (Fin w.length),
            ((bulkKoszulSign (fun j => (deg (w.get j) : ℤ))
                (((U.sort (· ≤ ·)) ++ (Uᶜ.sort (· ≤ ·))).get) : Polynomial ℂ)) •
              cor p.2 k (B.symm (cor p.1 0
                  (a :: cls α :: ((U.sort (· ≤ ·)).map w.get).map cls)) ::
                (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) := by
        apply LinearMap.ext
        intro t
        rw [geometricBorel_word_trr W action B cor hinputs cls deg hcls a (cls α) t na
          (deg α) ha (hcls α) q k w]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hH : B.symm (cor q (k + 1) (a :: cls α :: w.map cls)) =
          ∑ p ∈ Finset.antidiagonal q, ∑ U : Finset (Fin w.length),
            bulkKoszulSign (fun j => (deg (w.get j) : ℤ))
                (((U.sort (· ≤ ·)) ++ (Uᶜ.sort (· ≤ ·))).get) •
              B.symm (cor p.2 k (B.symm (cor p.1 0
                  (a :: cls α :: ((U.sort (· ≤ ·)).map w.get).map cls)) ::
                (((Uᶜ.sort (· ≤ ·)).map w.get).map cls))) := by
        rw [hDual]
        simp only [map_sum, map_smul]
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro U _hU
        exact hsign_cast _ _
      simp only [hi1_0, if_false,
        show i - 1 < 0 ∧ ¬(q = 0 ∧ cls α :: w.map cls = []) from ⟨hi1_lt, hcons⟩, if_true, h2]
      rw [hH]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro U _hU
      by_cases hexc : p.2 = 0 ∧ (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) = []
      · have hz := geometricBorel_cor_zero_singleton_eq_zero W B cor hinputs k
          (B.symm (cor p.1 0 (a :: cls α :: ((U.sort (· ≤ ·)).map w.get).map cls)))
        rw [if_neg hi0,
          if_neg (fun h : i < 0 ∧ ¬(p.2 = 0 ∧ (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) = []) =>
            h.2 hexc),
          hexc.1, hexc.2, hz, map_zero]
      · rw [if_neg hi0, if_pos ⟨hi, hexc⟩, h1]
    · subst hi
      have hexp0 : (-((0 : ℤ) - 1)).toNat - 1 = 0 := by norm_num
      rw [if_neg (show ¬((0 : ℤ) - 1 = 0) from by norm_num),
        if_pos ⟨show (0 : ℤ) - 1 < 0 by norm_num, hcons⟩, hexp0]
      have hmem : (q, 0) ∈ Finset.antidiagonal q := by simp
      rw [Finset.sum_eq_single_of_mem (q, 0) hmem]
      swap
      · intro p hp hpne
        have hp2 : p.2 ≠ 0 := by
          intro hp2
          apply hpne
          have hmem' := Finset.mem_antidiagonal.mp hp
          rw [hp2, add_zero] at hmem'
          exact Prod.ext hmem' hp2
        apply Finset.sum_eq_zero
        intro U _hU
        rw [if_pos (rfl : (0 : ℤ) = 0),
          if_neg (fun h : p.2 = 0 ∧ (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) = [] => hp2 h.1),
          smul_zero]
      rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
      swap
      · intro U _hU hU
        rw [if_pos (rfl : (0 : ℤ) = 0),
          if_neg (fun h : (q, 0).2 = 0 ∧ (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) = [] =>
            hrne U hU h.2),
          smul_zero]
      rw [if_pos (rfl : (0 : ℤ) = 0)]
      simp only [show (q, 0).2 = 0 ∧
          (((Finset.univᶜ.sort (· ≤ ·)).map w.get).map cls) = [] from ⟨rfl, by simp⟩,
        ite_true, true_and, hsign_univ, one_zsmul]
      rw [Fin.sort_univ, List.map_get_finRange]
    · have hi0 : i ≠ 0 := ne_of_gt hi
      have hnotlt : ¬(i < 0) := by omega
      by_cases h10 : i - 1 = 0
      · simp only [h10, if_true, hcons, if_false, hi0, if_false, hnotlt, false_and, if_false,
          smul_zero, Finset.sum_const_zero]
      · simp only [h10, if_false, show ¬(i - 1 < 0) from by omega, false_and, if_false, hi0,
          if_false, hnotlt, false_and, if_false, smul_zero, Finset.sum_const_zero]
  refine borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint W.over) ℂ hL ?_
  refine Eq.mp (congrArg _ (funext fun i => (hcoeff i).symm)) hsum

end HodgeAtoms
