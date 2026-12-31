module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_string_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_divisor
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.divisor_derivative.divisor_multiplier_expansion
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.divisor_derivative.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.symmetry_nonzero
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs.two_point_psi
import HodgeAtoms.Nodes.change.geometric_borel_zero_last
import HodgeAtoms.Nodes.change.geometric_borel_zero_product
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring.degree_two_central
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular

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

/-- The ordered fundamental solution for one letter of degree two is given by the divisor equation. -/
@[blueprint "HodgeAtoms.borelWordSolution_divisor"]
theorem borelWordSolution_divisor (action : IsRankOneTorusAction W) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2)
        (q : effectiveNumericalCurveClasses W.structureMap) (a : H),
      let h : H := DirectSum.of (fun j : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) j : Type)) 2 ξ
      algebraMap P _ (MvPolynomial.X false) * borelWordSolution W B cor q [h] a =
        (algebraMap P _ (MvPolynomial.C (equivariantDegreeTwoCharacter W ξ q) * MvPolynomial.X false) +
          (1 : A) ⊗ₜ[P] (Polynomial.C h : BorelLoopCohomologyRing (ComplexPoint W.over) ℂ)) *
          borelWordSolution W B cor q [] a := by
  intro H B cor hg ξ q a h
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  have hh : h = DirectSum.of (fun j : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) j : Type)) 2 ξ := rfl
  have hh2 : ∀ k, k ≠ 2 → h k = 0 := by
    intro k hk
    rw [hh]
    exact DirectSum.of_eq_of_ne _ _ _ hk
  have hcentral : ∀ x : H, h * x = x * h :=
    fun x => borelCohomologyRing_degree_two_central (ComplexPoint W.over) ℂ h x hh2
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)) :=
    borelLambda_aeval_punit_injective
  set χ : ℂ := equivariantDegreeTwoCharacter W ξ q with hχdef
  have hχ0 : equivariantDegreeTwoCharacter W ξ 0 = 0 := by
    rw [equivariantDegreeTwoCharacter_apply]
    simp
  have hsmulχ : ∀ y : H, χ • y = (Polynomial.C χ) • y := by
    intro y
    rw [Algebra.smul_def]
    change algebraMap ℂ H χ * y =
      Polynomial.aeval (borelLambda (ComplexPoint W.over) ℂ) (Polynomial.C χ) * y
    rw [Polynomial.aeval_C]
  have hBmul : ∀ y t : H, B (h * y) t = B y (h * t) := by
    intro y t
    have hprod : (List.ofFn ![y, h * t, 1]).prod = (List.ofFn ![h * y, t, 1]).prod := by
      have e1 : (List.ofFn ![y, h * t, 1]).prod = y * (h * t) := by simp
      have e2 : (List.ofFn ![h * y, t, 1]).prod = (h * y) * t := by simp
      rw [e1, e2, ← mul_assoc, ← hcentral y]
    have h2' := IsGeometricBorelDescendantValue.zero_product W ![y, h * t, 1] ![h * y, t, 1]
      (fun _ => 0) (B y (h * t)) (hg.1 y (h * t)) hprod
    exact geometricBorelDescendantValue_unique W hinj 3 0 ![h * y, t, 1] (fun _ => 0) _ _
      (hg.1 (h * y) t) h2'
  have hcor0 : ∀ t : H, cor 0 0 [a, h] t = B (h * a) t := by
    intro t
    have hz := geometricBorel_zero_last W B cor hg 0 2 [a, h] rfl t
    have hw : (fun i : Fin 3 => if i.val = 2 then [a, h].prod * t else 1) =
        ![1, 1, a * h * t] := by
      funext i
      fin_cases i <;> simp
    rw [hw] at hz
    have hψ : (fun i : Fin 3 => if i.val = 2 then (0 : ℕ) else 0) = (fun _ => 0) := by
      funext i
      split_ifs <;> rfl
    rw [hψ] at hz
    have hprod : (List.ofFn ![h * a, t, 1]).prod = (List.ofFn ![1, 1, a * h * t]).prod := by
      have e1 : (List.ofFn ![h * a, t, 1]).prod = (h * a) * t := by simp
      have e2 : (List.ofFn ![1, 1, a * h * t]).prod = a * h * t := by simp
      rw [e1, e2, hcentral a]
    have h1' := IsGeometricBorelDescendantValue.zero_product W ![h * a, t, 1] ![1, 1, a * h * t]
      (fun _ => 0) (B (h * a) t) (hg.1 (h * a) t) hprod
    exact geometricBorelDescendantValue_unique W hinj 3 0 ![1, 1, a * h * t] (fun _ => 0) _ _
      hz h1'
  have hcor0m : ∀ (m : ℕ) (t : H), 0 < m → cor 0 m [a, h] t = 0 := by
    intro m t hm
    exact GeometricBorelFundamentalSolutionInputs.correlator_zero_psi W hinj B cor hg m hm a h t
  obtain ⟨⟨N, bW, degreeW, ⟨one, hone⟩, hdegW⟩, -⟩ :=
    geometricBorelFundamentalSolutionRealization W action
  have hNpos : 0 < N := by have h1 := one.2; omega
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hswap : ∀ (d : effectiveNumericalCurveClasses W.structureMap), d ≠ 0 → ∀ k : ℕ,
      cor d k [a, h] = cor d k [h, a] := by
    intro d hd k
    have hlin := geometricBorelCorrelator_slot_linear W B cor hg
    have hadd := hlin.1
    have hsmul := hlin.2
    have hsum1 : ∀ (s : Finset (Fin (L + 1))) (f : Fin (L + 1) → H),
        cor d k [(∑ j ∈ s, f j), h] = ∑ j ∈ s, cor d k [f j, h] := by
      intro s f
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact correlator_slot_zero W cor (fun d k xs b => hg.2 d k xs b) hinj d k [h]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        have haddj := hadd d k [] (f j) (∑ i ∈ s, f i) [h]
        simp only [List.nil_append] at haddj
        rw [haddj, ih]
    have hsum2 : ∀ (s : Finset (Fin (L + 1))) (f : Fin (L + 1) → H),
        cor d k [h, ∑ j ∈ s, f j] = ∑ j ∈ s, cor d k [h, f j] := by
      intro s f
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        have hadd0 := hadd d k [h] (0 : H) (0 : H) []
        simp only [List.cons_append, List.nil_append, List.append_nil, add_zero] at hadd0
        exact add_left_cancel_iff.mp (by rw [add_zero]; exact hadd0.symm)
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        have haddj := hadd d k [h] (f j) (∑ i ∈ s, f i) []
        simp only [List.cons_append, List.nil_append, List.append_nil] at haddj
        rw [haddj, ih]
    have haexp : a = ∑ j, (bW.repr a j) • bW j := (bW.sum_repr a).symm
    have step1 : cor d k [a, h] = ∑ j, (bW.repr a j) • cor d k [bW j, h] := by
      conv_lhs => rw [haexp]
      rw [hsum1 Finset.univ (fun j => (bW.repr a j) • bW j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj := hsmul d k [] (bW.repr a j) (bW j) [h]
      simpa using hsj
    have step3 : cor d k [h, a] = ∑ j, (bW.repr a j) • cor d k [h, bW j] := by
      conv_lhs => rw [haexp]
      rw [hsum2 Finset.univ (fun j => (bW.repr a j) • bW j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj := hsmul d k [h] (bW.repr a j) (bW j) []
      simpa using hsj
    rw [step1, step3]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs := geometricBorelCorrelator_symmetry_nonzero W B cor hg d hd k [] (bW j) h []
      (degreeW j) 2 (hdegW j) hh2
    simp only [List.nil_append] at hs
    rw [hs]
    have hnot : ¬ (Odd (degreeW j) ∧ Odd 2) := by
      rintro ⟨-, ⟨t, ht⟩⟩
      omega
    rw [if_neg hnot]
    simp
  obtain ⟨mulh, hmulh⟩ : ∃ mulh : H →ₗ[Polynomial ℂ] H, ∀ t, mulh t = h * t := by
    refine ⟨⟨⟨fun t => h * t, fun x y => mul_add h x y⟩, fun p x => ?_⟩, fun t => rfl⟩
    show h * (p • x) = p • (h * x)
    change h * (Polynomial.aeval (borelLambda (ComplexPoint W.over) ℂ) p * x) =
      Polynomial.aeval (borelLambda (ComplexPoint W.over) ℂ) p * (h * x)
    rw [← mul_assoc, ← mul_assoc,
      (borelLambda_aeval_commute (ComplexPoint W.over) p h).eq]
  have hcordiv : ∀ (hq : q ≠ 0) (m : ℕ) (t : H), cor q m [a, h] t =
      Polynomial.C χ * (cor q m [a] t) +
        (if m = 0 then 0 else cor q (m - 1) [a] (h * t)) := by
    intro hq m t
    have hdual : cor q m [a, h] = (Polynomial.C χ) • cor q m [a] +
        (if m = 0 then 0 else (cor q (m - 1) [a]).comp mulh) := by
      refine dual_eq_of_stage_coeff _ _ (TopologicalSpace.dim W.scheme + 3) ?_
      intro s hs y
      have hs2 : 2 ≤ s := by omega
      have hdim : TopologicalSpace.dim W.scheme ≤ s := by omega
      have hs3 : 2 < s := by omega
      obtain ⟨V, hdimV, Amp, hA, BV, corV, emb, res, c, bV, hV, hemb, hdown, hsur, hc, hP, hC,
        hconst, hnil, hmul, hetaclause, hbasisV⟩ :=
        geometricBorelStage_divisor_models W L bW degreeW hdegW B cor hg s hs2 hdim
      obtain ⟨eta, hetares, hetapair⟩ := hetaclause hs3 ξ
      haveI := hdimV
      letI : IsLocallyNoetherian V.over.left := inferInstanceAs (IsLocallyNoetherian V.scheme)
      letI : LocallyOfFiniteType (V.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType V.structureMap)
      letI : SecondCountableTopology (ComplexPoint V.over) :=
        ComplexPoint.secondCountableTopology V.over
      have hemb0 : emb q ≠ 0 := fun hh => hq (hemb (hh.trans (map_zero emb).symm))
      have hdiv := ordinaryCor_divisor V BV corV hV (emb q) m eta [res a] (Or.inl hemb0) (res y)
      dsimp only at hdiv
      have e1 : corV (emb q) m (DirectSum.of _ 2 eta :: [res a]) (res y) =
          c * (cor q m [h, a] y).coeff s := by
        rw [← hetares]
        exact hC q m [h, a] y
      have e2 : corV (emb q) m [res a] (res y) = c * (cor q m [a] y).coeff s :=
        hC q m [a] y
      rw [e1, e2, hetapair q] at hdiv
      have hswap_y : cor q m [a, h] y = cor q m [h, a] y :=
        LinearMap.congr_fun (hswap q hq m) y
      by_cases hm : m = 0
      · subst hm
        simp only [if_pos rfl, ↓reduceIte] at hdiv
        simp only [if_pos rfl, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          Polynomial.coeff_add, Polynomial.coeff_zero, LinearMap.zero_apply,
          Polynomial.coeff_C_mul, add_zero]
        rw [hswap_y]
        refine mul_left_cancel₀ hc ?_
        linear_combination hdiv
      · have e3 : corV (emb q) (m - 1) [res a] (DirectSum.of _ 2 eta * res y) =
            c * (cor q (m - 1) [a] (h * y)).coeff s := by
          rw [← hetares, ← hmul]
          exact hC q (m - 1) [a] (h * y)
        simp only [if_neg hm] at hdiv
        rw [e3] at hdiv
        simp only [if_neg hm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          Polynomial.coeff_add, Polynomial.coeff_C_mul, LinearMap.comp_apply, hmulh]
        rw [hswap_y]
        refine mul_left_cancel₀ hc ?_
        linear_combination hdiv
    rw [hdual]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.comp_apply, hmulh]
  have hcoeff : ∀ i : ℤ, borelWordCoefficient W B cor q [h] a (i - 1) =
      χ • borelWordCoefficient W B cor q [] a (i - 1) +
        h * borelWordCoefficient W B cor q [] a i := by
    intro i
    by_cases hq : q = 0
    · have hχz : χ = 0 := by rw [hχdef, hq]; exact hχ0
      by_cases hi1 : i = 1
      · subst hi1
        simp [borelWordCoefficient_apply, hq, hχz]
      · by_cases hi0 : i = 0
        · subst hi0
          have hcorB : cor 0 0 [a, h] = B (h * a) := LinearMap.ext hcor0
          have hc1 : borelWordCoefficient W B cor q [h] a ((0 : ℤ) - 1) =
              B.symm (cor q 0 [a, h]) := by
            rw [borelWordCoefficient_apply, if_neg (by norm_num),
              if_pos (show ((0 : ℤ) - 1 < 0 ∧ ¬(q = 0 ∧ [h] = [])) from ⟨by norm_num, by simp⟩)]
            norm_num
          have hc2 : borelWordCoefficient W B cor q [] a ((0 : ℤ) - 1) = 0 := by
            rw [borelWordCoefficient_apply, if_neg (by norm_num),
              if_neg (show ¬((0 : ℤ) - 1 < 0 ∧ ¬(q = 0 ∧ [] = [])) by simp [hq])]
          have hc3 : borelWordCoefficient W B cor q [] a 0 = a := by
            rw [borelWordCoefficient_apply, if_pos rfl, if_pos ⟨hq, rfl⟩]
          rw [hc1, hc2, hc3, hχz, hq, hcorB]
          simp
        · by_cases hneg : i < 0
          · have hmpos : 0 < (-(i - 1)).toNat - 1 := by omega
            have hcorz : cor q ((-(i - 1)).toNat - 1) [a, h] = 0 := by
              rw [hq]
              exact LinearMap.ext fun t => hcor0m _ t hmpos
            have hc1 : borelWordCoefficient W B cor q [h] a (i - 1) =
                B.symm (cor q ((-(i - 1)).toNat - 1) [a, h]) := by
              rw [borelWordCoefficient_apply, if_neg (by omega),
                if_pos (show i - 1 < 0 ∧ ¬(q = 0 ∧ [h] = []) from ⟨by omega, by simp⟩)]
            have hc2 : borelWordCoefficient W B cor q [] a (i - 1) = 0 := by
              rw [borelWordCoefficient_apply, if_neg (by omega),
                if_neg (show ¬(i - 1 < 0 ∧ ¬(q = 0 ∧ [] = [])) by simp [hq])]
            have hc3 : borelWordCoefficient W B cor q [] a i = 0 := by
              rw [borelWordCoefficient_apply, if_neg (by omega),
                if_neg (show ¬(i < 0 ∧ ¬(q = 0 ∧ [] = [])) by simp [hq])]
            rw [hc1, hc2, hc3, hcorz]
            simp [hχz]
          · have h1 : i - 1 ≠ 0 := by omega
            have h2 : i ≠ 0 := hi0
            have h3 : ¬(i - 1 < 0) := by omega
            have h4 : ¬(i < 0) := hneg
            simp [borelWordCoefficient_apply, hq, h1, h2, h3, h4]
    · by_cases hi1 : i = 1
      · subst hi1
        simp [borelWordCoefficient_apply, hq]
      · by_cases hpos : 0 < i
        · have h1 : i - 1 ≠ 0 := by omega
          have h2 : i ≠ 0 := by omega
          have h3 : ¬(i - 1 < 0) := by omega
          have h4 : ¬(i < 0) := by omega
          simp [borelWordCoefficient_apply, h1, h2, h3, h4]
        · have hile : i ≤ 0 := by omega
          by_cases hi0 : i = 0
          · subst hi0
            have hc1 : borelWordCoefficient W B cor q [h] a ((0 : ℤ) - 1) =
                B.symm (cor q 0 [a, h]) := by
              rw [borelWordCoefficient_apply, if_neg (by norm_num),
                if_pos (show ((0 : ℤ) - 1 < 0 ∧ ¬(q = 0 ∧ [h] = [])) from
                  ⟨by norm_num, by simp⟩)]
              norm_num
            have hc2 : borelWordCoefficient W B cor q [] a ((0 : ℤ) - 1) =
                B.symm (cor q 0 [a]) := by
              rw [borelWordCoefficient_apply, if_neg (by norm_num),
                if_pos (show ((0 : ℤ) - 1 < 0 ∧ ¬(q = 0 ∧ [] = [])) from
                  ⟨by norm_num, by simp [hq]⟩)]
              norm_num
            have hc3 : borelWordCoefficient W B cor q [] a 0 = 0 := by
              rw [borelWordCoefficient_apply, if_pos rfl, if_neg (by simp [hq])]
            rw [hc1, hc2, hc3, hsmulχ]
            apply B.injective
            rw [map_add, map_smul, LinearEquiv.apply_symm_apply,
              LinearEquiv.apply_symm_apply, mul_zero, map_zero, add_zero]
            apply LinearMap.ext
            intro t
            have ht := hcordiv hq 0 t
            simp only [if_pos rfl, ↓reduceIte, add_zero] at ht
            simp only [LinearMap.smul_apply, smul_eq_mul]
            exact ht
          · have hneg : i < 0 := by omega
            have hexp1 : (-(i - 1)).toNat - 1 = (-i).toNat := by omega
            have hc1 : borelWordCoefficient W B cor q [h] a (i - 1) =
                B.symm (cor q ((-i).toNat) [a, h]) := by
              rw [borelWordCoefficient_apply, if_neg (by omega),
                if_pos (show i - 1 < 0 ∧ ¬(q = 0 ∧ [h] = []) from ⟨by omega, by simp⟩), hexp1]
            have hc2 : borelWordCoefficient W B cor q [] a (i - 1) =
                B.symm (cor q ((-i).toNat) [a]) := by
              rw [borelWordCoefficient_apply, if_neg (by omega),
                if_pos (show i - 1 < 0 ∧ ¬(q = 0 ∧ [] = []) from ⟨by omega, by simp [hq]⟩),
                hexp1]
            have hc3 : borelWordCoefficient W B cor q [] a i =
                B.symm (cor q ((-i).toNat - 1) [a]) := by
              rw [borelWordCoefficient_apply, if_neg (by omega),
                if_pos (show i < 0 ∧ ¬(q = 0 ∧ [] = []) from ⟨by omega, by simp [hq]⟩)]
            rw [hc1, hc2, hc3, hsmulχ]
            apply B.injective
            rw [map_add, map_smul, LinearEquiv.apply_symm_apply,
              LinearEquiv.apply_symm_apply]
            apply LinearMap.ext
            intro t
            have ht := hcordiv hq (-i).toNat t
            simp only [if_neg (show (-i).toNat ≠ 0 by omega)] at ht
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [hBmul, LinearEquiv.apply_symm_apply]
            exact ht
  have hexph := borelWordSolution_expansion W action B cor hg q [h] a
  have hexp0 := borelWordSolution_expansion W action B cor hg q [] a
  have hz := borelLoopExpansionAtInfinity_z_mul (ComplexPoint W.over) ℂ hexph
  have hmul := borelLoopExpansionAtInfinity_divisor_multiplier (ComplexPoint W.over) χ ξ hexp0
  have hmult_eq : algebraMap P _ (MvPolynomial.C χ * MvPolynomial.X false) =
      χ • localizedZ (ComplexPoint W.over) := by
    rw [localizedZ_def, map_mul,
      ← @IsScalarTower.algebraMap_smul ℂ (MvPolynomial Bool ℂ)
        (LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ) _ _ _ _ _ _ χ,
      MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  have hfun : (fun i => χ • borelWordCoefficient W B cor q [] a (i - 1) +
        DirectSum.of (fun j : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) j : Type)) 2 ξ *
          borelWordCoefficient W B cor q [] a i) =
      (fun i => borelWordCoefficient W B cor q [h] a (i - 1)) :=
    funext fun i => (hcoeff i).symm
  rw [hfun] at hmul
  rw [hmult_eq]
  exact borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint W.over) ℂ hz hmul

end HodgeAtoms
