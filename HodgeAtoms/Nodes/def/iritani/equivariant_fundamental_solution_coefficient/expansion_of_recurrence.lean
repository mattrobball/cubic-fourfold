module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.spec
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity_apply
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import Mathlib.Order.Int.LeastGreatest

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

/-- Convolution by a homogeneous polynomial in the two loop parameters with nonzero complex
leading coefficient is injective on upper-bounded sequences of Borel cohomology classes. -/
theorem borelLoop_conv_injective_of_leadingCoeff_unit
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (D : ℕ) (c : ℕ → ℂ) (hcD : c D ≠ 0) :
    let Q : MvPolynomial Bool ℂ :=
      ∑ j ∈ Finset.range (D + 1),
        MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) * MvPolynomial.X false ^ j
    ∀ (b : ℤ → BorelCohomologyRing Y ℂ), (∃ N : ℤ, ∀ i > N, b i = 0) →
      (∀ i : ℤ, ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)) Q).sum
        (fun j coeff => coeff * b (i - (j : ℤ))) = 0) →
      ∀ i : ℤ, b i = 0 := by
  classical
  intro Q b hb h i
  by_contra hi
  have hQ : Q = (∑ j ∈ Finset.range (D + 1),
      MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) *
        MvPolynomial.X false ^ j) := rfl
  set u : BorelLoopCohomologyRing Y ℂ :=
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) Q with hu_def
  have hXtrue : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
      (MvPolynomial.X true) = Polynomial.C (borelLambda Y ℂ) := by
    change (borelLoopParamCenterHom Y ⟨borelLambda Y ℂ,
      Subring.mem_center_iff.mpr fun x => (borelLambda_comm Y ℂ x).symm⟩
        (MvPolynomial.X true)).1 = _
    rw [borelLoopParamCenterHom_X_true]
  have hu : u = ∑ j ∈ Finset.range (D + 1),
      Polynomial.C ((c j) • (borelLambda Y ℂ) ^ (D - j)) * Polynomial.X ^ j := by
    rw [hu_def, hQ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow,
      borelLoopAlgebra_algebraMap_C, hXtrue, borelLoopAlgebra_algebraMap_X_false]
    rw [← Polynomial.C_pow, ← Polynomial.C_mul]
    rw [(Algebra.smul_def (c j) ((borelLambda Y ℂ) ^ (D - j))).symm]
  have hu_coeff : ∀ n : ℕ, u.coeff n = ∑ j ∈ Finset.range (D + 1),
      if n = j then (c j) • (borelLambda Y ℂ) ^ (D - j) else 0 := by
    intro n
    rw [hu, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hnj : n = j <;> simp [hnj]
  have hu_natdeg : u.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hu_coeff n]
    apply Finset.sum_eq_zero
    intro j hj
    have hjle : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : n ≠ j := by omega
    simp [hne]
  have hu_D : u.coeff D = (c D) • (1 : BorelCohomologyRing Y ℂ) := by
    rw [hu_coeff D, Finset.sum_eq_single D]
    · simp
    · intro j _ hne
      have hne' : D ≠ j := fun h => hne h.symm
      simp [hne']
    · intro hD
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hD
  obtain ⟨N, hN⟩ := hb
  obtain ⟨M, hM, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => b z ≠ 0)
    ⟨N, fun z hz => by
      by_contra hlt
      exact hz (hN z (not_le.mp hlt))⟩ ⟨i, hi⟩
  have hs := h (M + (D : ℤ))
  rw [Polynomial.sum_over_range' u (fun n => by simp) (D + 1)
    (Nat.lt_succ_of_le hu_natdeg)] at hs
  have hcollapse : ∑ a ∈ Finset.range (D + 1),
      u.coeff a * b (M + (D : ℤ) - (a : ℤ)) =
      (c D • (1 : BorelCohomologyRing Y ℂ)) * b M := by
    rw [Finset.sum_eq_single D]
    · rw [hu_D]
      have hMD : M + (D : ℤ) - (D : ℤ) = M := by ring
      rw [hMD]
    · intro a ha hne
      have hale : a < D := by
        have := Finset.mem_range.mp ha
        omega
      have hbzero : b (M + (D : ℤ) - (a : ℤ)) = 0 := by
        by_contra hne0
        have hle := hmax _ hne0
        omega
      rw [hbzero, mul_zero]
    · intro hD
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hD
  rw [hcollapse] at hs
  have hsmul : (c D • (1 : BorelCohomologyRing Y ℂ)) * b M = (c D) • b M := by
    rw [smul_mul_assoc, one_mul]
  rw [hsmul] at hs
  have hbM : b M = 0 := by
    rw [← inv_smul_smul₀ hcD (b M), hs, smul_zero]
  exact hM hbM

/-- The homogeneous polynomial of degree `D` with nonzero leading `z`-coefficient lies in
the monoid of homogeneous denominators. -/
theorem homogeneous_recurrence_poly_mem_denominators
    (D : ℕ) (c : ℕ → ℂ) (hcD : c D ≠ 0) :
    (∑ j ∈ Finset.range (D + 1),
      MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) * MvPolynomial.X false ^ j) ∈
    Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
  classical
  refine Submonoid.subset_closure ⟨?_, D, ?_⟩
  · intro hQ
    have hval : (MvPolynomial.eval (fun b : Bool => if b then (0 : ℂ) else 1))
        (∑ j ∈ Finset.range (D + 1),
          MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) *
            MvPolynomial.X false ^ j) = c D := by
      rw [map_sum]
      rw [Finset.sum_eq_single D]
      · simp
      · intro j hj hne
        have hjle : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpos : D - j ≠ 0 := by omega
        simp [hpos]
      · intro hD
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hD
    rw [hQ, map_zero] at hval
    exact hcD hval.symm
  · refine MvPolynomial.IsHomogeneous.sum (Finset.range (D + 1)) (fun j =>
        MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) *
          MvPolynomial.X false ^ j) D ?_
    intro j hj
    have hjle : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := (MvPolynomial.isHomogeneous_X (R := ℂ) true).pow (D - j)
    have h2 := (MvPolynomial.isHomogeneous_X (R := ℂ) false).pow j
    have hdeg : 1 * (D - j) + 1 * j = D := by
      rw [one_mul, one_mul, Nat.sub_add_cancel hjle]
    have h3 := (MvPolynomial.IsHomogeneous.C_mul h1 (c j)).mul h2
    simpa [Nat.sub_add_cancel hjle] using h3

/-- A homogeneous linear recurrence with unit leading `z`-coefficient for the descendant
correlators produces a localized Borel loop with the required expansion at infinity. -/
theorem equivariantFundamentalSolutionCoefficient_expansion_of_recurrence
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {J : Type} [LinearOrder J] (degree : J → ℕ)
    (bulk : J → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (m : J →₀ ℕ) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      (∃ (D : ℕ) (c : ℕ → ℂ), c D ≠ 0 ∧
        ∀ (xs : List H), xs.length = m.toMultiset.toList.length + 1 →
          ∀ (b : H) (k : ℕ),
            ∑ j ∈ Finset.range (D + 1),
              Polynomial.C (c j) * Polynomial.X ^ (D - j) * cor d (k + j) xs b = 0) →
      ∀ (a : H) (n : ℕ), (∀ q ≠ n, a q = 0) →
        ∃ v : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ,
          BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ v
            (fun i : ℤ => if i ≤ 0 then
              genusZeroFundamentalSolution B bulk (fun j => decide (degree j % 2 = 1)) cor
                a (decide (n % 2 = 1)) d m (-i).toNat
              else 0) := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B cor hB hrec a n ha
  by_cases h0 : d = 0 ∧ m = 0
  · refine ⟨(1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      Polynomial.C a, ?_⟩
    change BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a)
      (fun i : ℤ => if i ≤ 0 then
        genusZeroFundamentalSolution B bulk (fun j => decide (degree j % 2 = 1)) cor
          a (decide (n % 2 = 1)) d m (-i).toNat else 0)
    have hp := borelPolynomialExpansionAtInfinity (ComplexPoint Y.over) ℂ (Polynomial.C a)
    refine Eq.mp (congrArg _ (funext fun i => ?_)) hp
    rcases lt_trichotomy i 0 with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (-i).toNat = j + 1 := ⟨(-i).toNat - 1, by omega⟩
      rw [if_neg (by omega), if_pos hi.le, hj, genusZeroFundamentalSolution_succ,
        if_pos h0]
    · subst hi
      rw [if_pos le_rfl, if_pos le_rfl, Int.toNat_zero, neg_zero, Int.toNat_zero,
        genusZeroFundamentalSolution_zero, if_pos h0, Polynomial.coeff_C_zero]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, i.toNat = j + 1 := ⟨i.toNat - 1, by omega⟩
      rw [if_pos hi.le, if_neg (by omega), hj, Polynomial.coeff_C_succ]
  · obtain ⟨D, c, hcD, hrecD⟩ := hrec
    let odd : J → Bool := fun j => decide (degree j % 2 = 1)
    let aOdd : Bool := decide (n % 2 = 1)
    let s : ℕ → H := fun k =>
      genusZeroFundamentalSolution B bulk odd cor a aOdd d m k
    have hs0 : s 0 = 0 := by
      have h := genusZeroFundamentalSolution_zero B bulk odd cor a aOdd d m
      simpa [s, h0] using h
    have hsmul_C : ∀ (r : ℂ) (x : H), (Polynomial.C r) • x = r • x := by
      intro r x
      change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)
        (Polynomial.C r) * x = r • x
      rw [Polynomial.aeval_C]
      exact (Algebra.smul_def r x).symm
    have hsmul_X : ∀ x : H, (Polynomial.X : Polynomial ℂ) • x =
        borelLambda (ComplexPoint Y.over) ℂ * x := by
      intro x
      change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)
        Polynomial.X * x = borelLambda (ComplexPoint Y.over) ℂ * x
      rw [Polynomial.aeval_X]
    have hsmul_Xpow : ∀ (r : ℕ) (x : H),
        (Polynomial.X ^ r : Polynomial ℂ) • x =
          (borelLambda (ComplexPoint Y.over) ℂ) ^ r * x := by
      intro r
      induction r with
      | zero => intro x; simp
      | succ r ih =>
        intro x
        rw [pow_succ, mul_smul, hsmul_X,
          ih (borelLambda (ComplexPoint Y.over) ℂ * x), ← mul_assoc, ← pow_succ]
    have hCmul : ∀ (r : ℂ) (n : ℕ) (x : H),
        (Polynomial.C r * Polynomial.X ^ n : Polynomial ℂ) • x =
          (r • (borelLambda (ComplexPoint Y.over) ℂ) ^ n) * x := by
      intro r n x
      rw [mul_smul, hsmul_C, hsmul_Xpow, Algebra.smul_def, Algebra.smul_def, mul_assoc]
    have hs_rec : ∀ k : ℕ,
        ∑ j ∈ Finset.range (D + 1),
          (c j • (borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j)) *
            s (k + 1 + j) = 0 := by
      intro k
      rw [← B.map_eq_zero_iff]
      have hBfun : B (∑ j ∈ Finset.range (D + 1),
          (c j • (borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j)) *
            s (k + 1 + j)) =
          ∑ j ∈ Finset.range (D + 1),
            (Polynomial.C (c j) * Polynomial.X ^ (D - j)) •
              B (s (k + 1 + j)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hCmul (c j) (D - j) (s (k + 1 + j)), map_smul]
      let sign : Polynomial ℂ :=
        (-1 : Polynomial ℂ) ^ (if aOdd then m.toMultiset.toList.countP odd else 0)
      have hsucc : ∀ j : ℕ, s (k + 1 + j) =
          sign • B.symm (descendantBulkCoefficient odd m
            (fun word => cor d (k + j) (a :: word.map bulk))) := by
        intro j
        have hidx : k + 1 + j = (k + j) + 1 := by omega
        rw [hidx]
        dsimp only [s]
        rw [genusZeroFundamentalSolution_succ B bulk odd cor a aOdd d m (k + j), if_neg h0]
      have hBval : ∀ (j : ℕ) (b : H),
          (B (s (k + 1 + j))) b =
            sign * descendantBulkCoefficient odd m
              (fun word => cor d (k + j) (a :: word.map bulk) b) := by
        intro j b
        rw [hsucc j, map_smul, LinearEquiv.apply_symm_apply]
        rw [LinearMap.smul_apply, smul_eq_mul,
          descendantBulkCoefficient_apply (m := m) odd _ b]
      ext b
      rw [hBfun]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      have hinner : ∑ j ∈ Finset.range (D + 1),
          (Polynomial.C (c j) * Polynomial.X ^ (D - j)) *
            descendantBulkCoefficient odd m
              (fun word => cor d (k + j) (a :: word.map bulk) b) = 0 := by
        by_cases hodd : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
        · rw [Finset.sum_eq_zero]
          intro j _
          rw [descendantBulkCoefficient_of_repeated odd m _ hodd, mul_zero]
        · have hDBCj : ∀ j : ℕ,
              descendantBulkCoefficient odd m
                (fun word => cor d (k + j) (a :: word.map bulk) b) =
              ((m.toMultiset.toList.length.factorial : ℚ)⁻¹) •
                ∑ word ∈ m.toMultiset.toList.permutations.toFinset,
                  (-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
                    (m.toMultiset.toList.countP odd - 1) / 2 +
                      monomialInversionCount odd word) •
                    cor d (k + j) (a :: word.map bulk) b := by
            intro j
            exact descendantBulkCoefficient_eq_sum_words odd m _ hodd
          have hterm : ∀ j ∈ Finset.range (D + 1),
              (Polynomial.C (c j) * Polynomial.X ^ (D - j)) *
                descendantBulkCoefficient odd m
                  (fun word => cor d (k + j) (a :: word.map bulk) b) =
              ((m.toMultiset.toList.length.factorial : ℚ)⁻¹) •
                ∑ word ∈ m.toMultiset.toList.permutations.toFinset,
                  (-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
                    (m.toMultiset.toList.countP odd - 1) / 2 +
                      monomialInversionCount odd word) •
                    ((Polynomial.C (c j) * Polynomial.X ^ (D - j)) *
                      cor d (k + j) (a :: word.map bulk) b) := by
            intro j _
            rw [hDBCj j]
            rw [mul_smul_comm]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun word _ => ?_
            exact mul_smul_comm _ _ _
          rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_comm]
          have hzero : (∑ word ∈ m.toMultiset.toList.permutations.toFinset,
              ∑ j ∈ Finset.range (D + 1),
                (-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
                  (m.toMultiset.toList.countP odd - 1) / 2 +
                    monomialInversionCount odd word) •
                  ((Polynomial.C (c j) * Polynomial.X ^ (D - j)) *
                    cor d (k + j) (a :: word.map bulk) b)) = 0 := by
            apply Finset.sum_eq_zero
            intro word hword
            rw [← Finset.smul_sum]
            have hperm : List.Perm word m.toMultiset.toList :=
              List.mem_permutations.mp (List.mem_toFinset.mp hword)
            have hlen : (a :: word.map bulk).length =
                m.toMultiset.toList.length + 1 := by
              rw [List.length_cons, List.length_map, hperm.length_eq]
            rw [hrecD (a :: word.map bulk) hlen b k, smul_zero]
          rw [hzero, smul_zero]
      have hstep : ∀ j ∈ Finset.range (D + 1),
          (Polynomial.C (c j) * Polynomial.X ^ (D - j)) *
            ((B (s (k + 1 + j))) b) =
          sign * ((Polynomial.C (c j) * Polynomial.X ^ (D - j)) *
            descendantBulkCoefficient odd m
              (fun word => cor d (k + j) (a :: word.map bulk) b)) := by
        intro j _
        rw [hBval j b, mul_left_comm]
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hinner, mul_zero]
    let Q : MvPolynomial Bool ℂ :=
      ∑ j ∈ Finset.range (D + 1),
        MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) * MvPolynomial.X false ^ j
    have hQmem : Q ∈ Submonoid.closure
        {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
      homogeneous_recurrence_poly_mem_denominators D c hcD
    let sQ : Submonoid.closure
        {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := ⟨Q, hQmem⟩
    let u : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ :=
      algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) Q
    let aSeq : ℤ → H := fun i => if i ≤ 0 then s (-i).toNat else 0
    let p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ :=
      ∑ i ∈ Finset.range D,
        Polynomial.C (u.sum fun j coeff => coeff * aSeq ((i : ℤ) - (j : ℤ))) *
          Polynomial.X ^ i
    let v : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ :=
      Localization.mk 1 sQ ⊗ₜ[MvPolynomial Bool ℂ] p
    refine ⟨v, ?_⟩
    change BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ v aSeq
    have hXtrue : algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)
        (MvPolynomial.X true) = Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ) := by
      change (borelLoopParamCenterHom (ComplexPoint Y.over)
        ⟨borelLambda (ComplexPoint Y.over) ℂ,
          Subring.mem_center_iff.mpr fun x =>
            (borelLambda_comm (ComplexPoint Y.over) ℂ x).symm⟩
          (MvPolynomial.X true)).1 = _
      rw [borelLoopParamCenterHom_X_true]
    have hQeq : Q = (∑ j ∈ Finset.range (D + 1),
        MvPolynomial.C (c j) * MvPolynomial.X true ^ (D - j) *
          MvPolynomial.X false ^ j) := rfl
    have hu : u = ∑ j ∈ Finset.range (D + 1),
        Polynomial.C ((c j) • (borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j)) *
          Polynomial.X ^ j := by
      dsimp only [u]
      rw [hQeq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow,
        borelLoopAlgebra_algebraMap_C, hXtrue, borelLoopAlgebra_algebraMap_X_false]
      rw [← Polynomial.C_pow, ← Polynomial.C_mul]
      rw [(Algebra.smul_def (c j)
        ((borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j))).symm]
    have hu_coeff : ∀ j ∈ Finset.range (D + 1),
        u.coeff j = (c j) • (borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j) := by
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
            (c j • (borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j)) *
              aSeq (i - (j : ℤ)) := by
      intro i
      rw [borelLoopExpansionAtInfinity_sum_range (ComplexPoint Y.over) ℂ u
        aSeq i]
      have hsub : Finset.range (u.natDegree + 1) ⊆ Finset.range (D + 1) :=
        Finset.range_mono (Nat.succ_le_succ hu_natdeg)
      refine Eq.trans (Finset.sum_subset hsub ?_) ?_
      · intro j _ hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          simp only [Finset.mem_range, not_lt] at hj; omega), zero_mul]
      · exact Finset.sum_congr rfl fun j hj => by rw [hu_coeff j hj]
    have haSeq_nonneg : ∀ i : ℤ, 0 ≤ i → aSeq i = 0 := by
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · dsimp only [aSeq]
        rw [if_neg (not_le.mpr hlt)]
      · dsimp only [aSeq]
        rw [if_pos le_rfl, neg_zero, Int.toNat_zero]
        exact hs0
    have hconv : ∀ i : ℤ,
        u.sum (fun j coeff => coeff * aSeq (i - (j : ℤ))) =
          if 0 ≤ i then p.coeff i.toNat else 0 := by
      intro i
      rw [hconv_expand i]
      rcases lt_or_ge i 0 with hi | hi
      · let k : ℕ := (-i).toNat - 1
        have hpos : 0 < (-i).toNat := Int.pos_iff_toNat_pos.mp (by omega : 0 < -i)
        have hterm : ∀ j ∈ Finset.range (D + 1),
            (c j • (borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j)) *
                aSeq (i - (j : ℤ)) =
            (c j • (borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j)) *
                s (k + 1 + j) := by
          intro j _
          congr 1
          have hneg : i - (j : ℤ) = -((k + 1 + j : ℕ) : ℤ) := by
            have hN : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
            have hk : (k : ℤ) + 1 = -i := by
              dsimp only [k]
              rw [Nat.cast_sub (by omega : 1 ≤ (-i).toNat), Nat.cast_one, hN]
              ring
            push_cast
            linarith
          dsimp only [aSeq]
          rw [hneg, if_pos (by omega : -((k + 1 + j : ℕ) : ℤ) ≤ 0)]
          congr 1
          rw [neg_neg, Int.toNat_natCast]
        rw [Finset.sum_congr rfl hterm, hs_rec k, if_neg (by omega)]
      · by_cases hlt : i < D
        · have hile : i.toNat < D := by
            have hii : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
            omega
          rw [if_pos hi]
          have hp_coeff : p.coeff i.toNat =
              u.sum (fun j coeff => coeff * aSeq (i - (j : ℤ))) := by
            dsimp only [p]
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i.toNat]
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              simp [Int.toNat_of_nonneg hi]
            · intro r _ hne
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              have hne' : i.toNat ≠ r := fun h => hne h.symm
              simp [hne']
            · intro hnot
              exact absurd (Finset.mem_range.mpr hile) hnot
          rw [hp_coeff]
          exact (hconv_expand i).symm
        · have hge : D ≤ i := by omega
          rw [if_pos hi]
          have hsum0 : ∑ j ∈ Finset.range (D + 1),
              (c j • (borelLambda (ComplexPoint Y.over) ℂ) ^ (D - j)) *
                aSeq (i - (j : ℤ)) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hjle : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hji : 0 ≤ i - (j : ℤ) := by omega
            rw [haSeq_nonneg _ hji, mul_zero]
          have hp0 : p.coeff i.toNat = 0 := by
            dsimp only [p]
            rw [Polynomial.finsetSum_coeff]
            apply Finset.sum_eq_zero
            intro r hr
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have hrD : r < D := Finset.mem_range.mp hr
            have hii : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
            have hne : i.toNat ≠ r := by omega
            simp [hne]
          rw [hsum0, hp0]
    have ha_bound : ∃ N : ℤ, ∀ i > N, aSeq i = 0 := by
      refine ⟨0, fun i hi => ?_⟩
      exact haSeq_nonneg i (by omega)
    have ha_inj : ∀ (b : ℤ → H), (∃ N : ℤ, ∀ i > N, b i = 0) →
        (∀ i : ℤ, ((algebraMap (MvPolynomial Bool ℂ)
          (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) sQ.val).sum
            (fun j coeff => coeff * b (i - (j : ℤ))) = 0) →
        ∀ i : ℤ, b i = 0 := by
      intro b hb hzero
      exact borelLoop_conv_injective_of_leadingCoeff_unit (ComplexPoint Y.over) D c hcD
        b hb hzero
    exact (borelLoopExpansionAtInfinity_iff (ComplexPoint Y.over) ℂ v aSeq).mpr
      ⟨ha_bound, sQ, p, ha_inj, rfl, hconv⟩

end HodgeAtoms
