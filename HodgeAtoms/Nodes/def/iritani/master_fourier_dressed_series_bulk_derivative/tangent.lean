module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import Mathlib.Algebra.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.algebra
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api

public section

namespace HodgeAtoms

/-- The left bulk derivative of the tangent coefficient of the unit input, at
bulk monomial `m + e_a` and loop exponent `t - 1`, is the tangent coefficient
of the single monomial input `X^k` at basis index `idx` at `m` and `t`, when
`bulk a = X^k • basis idx` has the same parity, the unit basis element is the
class `basis oneIdx` of parity false, and the correlators satisfy the string
equation, the degree-zero unit insertion, the unstable two-point vanishing,
graded neighbour symmetry, and homogeneity in the first insertion. -/
@[blueprint "master_fourier_dressed_series_bulk_derivative_tangent"]
theorem fundamentalSolutionTangentCoefficient_bulk_derivative
    {R₀ H D J I : Type*} [CommRing R₀] [Algebra ℚ R₀] [Algebra ℚ (Polynomial R₀)]
    [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H)
    (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool)
    (oneIdx : I) (honeOdd : basisOdd oneIdx = false)
    (hS1 : ∀ (d : D) (k : ℕ) (x : H) (w : List H),
      cor d (k + 1) (basis oneIdx :: x :: w) = cor d k (x :: w))
    (hS0 : ∀ (d : D) (x : H) (w : List H),
      cor d 0 (basis oneIdx :: x :: w) =
        if d = 0 ∧ w = [] then pairing x else 0)
    (hS2 : ∀ (k : ℕ) (x : H), cor 0 k [x] = 0)
    (hP : ∀ (d : D) (k : ℕ) (pre : List H) (l₁ : List J) (x y : J) (l₂ : List J),
      cor d k (pre ++ (l₁ ++ x :: y :: l₂).map bulk) =
        ((-1 : Polynomial R₀) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          cor d k (pre ++ (l₁ ++ y :: x :: l₂).map bulk))
    (hfirst : ∀ (d : D) (k : ℕ) (p : Polynomial R₀) (x : H) (xs : List H),
      cor d k ((p • x) :: xs) = p • cor d k (x :: xs))
    (a : J) (idx : I) (k : ℕ)
    (hbulka : bulk a = (Polynomial.X : Polynomial R₀) ^ k • basis idx)
    (hodda : odd a = basisOdd idx)
    (d : D) (m : J →₀ ℕ) (t : ℤ) :
    ((fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m : ℤ) :
        Polynomial R₀) •
        fundamentalSolutionTangentCoefficient pairing bulk odd cor basis basisOdd
          (fun d' m' => if d' = 0 ∧ m' = 0 then
            Finsupp.single (oneIdx, 0) ((Polynomial.X : Polynomial R₀) ^ 0) else 0)
          d (m + Finsupp.single a 1) (t - 1) =
      fundamentalSolutionTangentCoefficient pairing bulk odd cor basis basisOdd
        (fun d' m' => if d' = 0 ∧ m' = 0 then
          Finsupp.single (idx, 0) ((Polynomial.X : Polynomial R₀) ^ k) else 0)
        d m t := by
  classical
  have hmsne : m + Finsupp.single a (1 : ℕ) ≠ 0 := by
    intro h
    have h2 : (m + Finsupp.single a (1 : ℕ)) a = 0 := by
      rw [h]
      simp
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h2
    omega
  -- The abstract identity, with the bulk insertion rewritten as a monomial.
  have hkey : ∀ j : ℕ,
      ((fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m : ℤ) :
          Polynomial R₀) •
          genusZeroFundamentalSolution pairing bulk odd cor (basis oneIdx) false d
            (m + Finsupp.single a 1) (j + 1) =
        (Polynomial.X : Polynomial R₀) ^ k •
          genusZeroFundamentalSolution pairing bulk odd cor (basis idx) (basisOdd idx)
            d m j := by
    intro j
    have h := genusZeroFundamentalSolution_bulk_derivative pairing bulk odd cor
      (basis oneIdx) hS1 hS0 hS2 hP a d m j
    rw [hbulka, hodda] at h
    rw [h]
    exact genusZeroFundamentalSolution_smul pairing bulk odd cor hfirst
      ((Polynomial.X : Polynomial R₀) ^ k) (basis idx) (basisOdd idx) d m j
  -- The left Fourier coefficient vanishes when `m` repeats an odd coordinate.
  have hf0m : (¬ ∀ j, odd j = true → m j ≤ 1) →
      fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m = 0 := by
    intro hm
    obtain ⟨j, hj⟩ := not_forall.mp hm
    obtain ⟨hjodd, hjgt⟩ := not_imp.mp hj
    apply fourierLeftBulkCoefficient_eq_zero_of_repeated_odd
    refine ⟨j, ?_, ?_⟩
    · simp [hjodd]
    · have hle : ¬ m j ≤ 1 := hjgt
      have hnn := Nat.zero_le (Finsupp.single a (1 : ℕ) j)
      omega
  -- The left Fourier coefficient vanishes when `m + e_a` repeats an odd
  -- coordinate but `m` does not.
  have hf0ms : (¬ ∀ j, odd j = true → (m + Finsupp.single a (1 : ℕ)) j ≤ 1) →
      (∀ j, odd j = true → m j ≤ 1) →
      fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m = 0 := by
    intro hmsq hm
    obtain ⟨j, hj⟩ := not_forall.mp hmsq
    obtain ⟨hjodd, hjgt⟩ := not_imp.mp hj
    rw [Finsupp.add_apply] at hjgt
    apply fourierLeftBulkCoefficient_eq_zero_of_repeated_odd
    refine ⟨j, ?_, ?_⟩
    · simp [hjodd]
    · omega
  by_cases ht : t ≤ 0
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, t = -(n : ℤ) :=
      ⟨(-t).toNat, by rw [Int.toNat_of_nonneg (by omega : 0 ≤ -t)]; omega⟩
    subst hn
    by_cases hm : ∀ j, odd j = true → m j ≤ 1
    · by_cases hmsq : ∀ j, odd j = true → (m + Finsupp.single a (1 : ℕ)) j ≤ 1
      · rw [fundamentalSolutionTangentCoefficient_single pairing bulk odd cor basis
            basisOdd oneIdx 0 d (m + Finsupp.single a 1) (-(n : ℤ) - 1) hmsq,
          fundamentalSolutionTangentCoefficient_single pairing bulk odd cor basis
            basisOdd idx k d m (-(n : ℤ)) hm]
        have hk1 : bulkKoszulSign (fun j => if odd j then (1 : ℤ) else 0)
            ((m + Finsupp.single a 1).toMultiset.sort).get = 1 := by
          refine bulkKoszulSign_of_monotone _ _ ?_
          intro i j hij
          exact (List.pairwise_iff_get.mp
            (Multiset.pairwise_sort (m + Finsupp.single a 1).toMultiset (· ≤ ·))) i j hij
        have hk2 : bulkKoszulSign (fun j => if odd j then (1 : ℤ) else 0)
            (m.toMultiset.sort).get = 1 := by
          refine bulkKoszulSign_of_monotone _ _ ?_
          intro i j hij
          exact (List.pairwise_iff_get.mp
            (Multiset.pairwise_sort m.toMultiset (· ≤ ·))) i j hij
        simp only [hk1, hk2, one_smul, honeOdd]
        have h1 : (0 : ℤ) - (-(n : ℤ)) = (n : ℤ) := by ring
        have h2 : (0 : ℤ) - (-(n : ℤ) - 1) = (n : ℤ) + 1 := by ring
        rw [if_pos (by omega : (-(n : ℤ) - 1) ≤ 0), if_pos (by omega : (-(n : ℤ)) ≤ 0),
          h1, h2]
        simp only [Int.toNat_natCast, Int.toNat_add, Int.toNat_one, pow_zero, one_smul]
        exact hkey n
      · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing
            bulk odd cor basis basisOdd _ d (m + Finsupp.single a 1) (-(n : ℤ) - 1) hmsq,
          fundamentalSolutionTangentCoefficient_single pairing bulk odd cor basis
            basisOdd idx k d m (-(n : ℤ)) hm]
        have hk2 : bulkKoszulSign (fun j => if odd j then (1 : ℤ) else 0)
            (m.toMultiset.sort).get = 1 := by
          refine bulkKoszulSign_of_monotone _ _ ?_
          intro i j hij
          exact (List.pairwise_iff_get.mp
            (Multiset.pairwise_sort m.toMultiset (· ≤ ·))) i j hij
        simp only [hk2, one_smul, smul_zero]
        have h1 : (0 : ℤ) - (-(n : ℤ)) = (n : ℤ) := by ring
        rw [if_pos (by omega : (-(n : ℤ)) ≤ 0), h1]
        simp only [Int.toNat_natCast]
        have hf0 := hf0ms hmsq hm
        have hk := hkey n
        rw [hf0] at hk
        simp only [Int.cast_zero, zero_smul] at hk
        exact hk
    · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing
          bulk odd cor basis basisOdd _ d m (-(n : ℤ)) hm]
      have hf0 := hf0m hm
      rw [hf0]
      simp
  · have ht1 : 0 < t := by omega
    have hRHS : fundamentalSolutionTangentCoefficient pairing bulk odd cor basis
        basisOdd
        (fun d' m' => if d' = 0 ∧ m' = 0 then
          Finsupp.single (idx, 0) ((Polynomial.X : Polynomial R₀) ^ k) else 0)
        d m t = 0 := by
      by_cases hm : ∀ j, odd j = true → m j ≤ 1
      · rw [fundamentalSolutionTangentCoefficient_single pairing bulk odd cor basis
          basisOdd idx k d m t hm]
        simp [show ¬ t ≤ 0 by omega]
      · exact fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing
          bulk odd cor basis basisOdd _ d m t hm
    rw [hRHS]
    by_cases hmsq : ∀ j, odd j = true → (m + Finsupp.single a (1 : ℕ)) j ≤ 1
    · rw [fundamentalSolutionTangentCoefficient_single pairing bulk odd cor basis
          basisOdd oneIdx 0 d (m + Finsupp.single a 1) (t - 1) hmsq]
      by_cases ht1' : t - 1 ≤ 0
      · have ht_eq : t = 1 := by omega
        subst ht_eq
        simp [honeOdd, genusZeroFundamentalSolution_zero, hmsne]
      · simp [ht1']
    · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing
          bulk odd cor basis basisOdd _ d (m + Finsupp.single a 1) (t - 1) hmsq]
      simp

end HodgeAtoms
