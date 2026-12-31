module

public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Algebraic helpers for the ordinary divisor equation of the fundamental solution

General module-level lemmas:
* `fundamentalSolutionTangentCoefficient_delta`: tangent coefficient of a delta input at `(0, 0)`
  over an arbitrary commutative `ℚ`-algebra `A`;
* `fundamentalSolutionTangentCoefficient_sum` and `genusZeroFundamentalSolution_sum`: finite-sum
  additivity;
* `pairing_symm_comp_mulLeft`: adjointness of left multiplication for a symmetric pairing.
-/

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

/-- The tangent coefficient of the delta input `1` at `(o, 0)` supported at degree `0` and
monomial `0`, evaluated at loop exponent `-r` and an odd-squarefree bulk monomial `m`, is the
level-`r` genus-zero fundamental solution coefficient of `basis o`. -/
theorem fundamentalSolutionTangentCoefficient_delta
    {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (o : I) (d : D) (m : J →₀ ℕ) (r : ℕ)
    (hodd : ∀ j, bulkOdd j = true → m j ≤ 1) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (fun d' m' => if d' = 0 ∧ m' = 0 then Finsupp.single (o, 0) (1 : A) else 0)
        d m (-(r : ℤ)) =
      genusZeroFundamentalSolution pairing bulk bulkOdd correlator
        (basis o) (basisOdd o) d m r := by
  classical
  have hpoly0 : ∀ (d'' : D) (m'' : J →₀ ℕ),
      fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (0 : (I × ℕ) →₀ A) d'' m'' (-(r : ℤ)) = 0 := by
    intro d'' m''
    have h0 : (0 : (I × ℕ) →₀ A) = (0 : I →₀ A).mapDomain (fun l => (l, 0)) := by
      simp
    rw [h0, fundamentalSolutionPolynomialCoefficient_mapDomain_zero]
    simp
  rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis
    basisOdd _ d m (-(r : ℤ)) hodd]
  rw [Finset.sum_eq_single (0, d)]
  · rw [Finset.sum_eq_single (0, m)]
    · dsimp only
      rw [ite_eq_left (show (0 : D) = 0 ∧ (0 : J →₀ ℕ) = 0 from ⟨rfl, rfl⟩),
        show (0 : J →₀ ℕ).toMultiset.sort (· ≤ ·) = [] by simp, List.nil_append,
        bulkKoszulSign_of_monotone _
          ((m.toMultiset.sort (fun a b => a ≤ b)).get)
          (List.pairwise_iff_get.mp
            (Multiset.pairwise_sort m.toMultiset (fun a b => a ≤ b))),
        one_zsmul]
      have hsing : Finsupp.single (o, 0) (1 : A) =
          (Finsupp.single o (1 : A)).mapDomain (fun l => (l, 0)) := by
        rw [Finsupp.mapDomain_single]
      rw [hsing, fundamentalSolutionPolynomialCoefficient_mapDomain_zero,
        Finsupp.sum_single_index (by simp), one_smul]
    · intro powers hpowers hne
      by_cases h1 : powers.1 = 0
      · exfalso
        apply hne
        rw [Prod.ext_iff]
        have hsum := Finset.mem_antidiagonal.mp hpowers
        exact ⟨h1, by rw [h1, zero_add] at hsum; exact hsum⟩
      · dsimp only
        rw [ite_eq_right (by rintro ⟨-, h2⟩; exact h1 h2 : ¬ ((0 : D) = 0 ∧ powers.1 = 0)),
          hpoly0, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add m)) hmem
  · intro degrees hdegrees hne
    by_cases h1 : degrees.1 = 0
    · exfalso
      apply hne
      rw [Prod.ext_iff]
      have hsum := Finset.mem_antidiagonal.mp hdegrees
      exact ⟨h1, by rw [h1, zero_add] at hsum; exact hsum⟩
    · apply Finset.sum_eq_zero
      intro powers _
      dsimp only
      rw [ite_eq_right (by rintro ⟨h2, -⟩; exact h1 h2 : ¬ (degrees.1 = 0 ∧ powers.1 = 0)),
        hpoly0, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hmem

/-- The tangent coefficient of the fundamental solution preserves finite sums in its input. -/
theorem fundamentalSolutionTangentCoefficient_sum
    {A H D J I ι : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (s : Finset ι) (f : ι → D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (d : D) (m : J →₀ ℕ) (i : ℤ) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (∑ x ∈ s, f x) d m i =
      ∑ x ∈ s, fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis
        basisOdd (f x) d m i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) =
        (0 : A) • (0 : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) := by
      simp
    rw [h0, fundamentalSolutionTangentCoefficient_smul, zero_smul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      fundamentalSolutionTangentCoefficient_add, ih]

/-- The genus-zero fundamental solution preserves finite sums in its input class when the
correlator is `A`-linear in its first insertion. -/
theorem genusZeroFundamentalSolution_sum
    {A H D I ι : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [LinearOrder I]
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H) (odd : I → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (hadd : ∀ (d : D) (k : ℕ) (x y : H) (xs : List H),
      correlator d k ((x + y) :: xs) = correlator d k (x :: xs) + correlator d k (y :: xs))
    (hsmul : ∀ (d : D) (k : ℕ) (p : A) (x : H) (xs : List H),
      correlator d k ((p • x) :: xs) = p • correlator d k (x :: xs))
    (s : Finset ι) (f : ι → H) (aOdd : Bool) (d : D) (m : I →₀ ℕ) (t : ℕ) :
    genusZeroFundamentalSolution pairing insertion odd correlator (∑ x ∈ s, f x) aOdd d m t =
      ∑ x ∈ s, genusZeroFundamentalSolution pairing insertion odd correlator (f x) aOdd d m t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : H) = (0 : A) • (0 : H) := by simp
    conv_lhs => rw [h0]
    rw [genusZeroFundamentalSolution_smul pairing insertion odd correlator hsmul, zero_smul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      genusZeroFundamentalSolution_add pairing insertion odd correlator hadd, ih]

/-- If left multiplication by `X` is symmetric for a nondegenerate pairing `B`, then the dual
action of left multiplication by `X` corresponds under `B.symm` to left multiplication by `X`. -/
theorem pairing_symm_comp_mulLeft
    {A H : Type*} [CommRing A] [Ring H] [Algebra A H]
    (B : H ≃ₗ[A] Module.Dual A H) (X : H)
    (hX : ∀ u v : H, B (X * u) v = B u (X * v))
    (G : Module.Dual A H) :
    B.symm (G.comp (LinearMap.mulLeft A X)) = X * B.symm G := by
  apply B.injective
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [hX (B.symm G) y, LinearEquiv.apply_symm_apply]

end HodgeAtoms
