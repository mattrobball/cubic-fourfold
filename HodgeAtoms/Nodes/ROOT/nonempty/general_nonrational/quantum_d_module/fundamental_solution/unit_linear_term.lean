module

public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.Algebra.Polynomial.Basic
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Module.Basic

/-!
# The linear term of the fundamental solution of the unit in class zero
-/

public section

namespace HodgeAtoms

/-- In class zero, the part of the fundamental solution of the unit that is linear in the bulk
variable `a` is the inserted class at the first inverse power of the loop variable, when the
two-point covector of the unit and `x` is the pairing with `x` and vanishes with a positive
cotangent power. -/
theorem genusZeroFundamentalSolution_unit_single
    {A H D J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (one : H)
    (h0 : ∀ x : H, cor 0 0 [one, x] = pairing x)
    (hpsi : ∀ (k : ℕ) (x : H), 0 < k → cor 0 k [one, x] = 0) (a : J) (j : ℕ) :
    genusZeroFundamentalSolution pairing bulk odd cor one false 0 (Finsupp.single a 1) j =
      if j = 1 then bulk a else 0 := by
  have hne : (Finsupp.single a 1 : J →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rcases j with _ | j
  · rw [genusZeroFundamentalSolution_zero]
    simp [hne]
  · rw [genusZeroFundamentalSolution_succ, ite_eq_right (fun h => hne h.2),
      descendantBulkCoefficient_single]
    simp only [Bool.false_eq_true, if_false, pow_zero, one_smul, List.map_cons, List.map_nil]
    rcases j with _ | j
    · rw [h0]
      simp
    · rw [hpsi (j + 1) _ (Nat.succ_pos j)]
      simp

/-- In class zero, the part of the tangent coefficient of the unit input that is linear in the
bulk variable `a` is the inserted class at loop exponent `-1`. -/
theorem fundamentalSolutionTangentCoefficient_unit_single
    {R₀ H D J I : Type*} [CommRing R₀] [Algebra ℚ (Polynomial R₀)]
    [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H)
    (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool) (one : I) (hone : basisOdd one = false)
    (h0 : ∀ x : H, cor 0 0 [basis one, x] = pairing x)
    (hpsi : ∀ (k : ℕ) (x : H), 0 < k → cor 0 k [basis one, x] = 0) (a : J) (t : ℤ)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀))
    (hp : ∀ d m, p d m = if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) :
    fundamentalSolutionTangentCoefficient pairing bulk odd cor basis basisOdd p 0
        (Finsupp.single a 1) t = if t = -1 then bulk a else 0 := by
  have hp' : p = fun d' m' => if d' = 0 ∧ m' = 0 then
      Finsupp.single (one, 0) ((Polynomial.X : Polynomial R₀) ^ 0) else 0 := by
    funext d m
    rw [hp, pow_zero]
  have hsq : ∀ j, odd j = true → (Finsupp.single a 1 : J →₀ ℕ) j ≤ 1 := by
    intro j _
    rw [Finsupp.single_apply]
    split_ifs <;> omega
  rw [hp', fundamentalSolutionTangentCoefficient_single pairing bulk odd cor basis basisOdd one 0
      0 (Finsupp.single a 1) t hsq, hone, genusZeroFundamentalSolution_unit_single pairing bulk odd
      cor (basis one) h0 hpsi,
    bulkKoszulSign_of_monotone _
      ((Finsupp.single a 1).toMultiset.sort (fun a b => a ≤ b)).get
      (List.pairwise_iff_get.mp
        (Multiset.pairwise_sort (Finsupp.single a 1).toMultiset (fun a b => a ≤ b))),
    one_smul, pow_zero, one_smul]
  by_cases ht : t = -1
  · subst ht
    simp
  · rw [ite_eq_right ht]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

/-- A vector is the sum of its polynomial coordinates in a basis, expanded in powers of the
polynomial variable. -/
theorem sum_repr_coeff_smul_X_pow
    {K H ι : Type*} [CommRing K] [AddCommGroup H] [Module K H] [Module (Polynomial K) H]
    [IsScalarTower K (Polynomial K) H] (b : Module.Basis ι (Polynomial K) H) (c : H) :
    ∑ i ∈ (b.repr c).support, ∑ n ∈ (b.repr c i).support,
      (b.repr c i).coeff n • ((Polynomial.X : Polynomial K) ^ n • b i) = c := by
  conv_rhs => rw [← b.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [(b.repr c i).as_sum_support_C_mul_X_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_smul, ← Polynomial.algebraMap_eq, algebraMap_smul]

end HodgeAtoms
