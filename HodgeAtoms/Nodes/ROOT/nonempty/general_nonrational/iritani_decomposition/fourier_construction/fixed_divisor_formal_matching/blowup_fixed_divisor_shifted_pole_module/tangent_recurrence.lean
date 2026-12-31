module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.BilinearMap

public section

namespace HodgeAtoms

variable {A H G D J I ι : Type*} [CommRing A] [Algebra ℚ A]
    [AddCommGroup H] [Module A H] [AddCommGroup G] [Module A G] [Module ℚ G]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H)
    (s : Finset ι) (shift : ι → ℕ) (L : ι → H →ₗ[A] G)

omit [Finset.HasAntidiagonal D] in
/-- Pass a linear recurrence on the ordered descendants through signed bulk extraction. -/
theorem genusZeroFundamentalSolution_recurrence
    (a : H) (parity : Bool) (d : D) (m : J →₀ ℕ)
    (h : ∀ q : ℕ, ∀ w ∈ m.toMultiset.toList.permutations.toFinset,
      ∑ j ∈ s, L j (pairing.symm (cor d (q + shift j) (a :: w.map bulk))) = 0)
    (q : ℕ) :
    ∑ j ∈ s, L j (genusZeroFundamentalSolution pairing bulk odd cor a parity d m
      (q + shift j + 1)) = 0 := by
  classical
  simp only [genusZeroFundamentalSolution_succ]
  by_cases hd : d = 0 ∧ m = 0
  · simp [hd]
  simp only [ite_eq_right hd, map_smul, ← Finset.smul_sum]
  by_cases hr : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · simp [descendantBulkCoefficient_of_repeated odd m _ hr]
  let : Module ℚ H := Module.compHom H (algebraMap ℚ A)
  simp only [descendantBulkCoefficient_eq_sum_words odd m _ hr, map_rat_smul, map_sum,
    ← Finset.smul_sum]
  rw [Finset.sum_comm]
  apply smul_eq_zero_of_right
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [← Finset.smul_sum, h q w hw, smul_zero]

/-- A common recurrence for the finitely many input words kills the negative
coefficients of the dressed positive loop. The offsets may repeat. -/
theorem fundamentalSolutionTangentCoefficient_recurrence
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ)
    (h : ∀ ds ∈ Finset.antidiagonal d, ∀ ms ∈ Finset.antidiagonal m,
      ∀ t ∈ (p ds.1 ms.1).support, ∀ q : ℕ,
      ∀ w ∈ ms.2.toMultiset.toList.permutations.toFinset,
      ∑ j ∈ s, L j (pairing.symm (cor ds.2 (q + shift j) (basis t.1 :: w.map bulk))) = 0)
    (i : ℤ) (hi : i < 0) :
    ∑ j ∈ s, L j (fundamentalSolutionTangentCoefficient pairing bulk odd cor basis basisOdd
      p d m (i - shift j)) = 0 := by
  classical
  by_cases ho : ∀ j, odd j = true → m j ≤ 1
  · simp only [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd cor basis
      basisOdd p d m _ ho, map_sum, map_zsmul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ds hds => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ms hms => ?_
    rw [← Finset.smul_sum]
    suffices he : ∑ j ∈ s, L j (fundamentalSolutionPolynomialCoefficient pairing bulk odd
        cor basis basisOdd (p ds.1 ms.1) ds.2 ms.2 (i - shift j)) = 0 by
      rw [he, smul_zero]
    unfold fundamentalSolutionPolynomialCoefficient Finsupp.sum
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hle (j : ι) : i - (shift j : ℤ) ≤ (t.2 : ℤ) := by omega
    have he (j : ι) : ((t.2 : ℤ) - (i - shift j)).toNat =
        ((t.2 : ℤ) - i - 1).toNat + shift j + 1 := by omega
    simp only [ite_eq_left (hle _), he, map_smul, ← Finset.smul_sum]
    rw [genusZeroFundamentalSolution_recurrence pairing bulk odd cor s shift L
      (basis t.1) (basisOdd t.1) ds.2 ms.2 (h ds hds ms hms t ht), smul_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk odd
      cor basis basisOdd p d m (i - shift j) ho, map_zero]

end HodgeAtoms

namespace HodgeAtoms

/-- The descendant relation tested against all last insertions gives the
restricted negative coefficient relation. Restriction may shrink the support. -/
theorem restricted_tangent_normal_recurrence
    {A H R D J I : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H] [Ring R]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (B : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ)
    (φ : H →+* R) (E : H) (P : Polynomial H)
    (hf : ∀ x u y, B (x * u) y = B x (u * y))
    (hc : ∀ j ∈ P.support, ∀ x : H, Commute (E * P.coeff j) x)
    (h : ∀ ds ∈ Finset.antidiagonal d, ∀ ms ∈ Finset.antidiagonal m,
      ∀ t ∈ (p ds.1 ms.1).support, ∀ q : ℕ,
      ∀ w ∈ ms.2.toMultiset.toList.permutations.toFinset, ∀ b : H,
      P.sum (fun j c => cor ds.2 (q + j) (basis t.1 :: w.map bulk) (E * c * b)) = 0)
    (i : ℤ) (hi : i < 0) :
    (P.map φ).sum (fun j c => φ E * c * φ
      (fundamentalSolutionTangentCoefficient B bulk odd cor basis basisOdd p d m (i - j))) = 0 := by
  let a := fundamentalSolutionTangentCoefficient B bulk odd cor basis basisOdd p d m
  have hz : ∑ j ∈ P.support, E * P.coeff j * a (i - j) = 0 := by
    apply B.injective
    rw [map_sum, map_zero]
    apply LinearMap.ext
    intro b
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    let L : ℕ → H →ₗ[A] A := fun j => B.toLinearMap.flip (E * P.coeff j * b)
    have he : ∑ j ∈ P.support, L j (a (i - j)) = 0 := by
      refine fundamentalSolutionTangentCoefficient_recurrence B bulk odd cor P.support
        (fun j => j) L basis basisOdd p d m ?_ i hi
      intro ds hds ms hms t ht q w hw
      change ∑ j ∈ P.support, B (B.symm (cor ds.2 (q + j) (basis t.1 :: w.map bulk)))
        (E * P.coeff j * b) = 0
      simp only [LinearEquiv.apply_symm_apply]
      exact h ds hds ms hms t ht q w hw b
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro j hj
    rw [(hc j hj _).eq, hf]
    rfl
  rw [Polynomial.sum_def, Finset.sum_subset (Polynomial.support_map_subset φ P)]
  · have he := congrArg φ hz
    rw [map_sum, map_zero] at he
    simp only [map_mul] at he
    simp only [Polynomial.coeff_map]
    exact he
  · intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj, mul_zero, zero_mul]

end HodgeAtoms
