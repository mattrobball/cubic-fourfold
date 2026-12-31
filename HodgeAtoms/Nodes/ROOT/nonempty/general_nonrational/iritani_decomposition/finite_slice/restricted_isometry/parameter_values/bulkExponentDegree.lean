module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import Mathlib.Algebra.BigOperators.Finsupp.Basic

public section

namespace HodgeAtoms

/-- For a bulk monomial `ν` and an enumeration of the positive integers by a linearly ordered
type, the weighted total degree of the exponent of `ν` on the bulk coordinates equals the first
coordinate of the superpolynomial bidegree of `ν`. -/
theorem sum_exponent_mul_bulk {J : Type} [LinearOrder J]
    {d : {a : ℕ // 0 < a} → ℕ} (enum : {a : ℕ // 0 < a} ≃ J) (bulk : J → ℤ)
    (hbulk : ∀ a, bulk (enum a) = 2 - (d a : ℤ))
    (ν : ({n : {n : ℕ // 0 < n} // Even (d n)} →₀ ℕ) ×
      Finset {n : {n : ℕ // 0 < n} // Odd (d n)}) :
    (ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
        ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1).sum
          (fun a e => (e : ℤ) * bulk a) =
      (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 := by
  classical
  have h0 : ∀ a : J, ((0 : ℕ) : ℤ) * bulk a = 0 := fun a => by simp
  have hadd : ∀ (a : J) (b c : ℕ),
      ((b + c : ℕ) : ℤ) * bulk a = (b : ℤ) * bulk a + (c : ℤ) * bulk a := by
    intro a b c
    rw [Nat.cast_add, add_mul]
  have hodd : ∀ s : Finset {a : {n : ℕ // 0 < n} // Odd (d a)},
      ((∑ a ∈ s, Finsupp.single (enum a.val) 1 : J →₀ ℕ).sum
        (fun j e => (e : ℤ) * bulk j)) = ∑ a ∈ s, bulk (enum a.val) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, Finsupp.sum_zero_index]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' h0 hadd, ih,
          Finsupp.sum_single_index (h0 _), Nat.cast_one, one_mul]
  have heven :
      (ν.1.sum (fun n m => Finsupp.single (enum n.val) m)).sum
        (fun j e => (e : ℤ) * bulk j) =
      ν.1.sum (fun n m => (m : ℤ) * bulk (enum n.val)) := by
    rw [Finsupp.sum_sum_index h0 hadd]
    refine Finsupp.sum_congr ?_
    intro n _
    exact Finsupp.sum_single_index (h0 (enum n.val))
  rw [Finsupp.sum_add_index' h0 hadd, heven, hodd,
    CountableSuperPolynomialAlgebra.monomialBidegree_def]
  dsimp only
  simp only [hbulk]

end HodgeAtoms
