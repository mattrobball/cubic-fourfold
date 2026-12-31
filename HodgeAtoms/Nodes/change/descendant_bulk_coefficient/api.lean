module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import all HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic

public section

namespace HodgeAtoms

/-- A nonzero normalized bulk coefficient is the evaluation of some word with the
multiplicities of `m`. -/
theorem exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero
    {I R : Type*} [LinearOrder I] [AddCommGroup R] [Module Rat R]
    (odd : I → Bool) (m : I →₀ ℕ) (evaluate : List I → R)
    (h : descendantBulkCoefficient odd m evaluate ≠ 0) :
    ∃ word ∈ m.toMultiset.toList.permutations.toFinset, evaluate word ≠ 0 := by
  classical
  by_contra hnone
  have hzero : ∀ word ∈ m.toMultiset.toList.permutations.toFinset, evaluate word = 0 := by
    intro word hw
    by_contra hne
    exact hnone ⟨word, hw, hne⟩
  unfold descendantBulkCoefficient at h
  dsimp only at h
  by_cases hodd : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · simp only [hodd, ite_true] at h
    exact absurd rfl h
  · simp only [hodd, ite_false] at h
    apply h
    conv_lhs =>
      arg 2
      rw [Finset.sum_eq_zero (fun word hw => by rw [hzero word hw, smul_zero])]
    exact smul_zero _

/-- The normalized bulk coefficient of the pointwise sum of two evaluations is the sum of
the two normalized bulk coefficients. -/
theorem descendantBulkCoefficient_add {I R : Type*} [LinearOrder I]
    [AddCommGroup R] [Module Rat R]
    (odd : I → Bool) (m : I →₀ ℕ) (e₁ e₂ : List I → R) :
    descendantBulkCoefficient odd m (fun word => e₁ word + e₂ word) =
      descendantBulkCoefficient odd m e₁ + descendantBulkCoefficient odd m e₂ := by
  classical
  unfold descendantBulkCoefficient
  dsimp only
  by_cases hodd : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · simp only [hodd, ite_true, add_zero]
  · simp only [hodd, ite_false]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro word _
    rw [smul_add]

/-- The normalized bulk coefficient is zero when every ordered word evaluates to zero. -/
theorem descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero
    {I R : Type*} [LinearOrder I] [AddCommGroup R] [Module Rat R]
    (odd : I → Bool) (m : I →₀ ℕ) (evaluate : List I → R)
    (h : ∀ word ∈ m.toMultiset.toList.permutations.toFinset, evaluate word = 0) :
    descendantBulkCoefficient odd m evaluate = 0 := by
  classical
  unfold descendantBulkCoefficient
  dsimp only
  by_cases hodd : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · simp only [hodd, ite_true]
  · simp only [hodd, ite_false]
    conv_lhs =>
      arg 2
      rw [Finset.sum_eq_zero (fun word hw => by rw [h word hw, smul_zero])]
    exact smul_zero _

/-- The normalized bulk coefficient of the zero evaluation is zero. -/
theorem descendantBulkCoefficient_zero {I R : Type*} [LinearOrder I]
    [AddCommGroup R] [Module Rat R]
    (odd : I → Bool) (m : I →₀ ℕ) :
    descendantBulkCoefficient odd m (fun _ => (0 : R)) = 0 := by
  classical
  unfold descendantBulkCoefficient
  split <;> simp

/-- A rational linear map commutes with signed, factorial-weighted extraction of a bulk
coefficient, including monomials with a repeated odd coordinate. -/
theorem descendantBulkCoefficient_map {I V W : Type*} [LinearOrder I]
    [AddCommGroup V] [Module Rat V] [AddCommGroup W] [Module Rat W]
    (f : V →ₗ[Rat] W) (odd : I → Bool) (m : I →₀ ℕ) (evaluate : List I → V) :
    f (descendantBulkCoefficient odd m evaluate) =
      descendantBulkCoefficient odd m (fun word => f (evaluate word)) := by
  classical
  unfold descendantBulkCoefficient
  split <;> simp only [map_zero, map_smul, map_sum]

end HodgeAtoms
