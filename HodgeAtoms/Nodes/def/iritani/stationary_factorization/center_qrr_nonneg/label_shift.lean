module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Tactic

public section
open scoped LaurentPolynomial
namespace HodgeAtoms

/-- The sum of the label powers is constant over the permutation orbit.
It can therefore be removed before taking a Laurent coefficient. -/
theorem descendantBulkCoefficient_label_shift {I H : Type} [LinearOrder I]
    [Ring H] [Algebra ℂ H] [Module ℚ H] (odd : I → Bool) (m : I →₀ ℕ)
    (lam : I → ℤ) (A : H[T;T⁻¹]) (C : List I → ℂ[T;T⁻¹]) (p : ℤ) :
    (A * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
      (descendantBulkCoefficient odd m fun l =>
        C l * LaurentPolynomial.T (l.map lam).sum)).coeff
          (m.sum (fun i n => (n : ℤ) * lam i) + p) =
    descendantBulkCoefficient odd m (fun l =>
      (A * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (C l)).coeff p) := by
  classical
  let S := m.sum fun i n => (n : ℤ) * lam i
  let F : ℂ[T;T⁻¹] →+ H :=
    { toFun := fun x => (A * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom x).coeff (S+p)
      map_zero' := by simp
      map_add' := by intro x y; rw [AddMonoidAlgebra.map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
  change F.toRatLinearMap (descendantBulkCoefficient odd m _) = _
  rw [descendantBulkCoefficient_map]
  by_cases h : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · rw [descendantBulkCoefficient_of_repeated _ _ _ h, descendantBulkCoefficient_of_repeated _ _ _ h]
  rw [descendantBulkCoefficient_eq_sum_words _ _ _ h, descendantBulkCoefficient_eq_sum_words _ _ _ h]
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  congr 1
  have hl' : (l : Multiset I) = m.toMultiset := by
    rw [Multiset.coe_eq_coe.mpr (List.mem_permutations.mp (List.mem_toFinset.mp hl)),
      Multiset.coe_toList]
  have hS : (l.map lam).sum = S := sum_map_of_toMultiset_eq_int l m lam hl'
  have hT : AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
      (LaurentPolynomial.T S) = LaurentPolynomial.T S := by
    change AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
      (AddMonoidAlgebra.single S 1) = AddMonoidAlgebra.single S 1
    rw [AddMonoidAlgebra.map_single]
    exact congrArg (AddMonoidAlgebra.single S) (map_one (algebraMap ℂ H))
  have hm : AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (C l * LaurentPolynomial.T S) =
      AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (C l) *
        AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (LaurentPolynomial.T S) :=
    AddMonoidAlgebra.map_mul (algebraMap ℂ H) _ _
  change (A * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
    (C l * LaurentPolynomial.T (l.map lam).sum)).coeff (S+p) = _
  rw [hS, hm, hT, ← mul_assoc,
    LaurentPolynomial.coeff_mul_T, add_sub_cancel_left]

end HodgeAtoms
