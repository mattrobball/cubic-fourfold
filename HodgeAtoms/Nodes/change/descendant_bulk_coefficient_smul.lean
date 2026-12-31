module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Basic

public section

namespace HodgeAtoms

variable {A : Type*} [CommRing A] [Algebra ℚ A]
variable {R : Type*} [AddCommGroup R] [Module ℚ R] [Module A R]

/-- Scalars from `A` commute with the rational scalar action on `R`. -/
theorem smul_qsmul_commute
    (hcompatible : ∀ (q : ℚ) (x : R), q • x = (algebraMap ℚ A q) • x)
    (s : A) (q : ℚ) (x : R) : s • (q • x) = q • (s • x) := by
  have h1 : s • (q • x) = (s * algebraMap ℚ A q) • x := by
    rw [hcompatible q x, ← mul_smul]
  have h2 : q • (s • x) = (algebraMap ℚ A q * s) • x := by
    rw [hcompatible q (s • x), ← mul_smul]
  rw [h1, h2, mul_comm]

/-- Scalars from `A` commute with the rational Koszul-sign powers in the bulk
coefficient. -/
theorem smul_qsmul_pow_commute
    (hcompatible : ∀ (q : ℚ) (x : R), q • x = (algebraMap ℚ A q) • x)
    (s : A) (n : ℕ) (x : R) : s • ((-1 : ℚ) ^ n • x) = (-1 : ℚ) ^ n • (s • x) :=
  smul_qsmul_commute hcompatible s ((-1 : ℚ) ^ n) x

omit [Algebra ℚ A] [Module ℚ R] in
/-- A scalar from `A` distributes over a finite sum by additivity. -/
theorem smul_sum_commute (s : A) {ι : Type*} [DecidableEq ι] (f : ι → R) (u : Finset ι) :
    s • ∑ i ∈ u, f i = ∑ i ∈ u, s • f i := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert x u hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, smul_add, ih]

/-- The normalized bulk coefficient of a monomial is homogeneous for scalars
from any commutative rational algebra acting compatibly on the module: moving
`r : A` inside the evaluation sum, past the rational factorial and sign
scalars. -/
theorem descendantBulkCoefficient_smul_of_commute {I : Type*} [LinearOrder I]
    (hcompatible : ∀ (q : ℚ) (x : R), q • x = (algebraMap ℚ A q) • x)
    (odd : I → Bool) (m : I →₀ ℕ) (r : A) (evaluate : List I → R) :
    descendantBulkCoefficient odd m (fun word => r • evaluate word) =
      r • descendantBulkCoefficient odd m evaluate := by
  classical
  by_cases hrep : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
  · rw [descendantBulkCoefficient_of_repeated odd m (fun word => r • evaluate word) hrep,
      descendantBulkCoefficient_of_repeated odd m evaluate hrep, smul_zero]
  · rw [descendantBulkCoefficient_eq_sum_words odd m (fun word => r • evaluate word) hrep,
      descendantBulkCoefficient_eq_sum_words odd m evaluate hrep]
    have hsum : ∑ word ∈ m.toMultiset.toList.permutations.toFinset,
        (-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
            (m.toMultiset.toList.countP odd - 1) / 2 + monomialInversionCount odd word) •
            (r • evaluate word) =
        ∑ word ∈ m.toMultiset.toList.permutations.toFinset,
          r • ((-1 : ℚ) ^ (m.toMultiset.toList.countP odd *
            (m.toMultiset.toList.countP odd - 1) / 2 + monomialInversionCount odd word) •
            evaluate word) :=
      Finset.sum_congr rfl fun word _ => (smul_qsmul_pow_commute hcompatible r _ _).symm
    rw [hsum, ← smul_sum_commute r]
    exact (smul_qsmul_commute hcompatible r _ _).symm

end HodgeAtoms
