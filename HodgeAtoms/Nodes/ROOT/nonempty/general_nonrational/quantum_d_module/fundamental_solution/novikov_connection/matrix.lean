module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Ring.Defs

public section

namespace HodgeAtoms

/-- A matrix independent of the loop variable acts separately at each loop power. -/
theorem novikovMatrix_apply {I J A : Type*} [Fintype I] [Semiring A]
    (p : I × ℕ →₀ A) (S : I → J →₀ A) (l : J) (k : ℕ) :
    (p.sum fun t c => (S t.1).sum fun j a => Finsupp.single (j, t.2) (c * a)) (l, k) =
      ∑ i, p (i, k) * S i l := by
  classical
  rw [Finsupp.sum_apply]
  have inner (t : I × ℕ) (c : A) :
      ((S t.1).sum fun j a => Finsupp.single (j, t.2) (c * a)) (l, k) =
        if t.2 = k then c * S t.1 l else 0 := by
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single l]
    · by_cases h : t.2 = k <;> simp [Finsupp.single_apply, h]
    · intro j _ hj
      simp [Finsupp.single_apply, hj]
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  simp only [inner]
  rw [Finsupp.sum]
  calc
    _ = ∑ t ∈ p.support, ∑ i : I, if t = (i, k) then p t * S i l else 0 := by
      apply Finset.sum_congr rfl
      rintro ⟨i, n⟩ _
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (i, k)]
      · simp
      · intro t _ ht
        exact if_neg ht
      · intro h
        simp [Finsupp.notMem_support_iff.mp h]

end HodgeAtoms
