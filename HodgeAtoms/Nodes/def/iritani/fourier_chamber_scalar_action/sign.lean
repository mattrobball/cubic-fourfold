module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.monomial.sign
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort

public section

open scoped Classical

namespace HodgeAtoms

/-- The Koszul sign of sorting two blocks together and then a third block, taken in two
steps, is the same either way of grouping: when the total monomial has no repeated odd
variable, the product of the sign of `m₁` followed by `m₂` with the sign of the sorted
`m₁ + m₂` followed by `m₃` equals the product of the sign of `m₁` followed by the sorted
`m₂ + m₃` with the sign of `m₂` followed by `m₃`. -/
theorem bulkKoszulSign_sort_sort_mul_assoc {J : Type*} [LinearOrder J] (theta : J → ℤ)
    (m₁ m₂ m₃ : J →₀ ℕ)
    (hodd : ∀ j, Odd (theta j) → (m₁ + m₂ + m₃) j ≤ 1) :
    bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).get *
        bulkKoszulSign theta ((m₁ + m₂).toMultiset.sort (· ≤ ·) ++
          m₃.toMultiset.sort (· ≤ ·)).get =
      bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++
          (m₂ + m₃).toMultiset.sort (· ≤ ·)).get *
        bulkKoszulSign theta (m₂.toMultiset.sort (· ≤ ·) ++
          m₃.toMultiset.sort (· ≤ ·)).get := by
  have h12 : ∀ j, Odd (theta j) → (m₁ + m₂) j ≤ 1 := by
    intro j hj
    have hle : (m₁ + m₂) j ≤ (m₁ + m₂ + m₃) j := by
      rw [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    exact le_trans hle (hodd j hj)
  have h1 : ∀ j, Odd (theta j) → (m₁ + (m₂ + m₃)) j ≤ 1 := by
    intro j hj
    rw [← add_assoc]
    exact hodd j hj
  have hA := bulkKoszulSign_sort_add_append_mul theta m₁ m₂
    (m₃.toMultiset.sort (· ≤ ·)) h12
  have hu : ((m₂.toMultiset.sort (· ≤ ·) ++ m₃.toMultiset.sort (· ≤ ·) : List J) :
        Multiset J) =
      (m₂ + m₃).toMultiset := by
    have hms : (((m₂ + m₃).toMultiset.sort (· ≤ ·) : List J) : Multiset J) =
        ((m₂.toMultiset.sort (· ≤ ·) ++ m₃.toMultiset.sort (· ≤ ·) : List J) :
          Multiset J) := by
      simp only [← Multiset.coe_add, Multiset.sort_eq, Finsupp.toMultiset_add]
    rw [← hms, Multiset.sort_eq]
  have hB := bulkKoszulSign_sort_append_eq_sort_append_mul theta m₁ (m₂ + m₃)
    (m₂.toMultiset.sort (· ≤ ·) ++ m₃.toMultiset.sort (· ≤ ·)) hu h1
  calc bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).get *
        bulkKoszulSign theta ((m₁ + m₂).toMultiset.sort (· ≤ ·) ++
          m₃.toMultiset.sort (· ≤ ·)).get
      = bulkKoszulSign theta ((m₁ + m₂).toMultiset.sort (· ≤ ·) ++
            m₃.toMultiset.sort (· ≤ ·)).get *
          bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++
            m₂.toMultiset.sort (· ≤ ·)).get := mul_comm _ _
    _ = bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++
          m₂.toMultiset.sort (· ≤ ·) ++ m₃.toMultiset.sort (· ≤ ·)).get := hA
    _ = bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++
          (m₂.toMultiset.sort (· ≤ ·) ++ m₃.toMultiset.sort (· ≤ ·))).get := by
        rw [List.append_assoc]
    _ = bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++
            (m₂ + m₃).toMultiset.sort (· ≤ ·)).get *
          bulkKoszulSign theta (m₂.toMultiset.sort (· ≤ ·) ++
            m₃.toMultiset.sort (· ≤ ·)).get := hB

end HodgeAtoms
