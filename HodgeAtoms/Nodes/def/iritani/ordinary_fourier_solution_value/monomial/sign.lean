module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort

public section

open scoped Classical

namespace HodgeAtoms

/-- Koszul sign of a sorted total monomial followed by a tail word, times the Koszul sign of
the sorted first block followed by the sorted second block, is the Koszul sign of the two
sorted blocks followed by the tail word, when the total monomial has no repeated odd
variable. -/
theorem bulkKoszulSign_sort_add_append_mul {J : Type*} [LinearOrder J] (theta : J → ℤ)
    (m₀ n' : J →₀ ℕ) (w : List J)
    (hodd : ∀ j, Odd (theta j) → (m₀ + n') j ≤ 1) :
    bulkKoszulSign theta ((m₀ + n').toMultiset.sort (· ≤ ·) ++ w).get *
        bulkKoszulSign theta (m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·)).get =
      bulkKoszulSign theta (m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·) ++ w).get := by
  have hCL : monomialCrossCount theta ((m₀ + n').toMultiset.sort (· ≤ ·)) w =
      monomialCrossCount theta (m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·)) w := by
    have hms : (((m₀ + n').toMultiset.sort (· ≤ ·) : List J) : Multiset J) =
        ((m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·) : List J) : Multiset J) := by
      simp only [← Multiset.coe_add, Multiset.sort_eq, Finsupp.toMultiset_add]
    rw [monomialCrossCount_def, monomialCrossCount_def]
    calc (((m₀ + n').toMultiset.sort (· ≤ ·)).map
          fun p => w.countP fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)).sum
        = ((((m₀ + n').toMultiset.sort (· ≤ ·) : List J) : Multiset J).map
          (fun p => w.countP fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p))).sum := by
          rw [Multiset.map_coe, Multiset.sum_coe]
      _ = ((((m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·) : List J) :
            Multiset J).map
          (fun p => w.countP fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)))).sum := by
          rw [hms]
      _ = ((m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·)).map
          fun p => w.countP fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)).sum := by
          rw [Multiset.map_coe, Multiset.sum_coe]
  have e1 := bulkKoszulSign_append_get theta ((m₀ + n').toMultiset.sort (· ≤ ·)) w
  have e2 := bulkKoszulSign_append_get theta
    (m₀.toMultiset.sort (· ≤ ·) ++ n'.toMultiset.sort (· ≤ ·)) w
  have e3 := bulkKoszulSign_append_get theta (m₀.toMultiset.sort (· ≤ ·))
    (n'.toMultiset.sort (· ≤ ·))
  rw [e1, e2, e3, bulkKoszulSign_sort_get theta (m₀ + n'), bulkKoszulSign_sort_get theta m₀,
    bulkKoszulSign_sort_get theta n', hCL]
  ring

/-- Koszul sign of a sorted bulk monomial followed by a word `u` is the Koszul sign of the
sorted monomial followed by the sorted word of `u`, times the Koszul sign of `u`, when the
total monomial has no repeated odd variable. -/
theorem bulkKoszulSign_sort_append_eq_sort_append_mul {J : Type*} [LinearOrder J]
    (theta : J → ℤ) (m₀ m' : J →₀ ℕ) (u : List J)
    (hu : (u : Multiset J) = m'.toMultiset)
    (hodd : ∀ j, Odd (theta j) → (m₀ + m') j ≤ 1) :
    bulkKoszulSign theta (m₀.toMultiset.sort (· ≤ ·) ++ u).get =
      bulkKoszulSign theta (m₀.toMultiset.sort (· ≤ ·) ++ m'.toMultiset.sort (· ≤ ·)).get *
        bulkKoszulSign theta u.get := by
  have hCL : monomialCrossCount theta (m₀.toMultiset.sort (· ≤ ·)) u =
      monomialCrossCount theta (m₀.toMultiset.sort (· ≤ ·))
        (m'.toMultiset.sort (· ≤ ·)) := by
    have hperm : List.Perm u (m'.toMultiset.sort (· ≤ ·)) := by
      rw [← Multiset.coe_eq_coe, hu, Multiset.sort_eq]
    have hcount : ∀ p : J → Bool,
        u.countP p = (m'.toMultiset.sort (· ≤ ·)).countP p :=
      fun p => hperm.countP_eq p
    have hfun : (fun p => u.countP fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)) =
        (fun p => (m'.toMultiset.sort (· ≤ ·)).countP
          fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)) :=
      funext fun p => hcount _
    rw [monomialCrossCount_def, monomialCrossCount_def, hfun]
  have e1 := bulkKoszulSign_append_get theta (m₀.toMultiset.sort (· ≤ ·)) u
  have e2 := bulkKoszulSign_append_get theta (m₀.toMultiset.sort (· ≤ ·))
    (m'.toMultiset.sort (· ≤ ·))
  rw [e1, e2, bulkKoszulSign_sort_get theta m₀, bulkKoszulSign_sort_get theta m', hCL]
  ring

end HodgeAtoms
