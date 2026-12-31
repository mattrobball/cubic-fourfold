module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Defs.LinearOrder

public section

open scoped Classical

namespace HodgeAtoms

set_option autoImplicit false

/-- A nondecreasing list is uniquely determined by the multiplicity function of its image
under an order isomorphism: it is the sorted list of that multiplicity function. -/
theorem firstFiber_labels {I K : Type*} [LinearOrder I] [LinearOrder K]
    (o : I ≃o K) (l : List I) (q : K →₀ ℕ) :
    (l.Pairwise (· ≤ ·) ∧ ((l.map o : Multiset K).toFinsupp = q)) ↔
      l.map o = q.toMultiset.sort := by
  classical
  constructor
  · rintro ⟨hpw, hq⟩
    have hmap : (l.map o).Pairwise (· ≤ ·) :=
      hpw.map o (fun a b h => (o.le_iff_le).mpr h)
    have hq' : q.toMultiset = (l.map o : Multiset K) := by
      rw [← hq, Multiset.toFinsupp_toMultiset]
    rw [hq', Multiset.coe_sort]
    exact (List.mergeSort_eq_self (r := fun a b : K => a ≤ b) hmap).symm
  · intro h
    constructor
    · have hsort : (q.toMultiset.sort).Pairwise (· ≤ ·) :=
        Multiset.pairwise_sort q.toMultiset (fun a b : K => a ≤ b)
      rw [← h] at hsort
      exact hsort.of_map o (fun a b hab => (o.le_iff_le).mp hab)
    · rw [h, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

end HodgeAtoms
