module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.words
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.List

public section
namespace HodgeAtoms.FormalRuling

/-- At a finite point a nonzero ordered monomial uses only letters in the
given alphabet and has degree strictly below the nilpotence cutoff. -/
theorem FinitePoint.monomial_support_degree {I B : Type*} [LinearOrder I] [Ring B]
    {P : ZMod 2 → AddSubgroup B} {deg : I → ℕ} {s : Finset (ℕ ×ₗ I)}
    {K : ℕ} {t : ℕ ×ₗ I → B} (ht : FinitePoint P deg s K t) (μ : (ℕ ×ₗ I) →₀ ℕ)
    (hn : ((μ.support.sort (· ≤ ·)).map fun j => t j ^ μ j).prod ≠ 0) :
    μ.support ⊆ s ∧ μ.degree < K := by
  constructor
  · intro j hj
    by_contra h
    apply hn
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨j, (Finset.mem_sort _).mpr hj, by
      rw [ht.supp j h, zero_pow (Finsupp.mem_support_iff.mp hj)]⟩
  · have expand (l : List (ℕ ×ₗ I)) :
        ∃ w : List (ℕ ×ₗ I), w.length = (l.map μ).sum ∧
          (w.map t).prod = (l.map fun j => t j ^ μ j).prod := by
      induction l with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons j l ih =>
        obtain ⟨w, hw, he⟩ := ih
        exact ⟨List.replicate (μ j) j ++ w, by simp [hw],
          by rw [List.map_append, List.map_replicate, List.prod_append,
            List.prod_replicate, he, List.map_cons, List.prod_cons]⟩
    obtain ⟨w, hw, he⟩ := expand (μ.support.sort (· ≤ ·))
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq,
      ← Finset.sum_eq_multiset_sum, ← Finsupp.degree_apply] at hw
    exact lt_of_not_ge fun h => hn (he.symm.trans (ht.nil w (hw.symm ▸ h)))

end HodgeAtoms.FormalRuling
