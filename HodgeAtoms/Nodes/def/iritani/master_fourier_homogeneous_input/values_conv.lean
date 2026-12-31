module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Prod

public section

open scoped BigOperators

namespace HodgeAtoms

/-- A finsum over the antidiagonal subtype of curve degrees and bulk monomials is the double
finite sum over the two antidiagonals. -/
@[blueprint "master_fourier_homogeneous_input_values_conv"]
theorem finsum_antidiagonal_eq_sum {D M G : Type*} [AddCommMonoid D] [AddCommMonoid M]
    [AddCommMonoid G] [Finset.HasAntidiagonal D] [Finset.HasAntidiagonal M]
    [DecidableEq D] [DecidableEq M]
    (F : (D × D) × (M × M) → G) (d : D) (m : M) :
    (∑ᶠ s : {s : (D × D) × (M × M) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m}, F s.1) =
      ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal m, F (p, q) := by
  classical
  rw [finsum_eq_sum_of_support_subset
    (s := (Finset.antidiagonal d ×ˢ Finset.antidiagonal m).subtype
      (fun s : (D × D) × (M × M) => s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m))]
  · rw [Finset.sum_subtype_eq_sum_filter]
    have hfilter : (Finset.antidiagonal d ×ˢ Finset.antidiagonal m).filter
        (fun s : (D × D) × (M × M) => s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m) =
        Finset.antidiagonal d ×ˢ Finset.antidiagonal m := by
      apply Finset.filter_true_of_mem
      intro s hs
      rw [Finset.mem_product] at hs
      exact ⟨Finset.mem_antidiagonal.mp hs.1, Finset.mem_antidiagonal.mp hs.2⟩
    rw [hfilter, Finset.sum_product]
  · intro s _
    simp only [Finset.mem_coe, Finset.mem_subtype]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_antidiagonal.mpr s.2.1, Finset.mem_antidiagonal.mpr s.2.2⟩

/-- A finite double sum over the support of a polynomial-valued finsupp and the supports of its
polynomial coefficients is the finsum over all index-power pairs. -/
@[blueprint "master_fourier_homogeneous_input_values_conv_poly"]
theorem sum_support_eq_finsum {ι G : Type*} [AddCommMonoid G] [Module ℂ G]
    (q : ι →₀ Polynomial ℂ) (H : ι → ℕ → G) (c : ι → ℕ → ℂ)
    (hc : ∀ i k, k ∉ (q i).support → c i k = 0) :
    (∑ i ∈ q.support, ∑ k ∈ (q i).support, c i k • H i k) =
      ∑ᶠ t : ι × ℕ, c t.1 t.2 • H t.1 t.2 := by
  classical
  rw [finsum_eq_sum_of_support_subset
    (s := q.support ×ˢ q.support.biUnion (fun i => (q i).support))]
  · rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_subset (Finset.subset_biUnion_of_mem _ hi)
    intro k _ hk
    rw [hc i k hk, zero_smul]
  · intro t htmem
    rw [Function.mem_support] at htmem
    have hcne : c t.1 t.2 ≠ 0 := fun h0 => htmem (by rw [h0, zero_smul])
    have hkmem : t.2 ∈ (q t.1).support := by
      by_contra hk
      exact hcne (hc t.1 t.2 hk)
    have himem : t.1 ∈ q.support := by
      by_contra hi
      have hq0 : q t.1 = 0 := Finsupp.notMem_support_iff.mp hi
      rw [hq0] at hkmem
      simp at hkmem
    simp only [Finset.mem_coe, Finset.mem_product]
    exact ⟨himem, Finset.mem_biUnion.mpr ⟨t.1, himem, hkmem⟩⟩

end HodgeAtoms
