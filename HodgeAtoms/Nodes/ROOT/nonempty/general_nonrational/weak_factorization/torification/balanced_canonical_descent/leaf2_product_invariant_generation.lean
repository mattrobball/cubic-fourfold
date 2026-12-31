module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Product of semi-invariants of total weight zero

If each factor ideal is spanned by semi-invariant sections of a given weight and the
weights sum to zero, then the product ideal is spanned by its invariant sections.
Pure algebra: `Ideal.prod_span` reduces to products of spanning sections, the weight
equations multiply, and `chi` of the zero weight sum is `1`.
-/

public section

open scoped Pointwise

namespace HodgeAtoms

/-- If each factor ideal `J j` is spanned by sections `s` with
`alpha s = chi (c j) * beta s` and the weights `c j` sum to zero, then the product
ideal is spanned by the sections satisfying `alpha s = beta s`. -/
@[blueprint "leaf2_product_invariant_generation"]
theorem balancedProduct_invariantGeneration
    {A C : Type*} [CommRing A] [CommRing C]
    (α β : A →+* C) (χ : ℤ → C)
    (hχ : ∀ a b : ℤ, χ (a + b) = χ a * χ b) (hχ0 : χ 0 = 1)
    {n : ℕ} (c : Fin n → ℤ) (hc : ∑ j, c j = 0)
    (J : Fin n → Ideal A) (S : Fin n → Set A)
    (hspan : ∀ j, J j = Ideal.span (S j))
    (hwt : ∀ j, ∀ s ∈ S j, α s = χ (c j) * β s) :
    (∏ j, J j) = Ideal.span {s | s ∈ ∏ j, J j ∧ α s = β s} := by
  have hχprod : ∏ j, χ (c j) = 1 := by
    have h : ∀ s : Finset (Fin n), ∏ j ∈ s, χ (c j) = χ (∑ j ∈ s, c j) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [hχ0]
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← hχ]
    have huniv := h Finset.univ
    rw [hc, hχ0] at huniv
    exact huniv
  have hprod : (∏ j, J j) = Ideal.span (∏ j, S j) := by
    simpa only [hspan] using Ideal.prod_span Finset.univ S
  apply le_antisymm
  · calc (∏ j, J j) = Ideal.span (∏ j, S j) := hprod
      _ ≤ Ideal.span {s | s ∈ ∏ j, J j ∧ α s = β s} := by
        apply Ideal.span_le.mpr
        intro x hx
        obtain ⟨f, hfS, rfl⟩ := (Set.mem_fintype_prod S x).mp hx
        apply Ideal.subset_span
        refine ⟨?_, ?_⟩
        · exact Ideal.prod_mem_prod (fun j _ => by
            rw [hspan j]; exact Ideal.subset_span (hfS j))
        · have hα : α (∏ j, f j) = ∏ j, (χ (c j) * β (f j)) := by
            rw [map_prod]
            exact Finset.prod_congr rfl (fun j _ => hwt j (f j) (hfS j))
          rw [hα, Finset.prod_mul_distrib, hχprod, one_mul, map_prod]
  · apply Ideal.span_le.mpr
    intro x hx
    exact hx.1

end HodgeAtoms
