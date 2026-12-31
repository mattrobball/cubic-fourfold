module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries

public section

open scoped LaurentPolynomial

namespace HodgeAtoms

/-- A family of Laurent polynomials in `λ`, indexed by the power of `z` and finitely supported in
that power, is a Laurent series in `1 / λ` with Laurent polynomial coefficients in `z`. The index
of the coefficient in `z` is lowered by one. -/
theorem exists_laurent_transpose {H : Type*} [Ring H] (J : ℤ → H[T;T⁻¹]) (S : Finset ℤ)
    (hS : ∀ p ∉ S, J p = 0) :
    ∃ input : LaurentSeries (H[T;T⁻¹]),
      ∀ k p : ℤ, (input.coeff (-k)).coeff p = (J (p + 1)).coeff k := by
  classical
  let F : ℤ → H[T;T⁻¹] := fun n => ∑ q ∈ S, AddMonoidAlgebra.single (q - 1) ((J q).coeff (-n))
  have hF : ∀ n p, (F n).coeff p = (J (p + 1)).coeff (-n) := by
    intro n p
    simp only [F, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single (p + 1)]
    · rw [show p + 1 - 1 = p by omega, Finsupp.single_eq_same]
    · intro q _ hq
      exact Finsupp.single_eq_of_ne (by omega)
    · intro h
      rw [hS _ h]
      simp
  have hfin : (Function.support F).Finite := by
    refine Set.Finite.subset (S.biUnion fun q => (J q).coeff.support.image fun k => -k).finite_toSet
      fun n hn => ?_
    obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr
      ⟨-n, Finsupp.mem_support_iff.mpr fun h0 => hne ?_, neg_neg n⟩⟩)
    rw [h0, AddMonoidAlgebra.single_zero]
  refine ⟨⟨F, hfin.isPWO⟩, fun k p => ?_⟩
  show (F (-k)).coeff p = _
  rw [hF, neg_neg]

end HodgeAtoms
