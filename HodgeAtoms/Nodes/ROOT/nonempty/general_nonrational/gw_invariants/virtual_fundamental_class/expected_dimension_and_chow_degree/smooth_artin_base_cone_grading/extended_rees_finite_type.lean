module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import Mathlib.RingTheory.ReesAlgebra

public section

namespace HodgeAtoms

open LaurentPolynomial

/-- The extended Rees algebra of a finitely generated ideal is of finite type. -/
@[blueprint "extended_rees_finite_type"]
theorem extendedReesAlgebra.finiteType {R : Type*} [CommRing R] (J : Ideal R) (hJ : J.FG) :
    Algebra.FiniteType R (extendedReesAlgebra J) := by
  let toNegative : Polynomial R →ₐ[R] LaurentPolynomial R :=
    invert.toAlgHom.comp Polynomial.toLaurentAlg
  let positive := Algebra.adjoin R ({T 1} : Set (LaurentPolynomial R))
  let negative := (reesAlgebra J).map toNegative
  have monomial_mem (m : ℤ) (r : R) (hr : r ∈ J ^ (-m).toNat) :
      C r * T m ∈ extendedReesAlgebra J := by
    rw [← single_eq_C_mul_T]
    intro i
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst i
      exact hr
    · exact Ideal.zero_mem _
  have image_monomial (n : ℕ) (r : R) :
      toNegative (Polynomial.monomial n r) = C r * T (-(n : ℤ)) := by
    change invert (Polynomial.monomial n r).toLaurent = _
    rw [Polynomial.toLaurent_C_mul_T, map_mul, invert_C, invert_T]
  have hdecomp : extendedReesAlgebra J = positive ⊔ negative := by
    apply le_antisymm
    · intro f hf
      classical
      have hsum : f = ∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (f.coeff m) := by
        conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff f, ← Finsupp.sum_single f.coeff]
        rw [AddMonoidAlgebra.ofCoeff_finsuppSum]
        rfl
      rw [hsum]
      refine sum_mem fun m _ => ?_
      rw [single_eq_C_mul_T]
      by_cases hm : 0 ≤ m
      · apply le_sup_left (a := positive) (b := negative)
        have ht : T 1 ∈ positive := Algebra.subset_adjoin (Set.mem_singleton _)
        have hc : C (f.coeff m) ∈ positive := by
          simpa [LaurentPolynomial.algebraMap_apply] using positive.algebraMap_mem (f.coeff m)
        have hpower : T m = (T 1 : LaurentPolynomial R) ^ m.toNat := by
          rw [T_pow, mul_one, Int.toNat_of_nonneg hm]
        exact mul_mem hc (hpower ▸ pow_mem ht m.toNat)
      · apply le_sup_right (a := positive) (b := negative)
        change ∃ g ∈ reesAlgebra J, toNegative g = C (f.coeff m) * T m
        refine ⟨Polynomial.monomial (-m).toNat (f.coeff m),
          reesAlgebra.monomial_mem.mpr (hf m), ?_⟩
        rw [image_monomial, Int.toNat_of_nonneg (by omega : 0 ≤ -m), neg_neg]
    · refine sup_le (Algebra.adjoin_le ?_) ?_
      · rintro _ rfl
        simpa using monomial_mem 1 1 (by simp)
      · rintro _ ⟨f, hf, rfl⟩
        rw [f.as_sum_support, map_sum]
        refine sum_mem fun n _ => ?_
        change toNegative (Polynomial.monomial n (f.coeff n)) ∈ extendedReesAlgebra J
        rw [image_monomial]
        apply monomial_mem
        simpa using hf n
  have hpositive : positive.FG := by
    classical
    simpa [positive] using
      (Subalgebra.fg_adjoin_finset (R := R) ({T 1} : Finset (LaurentPolynomial R)))
  have hnegative : negative.FG := (reesAlgebra.fg hJ).map toNegative
  exact ⟨(extendedReesAlgebra J).fg_top.mpr (hdecomp ▸ hpositive.sup hnegative)⟩

end HodgeAtoms
