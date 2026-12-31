module

public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

public section
namespace HodgeAtoms
open LaurentPolynomial
variable {A : Type*} [Semiring A] [Algebra ℂ A]

/-- Coefficientwise linear evaluation is unchanged by adjoining negative exponents. -/
theorem bigJFixed_laurent_covector (f : A →ₗ[ℂ] ℂ)
    (p : Polynomial A) (q : Polynomial ℂ) (h : ∀ n, q.coeff n = f (p.coeff n))
    (l : ℤ) : q.toLaurent.coeff l = f (p.toLaurent.coeff l) := by
  by_cases hl : l ∈ Set.range (Nat.castEmbedding : ℕ ↪ ℤ)
  · obtain ⟨n, rfl⟩ := hl
    exact (coeff_toLaurent_natCast q n).trans ((h n).trans
      (congrArg f (coeff_toLaurent_natCast p n).symm))
  · rw [coeff_toLaurent, coeff_toLaurent, Finsupp.mapDomain_of_notMem_range _ _ hl,
      Finsupp.mapDomain_of_notMem_range _ _ hl, map_zero]

/-- If on supported tests a pairing is computed by the inverse Euler trace, its
adjoint restricts to the ordinary test times the Euler class. No polynomial
representative of the inverse Euler factor is required. -/
theorem bigJFixed_laurent_adjoint {M : Type*} (P : M → M → Polynomial ℂ)
    (res : M → Polynomial A) (supported : M → Prop)
    (J : A →ₗ[ℂ] ℂ) (hJ : ∀ a b : A, (∀ y, J (a*y) = J (b*y)) → a = b)
    (e inv : LaurentPolynomial A) (hi : inv * e = 1)
    (v : A) (K : M) (hK : ∀ u n, (P K u).coeff n = J (v * (res u).coeff n))
    (lift : ∀ y : A, ∃ (u : M) (n : ℕ), supported u ∧
      (res u).toLaurent = C y * T n)
    (hloc : ∀ a u, supported u → ∀ l : ℤ, (P a u).toLaurent.coeff l =
      J (((res a).toLaurent * inv * (res u).toLaurent).coeff l)) :
    (res K).toLaurent = C v * e := by
  suffices hh : (res K).toLaurent * inv = C v by
    rw [← hh, mul_assoc, hi, mul_one]
  apply LaurentPolynomial.ext
  intro l
  apply hJ
  intro y
  obtain ⟨u,n,hs,hu⟩ := lift y
  have h := bigJFixed_laurent_covector (J.comp (LinearMap.mulLeft ℂ v)) (res u)
    (P K u) (hK u) (l+n)
  change (P K u).toLaurent.coeff (l+n) = J (v * (res u).toLaurent.coeff (l+n)) at h
  rw [hloc K u hs, ← coeff_C_mul, hu, ← mul_assoc, ← mul_assoc, coeff_mul_T,
    coeff_mul_T, add_sub_cancel_right, ← single_eq_C y, AddMonoidAlgebra.coeff_mul_single_zero,
    AddMonoidAlgebra.coeff_mul_single_zero] at h
  exact h

end HodgeAtoms
