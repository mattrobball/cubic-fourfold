module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

namespace HodgeAtoms

/-- Invariance of the shift and equivariance of a pair of linear combinations of
raw series imply equivariance after exponential normalization and ramification. -/
theorem normalizedBaseCoefficients_equivariant
    {B I : Type*} [Ring B] [Algebra ℂ B] (τ : B ≃ₐ[ℂ] B)
    (u : ℕ → B) (hu : ∀ i, τ (u i) = u i)
    (raw : I → PowerSeries (LaurentPolynomial B)) (s : ℤ)
    (b : I → ℤ → Polynomial B)
    (h : let U : PowerSeries (LaurentPolynomial B) := PowerSeries.mk fun k : ℕ =>
            LaurentPolynomial.C (u k) * LaurentPolynomial.T (-1)
         let expQ (p : PowerSeries (LaurentPolynomial B)) : PowerSeries (LaurentPolynomial B) :=
           PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
             (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (p ^ i)
         ∀ i k, Polynomial.toLaurent (b i k) =
           if 0 ≤ k ∧ s ∣ k then PowerSeries.coeff (k / s).toNat (expQ (-U) * raw i) else 0)
    (v w : I →₀ ℂ)
    (hv : PowerSeries.mapAlgHom (AddMonoidAlgebra.mapAlgHom ℤ τ.toAlgHom)
        (v.sum fun i a => a • raw i) = w.sum fun i a => a • raw i)
    (k : ℤ) (m : ℕ) :
    τ (v.sum fun i a => a • (b i k).coeff m) = w.sum fun i a => a • (b i k).coeff m := by
  let T := AddMonoidAlgebra.mapAlgHom ℤ τ.toAlgHom
  let M := PowerSeries.mapAlgHom T
  let U : PowerSeries (LaurentPolynomial B) := PowerSeries.mk fun k : ℕ =>
    LaurentPolynomial.C (u k) * LaurentPolynomial.T (-1)
  let E : PowerSeries (LaurentPolynomial B) :=
    PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
      (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k ((-U) ^ i)
  have hm (p : PowerSeries (LaurentPolynomial B)) (j : ℕ) :
      PowerSeries.coeff j (M p) = T (PowerSeries.coeff j p) :=
    PowerSeries.coeff_map T.toRingHom j p
  have hU : M U = U := by
    apply PowerSeries.ext
    intro j
    rw [hm]
    simp only [U, PowerSeries.coeff_mk, T, map_mul, LaurentPolynomial.mapAlgHom_C,
      LaurentPolynomial.mapAlgHom_T, AlgEquiv.coe_toAlgHom, hu]
  have hE : M E = E := by
    apply PowerSeries.ext
    intro j
    rw [hm]
    dsimp only [E]
    rw [PowerSeries.coeff_mk, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ← hm, map_pow, map_neg, hU]
  let R (x : I →₀ ℂ) := x.sum fun i a => a • raw i
  let S (x : I →₀ ℂ) := x.sum fun i a => a • Polynomial.toLaurent (b i k)
  have hS (x : I →₀ ℂ) : S x =
      if 0 ≤ k ∧ s ∣ k then PowerSeries.coeff (k / s).toNat (E * R x) else 0 := by
    split <;> rename_i hk
    · dsimp only [R, S, Finsupp.sum]
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [h i k, ite_eq_left hk, mul_smul_comm, PowerSeries.coeff_smul]
    · simp only [S, Finsupp.sum, h, ite_eq_right hk, smul_zero, Finset.sum_const_zero]
  have hT : T (S v) = S w := by
    rw [hS, hS]
    split
    · have hv' : M (R v) = R w := hv
      rw [← hm, map_mul, hE, hv']
    · exact map_zero T
  have hs (x : I →₀ ℂ) : (S x).coeff (m : ℤ) =
      x.sum fun i a => a • (b i k).coeff m := by
    simp only [S, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.coeff_toLaurent_natCast]
  rw [← hs, ← hs, ← hT]
  exact (AddMonoidAlgebra.coeff_mapAlgHom τ.toAlgHom (S v) (m : ℤ)).symm

end HodgeAtoms
