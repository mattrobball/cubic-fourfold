module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff

public noncomputable section

namespace HodgeAtoms

/-- Apply a linear pushforward coefficientwise, scale by the inverse factorial and
shift the loop exponent. This construction intertwines compatible changes of coefficients. -/
theorem eulerLaurentPush_linear_equivariant
    {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₗ[ℂ] B) (σ : A ≃ₐ[ℂ] A) (τ : B ≃ₐ[ℂ] B)
    (hf : ∀ a, τ (f a) = f (σ a)) (k : ℕ) :
    ∃ L : Polynomial A →ₗ[ℂ] LaurentPolynomial B,
      (∀ p, L p = ∑ m ∈ p.support,
        LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • f (p.coeff m)) *
          LaurentPolynomial.T ((m : ℤ) - k)) ∧
      ∀ p, AddMonoidAlgebra.mapAlgHom ℤ τ.toAlgHom (L p) =
        L (Polynomial.mapAlgHom σ.toAlgHom p) := by
  let g (m : ℕ) (a : A) : LaurentPolynomial B :=
    LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • f a) *
      LaurentPolynomial.T ((m : ℤ) - k)
  have h0 (m) : g m 0 = 0 := by simp [g]
  have hadd (m) (a b : A) : g m (a + b) = g m a + g m b := by
    simp only [g, map_add, smul_add, add_mul]
  have hsmul (m) (c : ℂ) (a : A) : g m (c • a) = c • g m a := by
    dsimp only [g]
    rw [map_smul f c a, smul_comm _ c, ← LaurentPolynomial.single_eq_C,
      ← LaurentPolynomial.single_eq_C, ← AddMonoidAlgebra.smul_single, smul_mul_assoc]
  let L : Polynomial A →ₗ[ℂ] LaurentPolynomial B :=
    { toFun := fun p => p.sum g
      map_add' := fun p q => Polynomial.sum_add_index p q g h0 hadd
      map_smul' := by
        intro c p
        rw [Polynomial.sum_smul_index' p c g h0, Polynomial.sum_def, Polynomial.sum_def]
        simp only [RingHom.id_apply, Finset.smul_sum, hsmul] }
  have hL (p) : L p = ∑ m ∈ p.support, g m (p.coeff m) := Polynomial.sum_def p g
  refine ⟨L, hL, fun p => ?_⟩
  change _ = L (Polynomial.map σ.toAlgHom.toRingHom p)
  rw [hL, hL, Polynomial.support_map_of_injective p (f := σ.toAlgHom.toRingHom) σ.injective,
    map_sum]
  apply Finset.sum_congr rfl
  intro m _
  dsimp only [g]
  rw [map_mul, LaurentPolynomial.mapAlgHom_C, LaurentPolynomial.mapAlgHom_T,
    Polynomial.coeff_map]
  change LaurentPolynomial.C (τ _) * _ = LaurentPolynomial.C (_ • f (σ _)) * _
  rw [map_smul, hf]

end HodgeAtoms
