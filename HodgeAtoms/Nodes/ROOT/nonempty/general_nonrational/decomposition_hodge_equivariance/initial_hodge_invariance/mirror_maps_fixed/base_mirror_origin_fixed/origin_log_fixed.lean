module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

namespace HodgeAtoms

/-- An automorphism fixing the coefficients of E fixes those of log E. -/
theorem baseOrigin_log_coeff_fixed {R : Type*} [Ring R] [Algebra ℂ R] (σ : R →ₐ[ℂ] R)
    (E : PowerSeries (LaurentPolynomial R))
    (hE : ∀ (k : ℕ) (z : ℤ), σ ((PowerSeries.coeff k E).coeff z) = (PowerSeries.coeff k E).coeff z)
    (k : ℕ) (z : ℤ) :
    σ ((∑ i ∈ Finset.range k, ((-1 : ℂ) ^ i / ((i : ℂ) + 1)) •
        PowerSeries.coeff k ((E - 1) ^ (i + 1))).coeff z) =
      (∑ i ∈ Finset.range k, ((-1 : ℂ) ^ i / ((i : ℂ) + 1)) •
        PowerSeries.coeff k ((E - 1) ^ (i + 1))).coeff z := by
  classical
  let K := AlgHom.equalizer σ (AlgHom.id ℂ R)
  have hK : ∀ x : R, x ∈ K ↔ σ x = x := fun x => AlgHom.mem_equalizer σ (AlgHom.id ℂ R) x
  have hz : ∀ y : ℤ, (0 : LaurentPolynomial R).coeff y ∈ K := by
    intro y
    show (0 : R) ∈ K
    exact K.zero_mem
  have ho : ∀ y : ℤ, (1 : LaurentPolynomial R).coeff y ∈ K := by
    intro y
    rw [LaurentPolynomial.coeff_one]
    split_ifs with hy
    · exact K.one_mem
    · exact K.zero_mem
  have ha : ∀ (p q : LaurentPolynomial R), (∀ y, p.coeff y ∈ K) → (∀ y, q.coeff y ∈ K) →
      ∀ y, (p + q).coeff y ∈ K := by
    intro p q hp hq y
    show p.coeff y + q.coeff y ∈ K
    exact K.add_mem (hp y) (hq y)
  have hs : ∀ (c : ℂ) (p : LaurentPolynomial R), (∀ y, p.coeff y ∈ K) →
      ∀ y, (c • p).coeff y ∈ K := by
    intro c p hp y
    rw [AddMonoidAlgebra.coeff_smul_apply]
    exact K.smul_mem (hp y) c
  have hsmul : ∀ (c : ℂ) {x : R}, x ∈ K → c • x ∈ K := fun c _ hx => K.smul_mem hx c
  have hm : ∀ (p q : LaurentPolynomial R), (∀ y, p.coeff y ∈ K) → (∀ y, q.coeff y ∈ K) →
      ∀ y, (p * q).coeff y ∈ K := by
    intro p q hp hq y
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    show (∑ m₁ ∈ p.coeff.support,
        ∑ m₂ ∈ q.coeff.support, if m₁ + m₂ = y then p.coeff m₁ * q.coeff m₂ else 0) ∈ K
    apply K.sum_mem
    intro m₁ _
    apply K.sum_mem
    intro m₂ _
    split_ifs with h
    · exact K.mul_mem (hp m₁) (hq m₂)
    · exact K.zero_mem
  have hE1 : ∀ (m : ℕ) (y : ℤ), ((E - 1).coeff m).coeff y ∈ K := by
    intro m y
    have hsub : PowerSeries.coeff m (E - 1) =
        PowerSeries.coeff m E - PowerSeries.coeff m (1 : PowerSeries (LaurentPolynomial R)) :=
      map_sub _ _ _
    rw [hsub]
    show (PowerSeries.coeff m E).coeff y -
        (PowerSeries.coeff m (1 : PowerSeries (LaurentPolynomial R))).coeff y ∈ K
    apply K.sub_mem (hE m y)
    rw [PowerSeries.coeff_one]
    split_ifs with hm
    · exact ho y
    · exact hz y
  have hpow : ∀ (i : ℕ) (m : ℕ) (y : ℤ), (((E - 1) ^ i).coeff m).coeff y ∈ K := by
    intro i
    induction i with
    | zero =>
      intro m y
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs with hm
      · exact ho y
      · exact hz y
    | succ i ih =>
      intro m y
      rw [pow_succ, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      apply K.sum_mem
      intro ⟨a, b⟩ _
      apply hm
      · exact fun y' => ih a y'
      · exact fun y' => hE1 b y'
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (hK _).mp (hs _ _ (fun y' => hpow (i + 1) k y') z)

end HodgeAtoms
