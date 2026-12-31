module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.Polynomial.Basic

public section

namespace HodgeAtoms

/-- A polynomial and the Laurent rescaling `T 1 * invert (toLaurent q)` can agree only when
both polynomials have degree at most one, and then `p` is `q` with the coefficients swapped. -/
theorem coeff_linear {A : Type} [CommRing A] (p q : Polynomial A)
    (h : Polynomial.toLaurent p =
      LaurentPolynomial.T 1 * LaurentPolynomial.invert (Polynomial.toLaurent q)) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X ∧
    q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X ∧
    p.coeff 0 = q.coeff 1 ∧ p.coeff 1 = q.coeff 0 := by
  have hcoeff : ∀ n : ℤ,
      (Polynomial.toLaurent p).coeff n = (Polynomial.toLaurent q).coeff (1 - n) := by
    intro n
    rw [h, mul_comm, LaurentPolynomial.coeff_mul_T, LaurentPolynomial.invert_apply]
    congr 1
    ring
  have hneg : ∀ (r : Polynomial A) (m : ℤ), m < 0 → (Polynomial.toLaurent r).coeff m = 0 := by
    intro r m hm
    rw [LaurentPolynomial.coeff_toLaurent]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    simp only [Nat.castEmbedding_apply] at hk
    have h0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    omega
  have hnat : ∀ (r : Polynomial A) (m : ℤ), 0 ≤ m →
      (Polynomial.toLaurent r).coeff m = r.coeff m.toNat := by
    intro r m hm
    conv_lhs => rw [← Int.toNat_of_nonneg hm]
    exact LaurentPolynomial.coeff_toLaurent_natCast r m.toNat
  have h0 : p.coeff 0 = q.coeff 1 := by
    have h' := hcoeff 0
    rw [sub_zero,
      hnat p 0 (le_refl 0),
      hnat q 1 (by norm_num)] at h'
    exact h'
  have h1 : p.coeff 1 = q.coeff 0 := by
    have h' := hcoeff 1
    rw [sub_self,
      hnat p 1 (by norm_num),
      hnat q 0 (le_refl 0)] at h'
    exact h'
  have hk2p : ∀ k : ℕ, p.coeff (k + 2) = 0 := by
    intro k
    have h' := hcoeff ((k : ℤ) + 2)
    rw [show (1 : ℤ) - ((k : ℤ) + 2) = -((k : ℤ) + 1) by ring,
      hneg q _ (by omega : -((k : ℤ) + 1) < 0)] at h'
    rw [hnat p ((k : ℤ) + 2) (by omega)] at h'
    rwa [show ((k : ℤ) + 2).toNat = k + 2 by omega] at h'
  have hk2q : ∀ k : ℕ, q.coeff (k + 2) = 0 := by
    intro k
    have h' := hcoeff (-((k : ℤ) + 1))
    rw [hneg p _ (by omega : -((k : ℤ) + 1) < 0),
      show (1 : ℤ) - (-((k : ℤ) + 1)) = (k : ℤ) + 2 by ring,
      hnat q ((k : ℤ) + 2) (by omega)] at h'
    rw [show ((k : ℤ) + 2).toNat = k + 2 by omega] at h'
    exact h'.symm
  have hp : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
    apply Polynomial.ext
    intro n
    rcases n with _ | _ | k
    · simp [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    · simp [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    · rw [hk2p k]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        ite_eq_right (by omega : ¬ k + 2 = 0), ite_eq_right (by omega : ¬ k + 2 = 1),
        add_zero]
  have hq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
    apply Polynomial.ext
    intro n
    rcases n with _ | _ | k
    · simp [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    · simp [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    · rw [hk2q k]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        ite_eq_right (by omega : ¬ k + 2 = 0), ite_eq_right (by omega : ¬ k + 2 = 1),
        add_zero]
  exact ⟨hp, hq, h0, h1⟩

end HodgeAtoms
