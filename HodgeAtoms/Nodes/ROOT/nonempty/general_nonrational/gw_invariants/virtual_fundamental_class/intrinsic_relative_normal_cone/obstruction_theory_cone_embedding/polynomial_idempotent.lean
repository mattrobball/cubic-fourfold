module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

namespace HodgeAtoms

universe u

/-- Over any commutative ring `A`, if polynomials `p, q ∈ A[X]` satisfy `p(XY) = p(X) p(Y)` in
`A[X][Y]`, `q(0) = 0`, and `p(q(X)) = X`, then `p = X`. -/
theorem polynomial_eq_X_of_mul_comp {A : Type u} [CommRing A] {p q : Polynomial A}
    (hp_mul : p.eval₂ (Polynomial.C.comp Polynomial.C)
        (Polynomial.C Polynomial.X * Polynomial.X) =
      Polynomial.C p * p.map Polynomial.C)
    (hq0 : q.coeff 0 = 0)
    (hpq : p.comp q = Polynomial.X) :
    p = Polynomial.X := by
  have hcoeff : ∀ m n : ℕ, p.coeff m * p.coeff n = if m = n then p.coeff n else 0 := by
    intro m n
    have hmn := congrArg (fun F : Polynomial (Polynomial A) => (F.coeff n).coeff m) hp_mul
    have hrhs : ((Polynomial.C p * p.map Polynomial.C).coeff n).coeff m =
        p.coeff m * p.coeff n := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_mul_C]
    have hlhs : ((p.eval₂ (Polynomial.C.comp Polynomial.C)
        (Polynomial.C Polynomial.X * Polynomial.X)).coeff n).coeff m =
        if m = n then p.coeff n else 0 := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.coeff_sum, Polynomial.sum_def]
      have hterm : ∀ k : ℕ,
          (Polynomial.C (Polynomial.C (p.coeff k)) *
            (Polynomial.C Polynomial.X * Polynomial.X) ^ k).coeff n =
          if n = k then Polynomial.C (p.coeff k) * Polynomial.X ^ k else 0 := by
        intro k
        rw [mul_pow, ← map_pow Polynomial.C Polynomial.X k, ← mul_assoc,
          ← map_mul Polynomial.C, Polynomial.coeff_C_mul_X_pow]
      simp_rw [RingHom.comp_apply, hterm]
      rw [Finset.sum_ite_eq]
      by_cases hn : n ∈ p.support
      · simp only [hn, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
      · have hpn : p.coeff n = 0 := by simpa [Polynomial.mem_support_iff] using hn
        simp only [hn, ↓reduceIte, Polynomial.coeff_zero, hpn, ite_self]
    rw [hlhs, hrhs] at hmn
    exact hmn.symm
  have hmul1 : ∀ f g : Polynomial A, f.coeff 0 = 0 → g.coeff 0 = 0 → (f * g).coeff 1 = 0 := by
    intro f g hf hg
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j) 1]
    simp [Finset.sum_range_succ, hf, hg]
  have hqpow0 : ∀ k : ℕ, k ≠ 0 → (q ^ k).coeff 0 = 0 := by
    intro k hk
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, hq0, zero_pow hk]
  have hqpow1 : ∀ k : ℕ, 2 ≤ k → (q ^ k).coeff 1 = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 + m = (m + 1) + 1 by omega, pow_succ]
    exact hmul1 (q ^ (m + 1)) q (hqpow0 (m + 1) (Nat.succ_ne_zero m)) hq0
  have hcomp1 : (p.comp q).coeff 1 = p.coeff 1 * q.coeff 1 := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum, Polynomial.sum_def]
    by_cases h1 : 1 ∈ p.support
    · rw [Finset.sum_eq_single 1]
      · rw [Polynomial.coeff_C_mul, pow_one]
      · intro k _ hk
        rw [Polynomial.coeff_C_mul]
        rcases k with _ | _ | m
        · simp [Polynomial.coeff_one]
        · exact (hk rfl).elim
        · rw [hqpow1 (m + 2) (by omega), mul_zero]
      · intro hnot
        exact (hnot h1).elim
    · have hp1 : p.coeff 1 = 0 := by simpa [Polynomial.mem_support_iff] using h1
      rw [hp1, zero_mul]
      apply Finset.sum_eq_zero
      intro k hk
      have hk1 : k ≠ 1 := fun h => h1 (h ▸ hk)
      rw [Polynomial.coeff_C_mul]
      rcases k with _ | _ | m
      · simp [Polynomial.coeff_one]
      · exact (hk1 rfl).elim
      · rw [hqpow1 (m + 2) (by omega), mul_zero]
  have ha1_idem : p.coeff 1 * p.coeff 1 = p.coeff 1 := by
    simpa using hcoeff 1 1
  have ha1_mul_q1 : p.coeff 1 * q.coeff 1 = 1 := by
    rw [← hcomp1, hpq, Polynomial.coeff_X_one]
  have ha1 : p.coeff 1 = 1 := by
    calc p.coeff 1
        = p.coeff 1 * 1 := (mul_one _).symm
      _ = p.coeff 1 * (p.coeff 1 * q.coeff 1) := by rw [ha1_mul_q1]
      _ = (p.coeff 1 * p.coeff 1) * q.coeff 1 := by rw [mul_assoc]
      _ = p.coeff 1 * q.coeff 1 := by rw [ha1_idem]
      _ = 1 := ha1_mul_q1
  ext m
  by_cases hm : m = 1
  · subst hm
    rw [ha1, Polynomial.coeff_X_one]
  · have hm0 : p.coeff m * p.coeff 1 = 0 := by
      simpa [hm] using hcoeff m 1
    rw [ha1, mul_one] at hm0
    rw [hm0]
    simp [Polynomial.coeff_X, Ne.symm hm]

end HodgeAtoms
