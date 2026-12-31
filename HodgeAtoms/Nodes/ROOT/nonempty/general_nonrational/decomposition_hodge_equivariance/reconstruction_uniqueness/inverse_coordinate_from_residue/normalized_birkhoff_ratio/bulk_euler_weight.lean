module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Euler weight as a sum of bulk derivative terms

The right partial derivative in a supercommuting variable, right-multiplied by the variable
itself, recovers the weight of the monomial: the coefficient of `∂_a y * X_a` at `m` is
`m a` times the coefficient of `y` at `m` (`pderiv_mul_X_coeff`). Summing over the labels
gives the total degree operator (`sum_pderiv_mul_X_coeff`). The sign lemma
`neg_one_pow_koszulExponent_triple` shows that the Koszul signs from removing a variable,
from a convolution, and from the derivative cancel in threes.
-/

namespace HodgeAtoms

open TauCeti Finset

public noncomputable section

set_option quotPrecheck false

/-- A unit-valued sign acting on a `Q`-valued scalar is `(-1 : Q) ^ n` times it. -/
private theorem units_neg_one_pow_smul {Q : Type*} [CommRing Q] (y : Q) (n : ℕ) :
    (-1 : ℤˣ) ^ n • y = (-1 : Q) ^ n * y := by
  rw [Units.smul_def, Units.val_pow_eq_pow_val]
  simp

/-- An even power of the central sign is `1`. -/
private theorem neg_one_pow_two_eq_one {Q : Type*} [CommRing Q] (ε : ℕ) :
    (-1 : Q) ^ ε * (-1 : Q) ^ ε = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  have h2 : (-1 : Q) ^ 2 = 1 := by rw [pow_two, neg_mul_neg, one_mul]
  rw [h2, one_pow]

/-- A sign factor cancels against its own double occurrence. -/
private theorem neg_one_pow_mul_neg_one_pow_mul {Q : Type*} [CommRing Q] (c y : Q) (ε : ℕ) :
    (-1 : Q) ^ ε * (c * ((-1 : Q) ^ ε * y)) = c * y := by
  rw [mul_left_comm ((-1 : Q) ^ ε) c ((-1 : Q) ^ ε * y),
    ← mul_assoc ((-1 : Q) ^ ε) ((-1 : Q) ^ ε) y, neg_one_pow_two_eq_one, one_mul]

/-- The coefficient of `∂_a y` times the variable `X_a` at a monomial `m`: only the splitting
`(m - single a 1, single a 1)` of the antidiagonal of `m` survives, and the Koszul sign appears
twice, so it cancels. The result is the exponent `m a` times the coefficient of `y` at `m`. -/
theorem pderiv_mul_X_coeff {K : Type*} [LinearOrder K]
    (par : K → ZMod 2) {Q : Type*} [CommRing Q]
    (y : TauCeti.SuperMvPowerSeries par (AlgHom.id Q Q)) (a : K) (m : K →₀ ℕ) :
    (TauCeti.SuperMvPowerSeries.pderiv par (AlgHom.id Q Q) a y *
        TauCeti.SuperMvPowerSeries.X par (AlgHom.id Q Q) a).coeff m =
      (m a : Q) * y.coeff m := by
  by_cases hm : TauCeti.OddSquarefree par m
  · rw [TauCeti.SuperMvPowerSeries.coeff_mul _ _ hm]
    have hσ : ∀ n : ℕ, (AlgHom.id Q Q) ^ n = AlgHom.id Q Q := fun n => one_pow _
    simp only [hσ, AlgHom.id_apply]
    by_cases ha : 1 ≤ m a
    · -- only the pair `(m - single a 1, single a 1)` survives
      have hsingle_le : Finsupp.single a (1 : ℕ) ≤ m :=
        Finsupp.single_le_iff.mpr (by simpa using ha)
      have hsne0 : m a ≠ 0 := by omega
      set p : (K →₀ ℕ) × (K →₀ ℕ) := (m - Finsupp.single a (1 : ℕ), Finsupp.single a (1 : ℕ)) with hp
      have hp_mem : p ∈ Finset.antidiagonal m := by
        rw [Finset.mem_antidiagonal]
        exact Finsupp.sub_add_single_one_cancel hsne0
      have huniq : ∀ q ∈ Finset.antidiagonal m, q ≠ p →
          ((-1 : ℤˣ) ^ TauCeti.koszulExponent par q.1 q.2) •
              ((TauCeti.SuperMvPowerSeries.pderiv par (AlgHom.id Q Q) a y).coeff q.1 *
                (TauCeti.SuperMvPowerSeries.X par (AlgHom.id Q Q) a).coeff q.2) = 0 := by
        intro q hq hqne
        rw [Finset.mem_antidiagonal] at hq
        by_cases hs : q.2 = Finsupp.single a (1 : ℕ)
        · exfalso
          apply hqne
          have h1 : q.1 = m - Finsupp.single a (1 : ℕ) := by
            ext b
            by_cases hb : b = a
            · subst b
              have h3 := Finsupp.ext_iff.mp hq a
              rw [Finsupp.add_apply, hs, Finsupp.single_eq_same] at h3
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
              omega
            · have h4 := Finsupp.ext_iff.mp hq b
              rw [Finsupp.add_apply, hs, Finsupp.single_apply, ite_eq_right (Ne.symm hb),
                add_zero] at h4
              rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hb), Nat.sub_zero]
              exact h4
          exact Prod.ext h1 hs
        · rw [TauCeti.SuperMvPowerSeries.coeff_X_ne hs, mul_zero, smul_zero]
      refine Eq.trans (Finset.sum_eq_single p huniq (fun h => absurd hp_mem h)) ?_
      rw [hp]
      rw [TauCeti.SuperMvPowerSeries.coeff_X_same, mul_one]
      rw [TauCeti.SuperMvPowerSeries.coeff_pderiv,
        Finsupp.sub_add_single_one_cancel hsne0]
      have hmc : (((m - Finsupp.single a (1 : ℕ)) a : ℕ) : Q) + 1 = (m a : Q) := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub ha, Nat.cast_one,
          sub_add_cancel]
      rw [hmc,
        units_neg_one_pow_smul (y.coeff m) _,
        units_neg_one_pow_smul ((m a : Q) * ((-1 : Q) ^ _ * y.coeff m)) _]
      exact neg_one_pow_mul_neg_one_pow_mul _ _ _
    · -- `m a = 0`: no splitting survives and the weight vanishes
      have ha0 : m a = 0 := Nat.eq_zero_of_not_pos ha
      have hterm : ∀ q ∈ Finset.antidiagonal m,
          ((-1 : ℤˣ) ^ TauCeti.koszulExponent par q.1 q.2) •
              ((TauCeti.SuperMvPowerSeries.pderiv par (AlgHom.id Q Q) a y).coeff q.1 *
                (TauCeti.SuperMvPowerSeries.X par (AlgHom.id Q Q) a).coeff q.2) = 0 := by
        intro q hq
        rw [Finset.mem_antidiagonal] at hq
        by_cases hs : q.2 = Finsupp.single a (1 : ℕ)
        · exfalso
          have h2 := Finsupp.ext_iff.mp hq a
          rw [Finsupp.add_apply, hs, Finsupp.single_eq_same] at h2
          omega
        · rw [TauCeti.SuperMvPowerSeries.coeff_X_ne hs, mul_zero, smul_zero]
      refine Eq.trans (Finset.sum_eq_zero hterm) ?_
      rw [show ((m a : Q)) = 0 from by rw [ha0, Nat.cast_zero], zero_mul]
  · rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
      TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree y hm, mul_zero]

/-- The sum over all labels of the weight of the `a`-th bulk variable: the total degree
operator. -/
theorem sum_pderiv_mul_X_coeff {K : Type*} [LinearOrder K] [Fintype K]
    (par : K → ZMod 2) {Q : Type*} [CommRing Q]
    (y : TauCeti.SuperMvPowerSeries par (AlgHom.id Q Q)) (m : K →₀ ℕ) :
    ∑ a ∈ Finset.univ,
        (TauCeti.SuperMvPowerSeries.pderiv par (AlgHom.id Q Q) a y *
          TauCeti.SuperMvPowerSeries.X par (AlgHom.id Q Q) a).coeff m =
      ((Finsupp.degree m : ℕ) : Q) * y.coeff m := by
  refine Eq.trans (Finset.sum_congr rfl (fun a _ => pderiv_mul_X_coeff par y a m)) ?_
  rw [← Finset.sum_mul]
  congr 1
  have h1 : Finsupp.degree m = ∑ a ∈ Finsupp.support m, m a := rfl
  have h2 : ∑ a ∈ Finsupp.support m, m a = ∑ a ∈ Finset.univ, m a :=
    Finset.sum_subset (Finset.subset_univ _)
      (fun a _ ha => by rw [Finsupp.notMem_support_iff.mp ha])
  rw [h1, h2, Nat.cast_sum]

/-- The Koszul signs from removing `p_a` from `m`, from a convolution, and from removing `p_a`
from `w` differ by an even exponent: the sign in `q.1 * X_a` of the pair `(m - s, s)` with
`m = u + w` and `s = single a 1` is the sign of the convolution `u * w`. More precisely the two
sides of the equation differ by twice the sign index of `w - s` against `s`. -/
theorem neg_one_pow_koszulExponent_triple {K : Type*} [LinearOrder K]
    (par : K → ZMod 2) {u w m : K →₀ ℕ} (h : u + w = m) (a : K) (hua : 1 ≤ w a) :
    (-1 : ℤˣ) ^ (TauCeti.koszulExponent par (m - Finsupp.single a (1 : ℕ)) (Finsupp.single a (1 : ℕ)) +
        TauCeti.koszulExponent par u (w - Finsupp.single a (1 : ℕ)) +
        TauCeti.koszulExponent par (w - Finsupp.single a (1 : ℕ)) (Finsupp.single a (1 : ℕ))) =
      (-1 : ℤˣ) ^ TauCeti.koszulExponent par u w := by
  have hwa : w a ≠ 0 := by omega
  have hsub : m - Finsupp.single a (1 : ℕ) = u + (w - Finsupp.single a (1 : ℕ)) := by
    ext b
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    have hbw : u b + w b = m b := by
      have := Finsupp.ext_iff.mp h b
      rw [Finsupp.add_apply] at this
      exact this
    by_cases hb : b = a
    · subst b
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right (Ne.symm hb)]
      omega
  have hwss : w - Finsupp.single a (1 : ℕ) + Finsupp.single a (1 : ℕ) = w :=
    Finsupp.sub_add_single_one_cancel hwa
  have hadd : ∀ A B L : K →₀ ℕ,
      TauCeti.koszulExponent par (A + B) L =
        TauCeti.koszulExponent par A L + TauCeti.koszulExponent par B L :=
    fun A B L => by rw [map_add, AddMonoidHom.add_apply]
  have hadd2 : ∀ L A B : K →₀ ℕ,
      TauCeti.koszulExponent par L (A + B) =
        TauCeti.koszulExponent par L A + TauCeti.koszulExponent par L B :=
    fun L A B => map_add (TauCeti.koszulExponent par L) A B
  have hadd_u_w : TauCeti.koszulExponent par u w =
      TauCeti.koszulExponent par u (w - Finsupp.single a (1 : ℕ)) +
        TauCeti.koszulExponent par u (Finsupp.single a (1 : ℕ)) := by
    have h1 := hadd2 u (w - Finsupp.single a (1 : ℕ)) (Finsupp.single a (1 : ℕ))
    rw [hwss] at h1
    exact h1
  have hemps : (TauCeti.koszulExponent par (m - Finsupp.single a (1 : ℕ)) (Finsupp.single a (1 : ℕ)) +
      TauCeti.koszulExponent par u (w - Finsupp.single a (1 : ℕ)) +
      TauCeti.koszulExponent par (w - Finsupp.single a (1 : ℕ)) (Finsupp.single a (1 : ℕ))) =
      2 * TauCeti.koszulExponent par (w - Finsupp.single a (1 : ℕ)) (Finsupp.single a (1 : ℕ)) +
        (TauCeti.koszulExponent par u (w - Finsupp.single a (1 : ℕ)) +
          TauCeti.koszulExponent par u (Finsupp.single a (1 : ℕ))) := by
    rw [hsub, hadd u (w - Finsupp.single a (1 : ℕ)) (Finsupp.single a (1 : ℕ))]
    omega
  have hunit2 : (-1 : ℤˣ) ^ 2 = 1 := Units.ext (by decide)
  rw [hemps, hadd_u_w, pow_add, pow_mul, hunit2, one_pow, one_mul]

end

end HodgeAtoms
