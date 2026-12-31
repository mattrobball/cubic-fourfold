module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.HahnSeries.Multiplication
import HodgeAtoms.Blueprint.Attr

public noncomputable section

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

/-- Cancelling a unit-leading clearing polynomial from the pole end: if every
cleared coefficient of a Laurent series `s` vanishes, then `s = 0`.

This is the algebraic step that makes `CenterInverseLambdaExpansion` determine
its series. Compare cleared coefficients at the order of `s` shifted by
`-natDegree den`: every lower contribution to `s` is zero, every higher degree
of `den` vanishes, and the surviving scalar `den.leadingCoeff` is a unit, so
the leading coefficient of `s` is zero. Two expansions that clear the same
denominator against the same numerator are therefore equal (apply this to their
difference). Distinct `CenterInverseLambdaExpansion` witnesses are compared by
cross-multiplying denominators to a common clearing of this form. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_center_inverse_lambda_uniqueness"]
theorem centerMapJacobian_child2_centerInverseLambdaUnique
    {R : Type*} [Ring R]
    (den : Polynomial R) (s : LaurentSeries R)
    (hlead : IsUnit den.leadingCoeff)
    (hmul : ∀ n : ℤ, den.sum (fun k a => a * s.coeff (n + k)) = 0) :
    s = 0 := by
  classical
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim s 0
  replace hR := not_subsingleton_iff_nontrivial.mp hR
  by_contra hs
  have hden : den ≠ 0 :=
    (Polynomial.leadingCoeff_eq_zero.not).mp (@IsUnit.ne_zero R _ hR _ hlead)
  set n : ℤ := s.order - (den.natDegree : ℤ)
  have hsum := hmul n
  have hcollapse :
      den.sum (fun k a => a * s.coeff (n + k)) =
        den.leadingCoeff * s.coeff s.order := by
    rw [Polynomial.sum_def]
    refine (Finset.sum_eq_single den.natDegree ?_ ?_).trans ?_
    · intro k hk hkne
      have hklt : k < den.natDegree :=
        lt_of_le_of_ne (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk))
          hkne
      have : n + (k : ℤ) < s.order := by
        simp only [n]
        linarith
      rw [HahnSeries.coeff_eq_zero_of_lt_order this, mul_zero]
    · intro hnot
      exact absurd (Polynomial.mem_support_iff.mpr (by
        rw [Polynomial.coeff_natDegree]
        exact (Polynomial.leadingCoeff_eq_zero.not.mpr hden))) hnot
    · simp only [n, Polynomial.coeff_natDegree, sub_add_cancel]
  rw [hcollapse] at hsum
  exact hs ((HahnSeries.coeff_order_eq_zero).mp
    ((IsUnit.mul_right_eq_zero hlead).mp hsum))

/-- Same clearing data: the Laurent series solving the coefficient equations is unique. -/
theorem centerInverseLambda_series_unique_of_same_clearing
    {R : Type*} [Ring R]
    (den p : Polynomial R) (s₁ s₂ : LaurentSeries R)
    (hlead : IsUnit den.leadingCoeff)
    (h₁ : ∀ n : ℤ, den.sum (fun k a => a * s₁.coeff (n + k)) =
      if n ≤ 0 then p.coeff ((-n).toNat) else 0)
    (h₂ : ∀ n : ℤ, den.sum (fun k a => a * s₂.coeff (n + k)) =
      if n ≤ 0 then p.coeff ((-n).toNat) else 0) :
    s₁ = s₂ := by
  classical
  refine sub_eq_zero.mp
    (centerMapJacobian_child2_centerInverseLambdaUnique den (s₁ - s₂) hlead ?_)
  intro n
  have hlin :
      den.sum (fun k a => a * (s₁ - s₂).coeff (n + k)) =
        den.sum (fun k a => a * s₁.coeff (n + k)) -
          den.sum (fun k a => a * s₂.coeff (n + k)) := by
    simp only [Polynomial.sum_def, HahnSeries.coeff_sub, mul_sub]
    exact Finset.sum_sub_distrib _ _
  rw [hlin, h₁, h₂, sub_self]

end HodgeAtoms
