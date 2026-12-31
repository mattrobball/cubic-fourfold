module

public import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.Ring.Powers
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.SimpleRing.Basic

public section

open Polynomial

namespace HodgeAtoms

variable {K L : Type*} [Field K] [Field L]

/-- Compare the leading terms of a frame ratio on an overlap. The two
chart maps need not induce an action on the chart field itself. -/
theorem chart_frame_ratio_weight (p q : K[X]) (hq : q ≠ 0)
    (l r : K →+* L) (t u : L) (ht : t ≠ 0)
    (h : (p.map l).comp (C t * X) * q.map r =
      (p.map r * C u) * (q.map l).comp (C t * X)) :
    l (p.leadingCoeff / q.leadingCoeff) * t ^ ((p.natDegree : ℤ) - q.natDegree) =
      r (p.leadingCoeff / q.leadingCoeff) * u := by
  have hdeg : (C t * X).natDegree ≠ 0 := by rw [natDegree_C_mul_X t ht]; decide
  have he := congrArg Polynomial.leadingCoeff h
  simp only [leadingCoeff_mul, leadingCoeff_comp hdeg, leadingCoeff_X, mul_one,
    leadingCoeff_C, natDegree_map_eq_of_injective l.injective,
    leadingCoeff_map_of_injective l.injective, leadingCoeff_map_of_injective r.injective] at he
  have hne := leadingCoeff_ne_zero.mpr hq
  rw [map_div₀, map_div₀, zpow_sub₀ ht, zpow_natCast, zpow_natCast,
    div_mul_div_comm, div_mul_eq_mul_div₀,
    div_eq_div_iff (mul_ne_zero ((map_ne_zero_iff l l.injective).mpr
      hne) (pow_ne_zero _ ht))
      ((map_ne_zero_iff r r.injective).mpr hne)]
  exact he

/-- A uniform finite exponent on the fibre character over an infinite
stabilizer forces the rational frame ratio to have weight zero. -/
theorem chart_frame_ratio_degree_eq_of_infinite_stabilizer
    (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) (l : K →+* L)
    (S : Set L) (hS : S.Infinite) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ t ∈ S, t ≠ 0 ∧ ∃ u : L, u ^ n = 1 ∧
      (p.map l).comp (C t * X) * q.map l =
        (p.map l * C u) * (q.map l).comp (C t * X)) :
    p.natDegree = q.natDegree := by
  by_contra hne
  apply hS
  have hmn : p.natDegree * n ≠ q.natDegree * n := fun he => hne (mul_right_cancel₀ hn he)
  refine (TauCeti.finite_setOf_pow_eq_pow (K := L) hmn).subset ?_
  intro t ht
  obtain ⟨ht0, u, hu, hc⟩ := h t ht
  have he := chart_frame_ratio_weight p q hq l l t u ht0 hc
  have hg : l (p.leadingCoeff / q.leadingCoeff) ≠ 0 := by
    rw [map_div₀]
    exact div_ne_zero ((map_ne_zero_iff l l.injective).mpr (leadingCoeff_ne_zero.mpr hp))
      ((map_ne_zero_iff l l.injective).mpr (leadingCoeff_ne_zero.mpr hq))
  have hw := mul_left_cancel₀ hg he
  rw [zpow_sub₀ ht0, zpow_natCast, zpow_natCast] at hw
  rw [← hw, div_pow, div_eq_iff (pow_ne_zero n (pow_ne_zero _ ht0)), one_mul] at hu
  change t ^ (p.natDegree * n) = t ^ (q.natDegree * n)
  rw [pow_mul, pow_mul, hu]

end HodgeAtoms
