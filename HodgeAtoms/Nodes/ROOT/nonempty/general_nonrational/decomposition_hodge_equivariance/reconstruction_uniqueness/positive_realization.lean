module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The weight fixes the loop exponent, and positivity bounds the Laurent exponents below. -/
theorem exists_positiveLoopSeries_of_weight
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : ℤ) (hu : u < 0) (b : D → (K →₀ ℕ) → ℤ)
    (a : D → (K →₀ ℕ) → ℤ → ℤ → ℂ)
    (ha : ∀ d m k z, a d m k z ≠ 0 →
      OddSquarefree p m ∧ 0 ≤ z ∧ b d m + u * k + 2 * z = 0) :
    ∃ x : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)), ∀ d m k z,
      (((x.coeff d).coeff m).coeff k).coeff z = a d m k z := by
  have pol (d : D) (m : K →₀ ℕ) (k : ℤ) :
      ∃ P : LaurentPolynomial ℂ, ∀ z, P.coeff z = a d m k z := by
    by_cases h : ∃ z, a d m k z ≠ 0
    · obtain ⟨z, hz⟩ := h
      refine ⟨LaurentPolynomial.C (a d m k z) * LaurentPolynomial.T z, fun t => ?_⟩
      rw [LaurentPolynomial.coeff_C_mul_T]
      split_ifs with ht
      · rw [ht]
      · by_contra hn
        have h1 := (ha d m k z hz).2.2
        have h2 := (ha d m k t (Ne.symm hn)).2.2
        omega
    · push Not at h
      exact ⟨0, fun z => (h z).symm⟩
  choose P hP using pol
  have nz (d : D) (m : K →₀ ℕ) (k : ℤ) (h : P d m k ≠ 0) :
      ∃ z, a d m k z ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (LaurentPolynomial.ext fun z => (hP d m k z).trans (hn z))
  let L (d : D) (m : K →₀ ℕ) : LaurentSeries (LaurentPolynomial ℂ) :=
    ⟨P d m, by
      apply Set.IsWF.isPWO
      apply BddBelow.isWF
      refine ⟨min 0 (b d m), ?_⟩
      intro k hk
      obtain ⟨z, hz⟩ := nz d m k hk
      obtain ⟨-, hz0, he⟩ := ha d m k z hz
      by_contra! hlt
      have hk0 : k < 0 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hkb : k < b d m := lt_of_lt_of_le hlt (min_le_right _ _)
      have ht := mul_nonneg (show 0 ≤ -u - 1 by omega) (neg_nonneg.mpr hk0.le)
      nlinarith⟩
  let S (d : D) : SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
      (LaurentSeries (LaurentPolynomial ℂ))) :=
    ⟨L d, fun hm => HahnSeries.ext (funext fun k => by
      change P d _ k = 0
      by_contra h
      obtain ⟨z, hz⟩ := nz d _ k h
      exact hm (ha d _ k z hz).1)⟩
  exact ⟨⟨S, fun c => (hfin c).subset fun _ h => h.2⟩, hP⟩

end HodgeAtoms
