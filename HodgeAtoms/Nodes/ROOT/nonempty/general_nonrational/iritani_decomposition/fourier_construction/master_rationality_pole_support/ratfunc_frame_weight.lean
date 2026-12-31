module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.field_coaction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.chart_weight

public section

open Polynomial

namespace HodgeAtoms

variable {K L : Type*} [Field K] [Field L]

/-- Compare the torus weights of a rational frame ratio on an overlap. -/
theorem ratFunc_frame_ratio_weight (f : RatFunc K) (hf : f ≠ 0)
    (l r : K →+* L) (t u : L) (ht : t ≠ 0)
    (i j : RatFunc K →+* RatFunc L)
    (hiC : ∀ c : K, i (RatFunc.C c) = RatFunc.C (l c))
    (hiX : i RatFunc.X = RatFunc.C t * RatFunc.X)
    (hjC : ∀ c : K, j (RatFunc.C c) = RatFunc.C (r c))
    (hjX : j RatFunc.X = RatFunc.X)
    (h : i f = j f * RatFunc.C u) :
    ratFuncLeadCoeff f ≠ 0 ∧
      l (ratFuncLeadCoeff f) * t ^ f.intDegree = r (ratFuncLeadCoeff f) * u := by
  have hmaps : ∀ (g : RatFunc K →+* RatFunc L) (m : K →+* L) (s : L),
      (∀ c : K, g (RatFunc.C c) = RatFunc.C (m c)) →
      g RatFunc.X = RatFunc.C s * RatFunc.X →
      ∀ p : K[X], g (algebraMap K[X] (RatFunc K) p) =
        algebraMap L[X] (RatFunc L)
          ((p.map m).comp (Polynomial.C s * Polynomial.X)) := by
    intro g m s hmC hmX p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        simp [map_add, hp, hq, Polynomial.map_add, Polynomial.add_comp]
    | monomial n a =>
        have hmono : algebraMap K[X] (RatFunc K) (Polynomial.monomial n a) =
            RatFunc.C a * (RatFunc.X : RatFunc K) ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [hmono, map_mul, map_pow, hmC, hmX,
          Polynomial.map_monomial, Polynomial.monomial_comp, map_mul, map_pow]
        simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  let P : L[X] := (f.num.map l).comp (Polynomial.C t * Polynomial.X)
  let Q : L[X] := (f.denom.map l).comp (Polynomial.C t * Polynomial.X)
  have hip : i (algebraMap K[X] (RatFunc K) f.num) = algebraMap L[X] (RatFunc L) P :=
    hmaps i l t hiC hiX f.num
  have hiq : i (algebraMap K[X] (RatFunc K) f.denom) = algebraMap L[X] (RatFunc L) Q :=
    hmaps i l t hiC hiX f.denom
  have hjp : j (algebraMap K[X] (RatFunc K) f.num) =
      algebraMap L[X] (RatFunc L) (f.num.map r) := by
    have h1 := hmaps j r 1 hjC (by simpa using hjX) f.num
    simpa using h1
  have hjq : j (algebraMap K[X] (RatFunc K) f.denom) =
      algebraMap L[X] (RatFunc L) (f.denom.map r) := by
    have h1 := hmaps j r 1 hjC (by simpa using hjX) f.denom
    simpa using h1
  have hi_f : i f =
      algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := by
    rw [← RatFunc.num_div_denom f, map_div₀, hip, hiq]
  have hj_f : j f =
      algebraMap L[X] (RatFunc L) (f.num.map r) /
        algebraMap L[X] (RatFunc L) (f.denom.map r) := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀, hjp, hjq]
  have hrat : algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q =
      (algebraMap L[X] (RatFunc L) (f.num.map r) /
        algebraMap L[X] (RatFunc L) (f.denom.map r)) * RatFunc.C u := by
    rw [← hi_f, ← hj_f]
    exact h
  have hCu : RatFunc.C u = algebraMap L[X] (RatFunc L) (Polynomial.C u) := by
    rw [RatFunc.algebraMap_C]
  rw [hCu] at hrat
  have hmapden : f.denom.map l ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff l.injective]
    exact RatFunc.denom_ne_zero f
  have hQ_ne : Q ≠ 0 := by
    intro h0
    exact hmapden ((Polynomial.comp_C_mul_X_eq_zero_iff (r := t)
      (mem_nonZeroDivisors_iff_ne_zero.mpr ht)).mp h0)
  have hQr_ne : f.denom.map r ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff r.injective]
    exact RatFunc.denom_ne_zero f
  have hB : algebraMap L[X] (RatFunc L) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ_ne
  have hD : algebraMap L[X] (RatFunc L) (f.denom.map r) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hQr_ne
  have hwrap : algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q =
      (algebraMap L[X] (RatFunc L) (f.num.map r) *
          algebraMap L[X] (RatFunc L) (Polynomial.C u)) /
        algebraMap L[X] (RatFunc L) (f.denom.map r) := by
    rw [hrat, div_mul_eq_mul_div]
  have hpoly_rat :
      algebraMap L[X] (RatFunc L) P * algebraMap L[X] (RatFunc L) (f.denom.map r) =
        (algebraMap L[X] (RatFunc L) (f.num.map r) *
            algebraMap L[X] (RatFunc L) (Polynomial.C u)) *
          algebraMap L[X] (RatFunc L) Q :=
    (div_eq_div_iff hB hD).mp hwrap
  have hpoly : P * f.denom.map r = (f.num.map r * Polynomial.C u) * Q := by
    apply RatFunc.algebraMap_injective (K := L)
    simpa only [map_mul] using hpoly_rat
  have hchart := chart_frame_ratio_weight f.num f.denom
    (RatFunc.denom_ne_zero f) l r t u ht hpoly
  have hlead : ratFuncLeadCoeff f =
      f.num.leadingCoeff / f.denom.leadingCoeff := by
    have h1 := ratFuncLeadCoeff_algebraMap_div (p := f.num) (q := f.denom)
      (RatFunc.denom_ne_zero f)
    rwa [RatFunc.num_div_denom f] at h1
  have hg_ne : ratFuncLeadCoeff f ≠ 0 := by
    rw [hlead]
    exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf))
      (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero f))
  refine ⟨hg_ne, ?_⟩
  rw [hlead, RatFunc.intDegree]
  exact hchart

end HodgeAtoms
