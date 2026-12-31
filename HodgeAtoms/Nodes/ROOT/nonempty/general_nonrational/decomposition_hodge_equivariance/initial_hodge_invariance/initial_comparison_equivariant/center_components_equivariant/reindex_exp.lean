module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.trunc_exp

public noncomputable section

namespace HodgeAtoms

theorem fourierCoefficientReindex_exp {L M A : Type*} [Ring A] [Algebra ℂ A]
    (z₀ : L) (m : M) (u out : L × ℤ → M → Polynomial A) (κ : ℂ) (hκ : κ ≠ 0)
    (s a : ℤ) (hs : 0 < s)
    (hRe : FourierCoefficientReindex (fun l : L × ℤ => (l.1, s * l.2 + a))
      (fun l m => κ • u l m) out)
    (hval : ∀ t, out (z₀, s * t + a) m = κ • u (z₀, t) m)
    (B : ℤ) (hB : ∀ k < B, out (z₀, k) m = 0)
    (T : PowerSeries (LaurentPolynomial A)) (h0 : PowerSeries.coeff 0 T = 0)
    (O : LaurentSeries (LaurentPolynomial A))
    (hO : ∀ K₀ : ℤ, (∀ t < K₀, u (z₀, t) m = 0) →
      ∀ V : LaurentSeries (LaurentPolynomial A),
        (∀ t, V.coeff t = Polynomial.toLaurent (u (z₀, t) m)) →
        O = HahnSeries.ofPowerSeries ℤ (LaurentPolynomial A)
          (PowerSeries.mk fun k => ∑ i ∈ Finset.range (k + 1),
            (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ i)) * V)
    (k : ℤ) :
    let E : PowerSeries (LaurentPolynomial A) := PowerSeries.mk fun b =>
      ∑ i ∈ Finset.range (b + 1), (i.factorial : ℂ)⁻¹ • PowerSeries.coeff b ((-T) ^ i)
    Polynomial.toLaurent (out (z₀, k) m) =
      if s ∣ k - a then κ • (HahnSeries.ofPowerSeries ℤ _ E * O).coeff ((k-a)/s) else 0 := by
  intro E
  let K₀ := min 0 (B - a)
  have hu : ∀ t < K₀, u (z₀, t) m = 0 := by
    intro t ht
    obtain ⟨hneg, hlt⟩ := lt_min_iff.mp ht
    have hle : s * t ≤ t := by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right (show 1 ≤ s by omega) hneg.le
    exact (smul_eq_zero_iff_right hκ).mp ((hval t).symm.trans (hB (s * t + a) (by omega)))
  let V : LaurentSeries (LaurentPolynomial A) :=
    ⟨fun t => Polynomial.toLaurent (u (z₀, t) m), by
      refine Set.IsWF.isPWO (BddBelow.isWF ⟨K₀, ?_⟩)
      intro t ht
      change Polynomial.toLaurent (u (z₀, t) m) ≠ 0 at ht
      exact le_of_not_gt fun hlt => ht (by rw [hu t hlt, map_zero])⟩
  have hinv : HahnSeries.ofPowerSeries ℤ (LaurentPolynomial A) E * O = V := by
    rw [hO K₀ hu V (fun _ => rfl), ← mul_assoc, ← map_mul]
    unfold E
    rw [truncExp_mul_truncExp_neg T h0, map_one, one_mul]
  by_cases hd : s ∣ k - a
  · rw [if_pos hd, hinv]
    have hv := hval ((k - a) / s)
    rw [Int.mul_ediv_cancel' hd, sub_add_cancel] at hv
    rw [hv]
    have hsmul (p : Polynomial A) : Polynomial.toLaurent (κ • p) = κ • Polynomial.toLaurent p := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      change Polynomial.toLaurent (Polynomial.C (algebraMap ℂ A κ)) * _ = _
      rw [Polynomial.toLaurent_C]
      rfl
    exact hsmul _
  · rw [if_neg hd]
    have hz := fourierCoefficientReindex_eq_zero hRe (z₀, k) m (by
      intro l hl
      have heq := congrArg Prod.snd hl
      dsimp only at heq
      exact False.elim (hd ⟨l.2, by omega⟩))
    exact (congrArg Polynomial.toLaurent hz).trans (map_zero _)

end HodgeAtoms
