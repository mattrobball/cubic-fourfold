module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.recursion_unique
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- Let `E` be an additive map of Laurent series in `1 / λ`, linear over the coefficients, not
lowering orders, with `E (λ f)_m = l E(f)_(m+1) + (m α + β) E(f)_m`. Let `τ` be a translation:
`τ (λ f) = (λ - z) τ f`, with `z = d α`, and `μ` a series of order at least `d`. If the
coefficients of `E (μ τ f)` are those of `E f` moved by `d` for one series `f₀` with invertible
leading coefficient, then the same holds for every `f`. -/
@[blueprint "laurent_map_unit_shift_of_one"]
theorem laurentMap_unitShift_of_one {R : Type*} [CommRing R] (l : Rˣ) (α β z : R) (d : ℤ)
    (hz : (d : R) * α = z) (E τ : LaurentSeries R →+ LaurentSeries R) (μ : LaurentSeries R)
    (hE : ∀ (a : R) f m, (E (HahnSeries.single 0 a * f)).coeff m = a * (E f).coeff m)
    (hEfil : ∀ f n, (∀ k < n, f.coeff k = 0) → ∀ k < n, (E f).coeff k = 0)
    (hErec : ∀ f m, (E (HahnSeries.single (-1) 1 * f)).coeff m =
      (l : R) * (E f).coeff (m + 1) + ((m : R) * α + β) * (E f).coeff m)
    (hτ : ∀ (a : R) f, τ (HahnSeries.single 0 a * f) = HahnSeries.single 0 a * τ f)
    (hτfil : ∀ f n, (∀ k < n, f.coeff k = 0) → ∀ k < n, (τ f).coeff k = 0)
    (hτrec : ∀ f, τ (HahnSeries.single (-1) 1 * f) =
      HahnSeries.single (-1) 1 * τ f - HahnSeries.single 0 z * τ f)
    (hμ : ∀ k < d, μ.coeff k = 0)
    (f₀ : LaurentSeries R) (n₀ : ℤ) (hlow : ∀ k < n₀, f₀.coeff k = 0) (hu : IsUnit (f₀.coeff n₀))
    (h₀ : ∀ m, (E (μ * τ f₀)).coeff (m + d) = (E f₀).coeff m) (f : LaurentSeries R) (m : ℤ) :
    (E (μ * τ f)).coeff (m + d) = (E f).coeff m := by
  let Δ : LaurentSeries R →+ LaurentSeries R :=
    (AddMonoidHom.mulLeft (HahnSeries.single (-d) 1)).comp
      (E.comp ((AddMonoidHom.mulLeft μ).comp τ)) - E
  have hΔ (g : LaurentSeries R) (k : ℤ) :
      (Δ g).coeff k = (E (μ * τ g)).coeff (k + d) - (E g).coeff k := by
    change (HahnSeries.single (-d) 1 * E (μ * τ g) - E g).coeff k = _
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  have hEsub (g g' : LaurentSeries R) (k : ℤ) :
      (E (g - g')).coeff k = (E g).coeff k - (E g').coeff k := by
    rw [map_sub, HahnSeries.coeff_sub]
  have hmul : ∀ (g : LaurentSeries R) (n : ℤ), (∀ k < n, g.coeff k = 0) →
      ∀ k < n + d, (μ * g).coeff k = 0 := by
    intro g n hg k hk
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := (Finset.mem_antidiagonal.mp hp).2.2
    rcases lt_or_ge p.1 d with h | h
    · rw [hμ _ h, zero_mul]
    · rw [hg p.2 (by omega), mul_zero]
  have key := laurentMap_eq_zero_of_lambda_recursion l (fun m => (m : R) * α + β) Δ
    (fun a g k => by
      rw [hΔ, hΔ, hτ, mul_left_comm, hE, hE, mul_sub])
    (fun g n hg k hk => by
      rw [hΔ, hEfil g n hg k hk, hEfil _ (n + d) (hmul _ n (hτfil g n hg)) _ (by omega), sub_zero])
    (fun g k => by
      rw [hΔ, hΔ, hΔ, hτrec, mul_sub, mul_left_comm, mul_left_comm μ (HahnSeries.single 0 z),
        hEsub, hErec, hE, hErec, show k + d + 1 = k + 1 + d by ring]
      push_cast
      linear_combination (-(E (μ * τ g)).coeff (k + d)) * hz.symm)
    f₀ n₀ hlow hu (by
      ext k
      rw [hΔ, h₀, sub_self, HahnSeries.coeff_zero]) f
  have h := congrArg (fun s => s.coeff m) key
  rw [hΔ, HahnSeries.coeff_zero] at h
  exact sub_eq_zero.mp h

end HodgeAtoms
