module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries

public section

namespace HodgeAtoms

/-- A Laurent series whose coefficients satisfy a first-order recursion with an invertible leading
coefficient is zero. -/
private theorem laurentSeries_eq_zero_of_recursion {R : Type*} [CommRing R] (lam : Rˣ) (c : ℤ → R)
    (h : LaurentSeries R) (hrec : ∀ m, (lam : R) * h.coeff (m + 1) + c m * h.coeff m = 0) :
    h = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ k < N, h.coeff k = 0 :=
    ⟨h.order, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk⟩
  have key : ∀ j : ℕ, ∀ k < N + j, h.coeff k = 0 := by
    intro j
    induction j with
    | zero => simpa using hN
    | succ j ih =>
      intro k hk
      rcases lt_or_eq_of_le (show k ≤ N + j by push_cast at hk; omega) with hk' | rfl
      · exact ih k hk'
      · have h₁ := hrec (N + j - 1)
        rw [ih (N + j - 1) (by omega), mul_zero, add_zero, sub_add_cancel] at h₁
        exact (Units.mul_right_eq_zero lam).mp h₁
  ext k
  exact key (k + 1 - N).toNat k (by omega)

/-- An additive map of Laurent series in `1 / λ` that is linear over the coefficients, does not
lower orders, satisfies a first-order recursion under multiplication by `λ`, and kills one series
with invertible leading coefficient, is zero. -/
@[blueprint "laurent_map_eq_zero_of_lambda_recursion"]
theorem laurentMap_eq_zero_of_lambda_recursion {R : Type*} [CommRing R] (lam : Rˣ) (c : ℤ → R)
    (Δ : LaurentSeries R →+ LaurentSeries R)
    (hlin : ∀ (a : R) f m, (Δ (HahnSeries.single 0 a * f)).coeff m = a * (Δ f).coeff m)
    (hfil : ∀ f n, (∀ k < n, f.coeff k = 0) → ∀ k < n, (Δ f).coeff k = 0)
    (hrec : ∀ f m, (Δ (HahnSeries.single (-1) 1 * f)).coeff m =
      (lam : R) * (Δ f).coeff (m + 1) + c m * (Δ f).coeff m)
    (f₀ : LaurentSeries R) (n₀ : ℤ) (hlow : ∀ k < n₀, f₀.coeff k = 0) (hu : IsUnit (f₀.coeff n₀))
    (h₀ : Δ f₀ = 0) (f : LaurentSeries R) : Δ f = 0 := by
  have hsingle (s : ℤ) (a : R) (g : LaurentSeries R) (k : ℤ) :
      (HahnSeries.single s a * g).coeff k = a * g.coeff (k - s) :=
    HahnSeries.coeff_single_mul
  have hmono : ∀ n : ℤ, Δ (HahnSeries.single n 1 * f₀) = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      rw [show (HahnSeries.single (0 : ℤ) (1 : R)) = 1 from rfl, one_mul, h₀]
    | succ n ih =>
      refine laurentSeries_eq_zero_of_recursion lam c _ fun m => ?_
      rw [← hrec, ← mul_assoc, HahnSeries.single_mul_single, one_mul,
        show (-1 + ((n : ℤ) + 1)) = n by ring, ih, HahnSeries.coeff_zero]
    | pred n ih =>
      ext m
      rw [show HahnSeries.single (-(n : ℤ) - 1) (1 : R) * f₀ =
          HahnSeries.single (-1) 1 * (HahnSeries.single (-(n : ℤ)) 1 * f₀) by
        rw [← mul_assoc, HahnSeries.single_mul_single, one_mul,
          show (-1 + -(n : ℤ)) = -(n : ℤ) - 1 by ring], hrec, ih]
      simp only [HahnSeries.coeff_zero, mul_zero, add_zero]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ k < N, f.coeff k = 0 :=
    ⟨f.order, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk⟩
  have happrox : ∀ j : ℕ, ∃ g, Δ g = 0 ∧ ∀ k < N + j, (f - g).coeff k = 0 := by
    intro j
    induction j with
    | zero => exact ⟨0, map_zero Δ, by simpa using hN⟩
    | succ j ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      obtain ⟨u, hu⟩ := hu
      refine ⟨g + HahnSeries.single 0 ((f - g).coeff (N + j) * ↑u⁻¹) *
        (HahnSeries.single (N + j - n₀) 1 * f₀), ?_, fun k hk => ?_⟩
      · rw [map_add, hg, zero_add]
        ext m
        rw [hlin, hmono, HahnSeries.coeff_zero, mul_zero]
      · rw [← sub_sub, HahnSeries.coeff_sub, hsingle, hsingle, sub_zero, one_mul]
        rcases lt_or_eq_of_le (show k ≤ N + j by push_cast at hk; omega) with hk' | rfl
        · rw [hg' k hk', hlow _ (by omega), mul_zero, sub_zero]
        · rw [show N + j - (N + j - n₀) = n₀ by ring, ← hu, mul_assoc, Units.inv_mul, mul_one,
            sub_self]
  ext m
  obtain ⟨g, hg, hg'⟩ := happrox (m + 1 - N).toNat
  have h := hfil (f - g) _ hg' m (by omega)
  rwa [map_sub, hg, sub_zero] at h

end HodgeAtoms
