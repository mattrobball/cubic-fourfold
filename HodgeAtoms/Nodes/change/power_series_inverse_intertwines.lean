module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Inverse
public section
namespace HodgeAtoms
/-- Coefficientwise intertwining of unit series is preserved by inversion.
The proof follows Mathlib's recursive coefficient formula for `invOfUnit`. -/
@[blueprint "power_series_inverse_intertwines"]
theorem powerSeries_inverse_intertwines
    {R M N : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    (s : (PowerSeries (Module.End R M))ˣ)
    (t : (PowerSeries (Module.End R N))ˣ)
    (f : M →ₗ[R] N)
    (h : ∀ i, f.comp (PowerSeries.coeff i (s : PowerSeries (Module.End R M))) =
      (PowerSeries.coeff i (t : PowerSeries (Module.End R N))).comp f)
    (n : ℕ) :
    f.comp (PowerSeries.coeff n (↑s⁻¹ : PowerSeries (Module.End R M))) =
      (PowerSeries.coeff n (↑t⁻¹ : PowerSeries (Module.End R N))).comp f := by
  let s₀ := (PowerSeries.isUnit_iff_constantCoeff.mp s.isUnit).unit
  let t₀ := (PowerSeries.isUnit_iff_constantCoeff.mp t.isUnit).unit
  have hs : PowerSeries.constantCoeff (s : PowerSeries (Module.End R M)) = ↑s₀ :=
    (PowerSeries.isUnit_iff_constantCoeff.mp s.isUnit).unit_spec.symm
  have ht : PowerSeries.constantCoeff (t : PowerSeries (Module.End R N)) = ↑t₀ :=
    (PowerSeries.isUnit_iff_constantCoeff.mp t.isUnit).unit_spec.symm
  have hzero (x : M) :
      f ((s₀ : Module.End R M) x) = (t₀ : Module.End R N) (f x) := by
    have h0 := h 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hs, ht] at h0
    exact LinearMap.congr_fun h0 x
  have hzeroInv (x : M) :
      f ((↑s₀⁻¹ : Module.End R M) x) = (↑t₀⁻¹ : Module.End R N) (f x) := by
    have heq := congrArg (fun y => (↑t₀⁻¹ : Module.End R N) y)
      (hzero ((↑s₀⁻¹ : Module.End R M) x))
    simpa only [← mul_apply_eq_comp, Units.mul_inv, Units.inv_mul, one_apply_eq_self] using heq.symm
  have hsInv : (↑s⁻¹ : PowerSeries (Module.End R M)) =
      PowerSeries.invOfUnit (↑s) s₀ := by
    calc
      (↑s⁻¹ : PowerSeries (Module.End R M)) =
          ↑s⁻¹ * (↑s * PowerSeries.invOfUnit (↑s) s₀) := by
        rw [PowerSeries.mul_invOfUnit _ _ hs, mul_one]
      _ = PowerSeries.invOfUnit (↑s) s₀ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have htInv : (↑t⁻¹ : PowerSeries (Module.End R N)) =
      PowerSeries.invOfUnit (↑t) t₀ := by
    calc
      (↑t⁻¹ : PowerSeries (Module.End R N)) =
          ↑t⁻¹ * (↑t * PowerSeries.invOfUnit (↑t) t₀) := by
        rw [PowerSeries.mul_invOfUnit _ _ ht, mul_one]
      _ = PowerSeries.invOfUnit (↑t) t₀ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [hsInv, htInv]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [PowerSeries.coeff_invOfUnit, PowerSeries.coeff_invOfUnit]
    by_cases hn : n = 0
    · apply LinearMap.ext
      intro x
      simp only [hn, ite_true, LinearMap.comp_apply]
      exact hzeroInv x
    · apply LinearMap.ext
      intro x
      simp only [hn, ite_false, neg_mul, LinearMap.comp_apply, LinearMap.neg_apply,
        map_neg, mul_apply_eq_comp, hzeroInv]
      apply congrArg Neg.neg
      apply congrArg (↑t₀⁻¹ : Module.End R N)
      simp only [LinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hp' : p.2 < n
      · simp only [hp', ite_true, mul_apply_eq_comp]
        exact (LinearMap.congr_fun (h p.1) _).trans
          (congrArg (fun y : N => (PowerSeries.coeff p.1
            (↑t : PowerSeries (Module.End R N))) y)
            (LinearMap.congr_fun (ih p.2 hp') x))
      · simp [hp']
end HodgeAtoms
