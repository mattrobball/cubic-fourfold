module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Inverse
import HodgeAtoms.Nodes.change.direct_sum_component_total_shift

public section

namespace HodgeAtoms

/-- A homogeneous map commuting with the coefficients of a graded series also commutes
with the corresponding components of its inverse. -/
@[blueprint "direct_sum_inverse_series_component_commute"]
theorem directSum_inverseSeries_component_commute
    {R : Type*} [CommRing R] (A : ℤ → Type*)
    [∀ d, AddCommGroup (A d)] [∀ d, Module R (A d)]
    (s : ∀ (i : ℕ) (d : ℤ), A d →ₗ[R] A (d - (i : ℤ)))
    (k : ℤ) (f : ∀ d, A d →ₗ[R] A (d - k))
    (u : (PowerSeries (Module.End R (DirectSum ℤ A)))ˣ)
    (hu : (u : PowerSeries (Module.End R (DirectSum ℤ A))) =
      PowerSeries.mk (fun i => DirectSum.toModule R ℤ _ (fun d =>
        (DirectSum.lof R ℤ A (d - (i : ℤ))).comp (s i d))))
    (hcommute : ∀ (i : ℕ) (d : ℤ) (x : A d),
      cast (congrArg A (by omega : d - (i : ℤ) - k = d - k - (i : ℤ)))
        (f (d - (i : ℤ)) (s i d x)) = s i (d - k) (f d x))
    (m : ℤ) (j : ℕ) (γ : A m) :
    let c (d : ℤ) := (DirectSum.component R ℤ A (d - (j : ℤ))).comp
      ((PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End R (DirectSum ℤ A)))).comp
        (DirectSum.lof R ℤ A d))
    cast (congrArg A (by omega : m - (j : ℤ) - k = m - k - (j : ℤ)))
      (f (m - (j : ℤ)) (c m γ)) = c (m - k) (f m γ) := by
  classical
  intro c
  let M := DirectSum ℤ A
  let S : ℕ → Module.End R M := fun i =>
    DirectSum.toModule R ℤ M (fun d =>
      (DirectSum.lof R ℤ A (d - (i : ℤ))).comp (s i d))
  let C : Module.End R M := DirectSum.toModule R ℤ M (fun d =>
    (DirectSum.lof R ℤ A (d - k)).comp (f d))
  let series : PowerSeries (Module.End R M) := PowerSeries.mk S
  have hSlof (i : ℕ) (d : ℤ) (x : A d) :
      S i (DirectSum.lof R ℤ A d x) =
        DirectSum.lof R ℤ A (d - (i : ℤ)) (s i d x) :=
    DirectSum.toModule_lof (R := R) (N := M)
      (φ := fun a => (DirectSum.lof R ℤ A (a - (i : ℤ))).comp (s i a)) d x
  have hClof (d : ℤ) (x : A d) :
      C (DirectSum.lof R ℤ A d x) =
        DirectSum.lof R ℤ A (d - k) (f d x) :=
    DirectSum.toModule_lof (R := R) (N := M)
      (φ := fun a => (DirectSum.lof R ℤ A (a - k)).comp (f a)) d x
  have hCS (i : ℕ) : Commute C (S i) := by
    show C * S i = S i * C
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro x
    change C (S i (DirectSum.lof R ℤ A d x)) =
      S i (C (DirectSum.lof R ℤ A d x))
    simp only [hSlof, hClof]
    have hlof {a b : ℤ} (h : a = b) (z : A a) :
        DirectSum.lof R ℤ A a z =
          DirectSum.lof R ℤ A b (cast (congrArg A h) z) := by cases h; rfl
    exact (hlof (by omega : d - (i : ℤ) - k = d - k - (i : ℤ)) _).trans
      (congrArg (DirectSum.lof R ℤ A (d - k - (i : ℤ)))
        (hcommute i d x))
  have hCseries : Commute (PowerSeries.C C) (u : PowerSeries (Module.End R M)) := by
    rw [hu]
    show PowerSeries.C C * series = series * PowerSeries.C C
    apply PowerSeries.ext
    intro i
    simpa only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
      series, PowerSeries.coeff_mk] using (hCS i).eq
  have hCinv := hCseries.units_inv_right
  have hCcoeff : C * PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End R M)) =
      PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End R M)) * C := by
    simpa only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C] using
      congrArg (PowerSeries.coeff j) hCinv.eq
  dsimp only [c, LinearMap.comp_apply]
  have hcomp := directSum_component_totalShift A k (m - (j : ℤ)) f
  have hpoint := congrArg (fun f : Module.End R M =>
      DirectSum.component R ℤ A (m - (j : ℤ) - k)
        (f (DirectSum.lof R ℤ A m γ))) hCcoeff
  change DirectSum.component R ℤ A (m - (j : ℤ) - k)
      (C ((PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End R M)))
        (DirectSum.lof R ℤ A m γ))) = _ at hpoint
  have hpoint' := (LinearMap.congr_fun hcomp
    ((PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End R M)))
      (DirectSum.lof R ℤ A m γ))).symm.trans hpoint
  have hcastComponent {a b : ℤ} (h : a = b) (z : M) :
      cast (congrArg A h) (DirectSum.component R ℤ A a z) =
        DirectSum.component R ℤ A b z := by cases h; rfl
  have h := congrArg (cast (congrArg A
    (by omega : m - (j : ℤ) - k = m - k - (j : ℤ)))) hpoint'
  simp only [mul_apply_eq_comp, LinearMap.comp_apply, hClof] at h
  exact h.trans (hcastComponent
    (by omega : m - (j : ℤ) - k = m - k - (j : ℤ)) _)

end HodgeAtoms
