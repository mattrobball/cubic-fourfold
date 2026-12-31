module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.PowerSeries.Inverse

public section

namespace HodgeAtoms

/-- The indexed series of graded operators is a unit if its zeroth operator is the identity. -/
@[blueprint "direct_sum_series_is_unit"]
theorem directSum_series_isUnit_of_zero_eq_id
    {R : Type*} [CommRing R] (A : ℤ → Type*)
    [∀ d, AddCommGroup (A d)] [∀ d, Module R (A d)]
    (s : ∀ (i : ℕ) (d : ℤ), A d →ₗ[R] A (d - (i : ℤ)))
    (hzero : ∀ d, s 0 d =
      (by simp : d = d - ((0 : ℕ) : ℤ)) ▸ (LinearMap.id : A d →ₗ[R] A d)) :
    IsUnit (PowerSeries.mk (fun i => DirectSum.toModule R ℤ (DirectSum ℤ A) (fun d =>
      (DirectSum.lof R ℤ A (d - (i : ℤ))).comp (s i d)))) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [PowerSeries.constantCoeff_mk]
  suffices heq : DirectSum.toModule R ℤ (DirectSum ℤ A) (fun d =>
      (DirectSum.lof R ℤ A (d - ((0 : ℕ) : ℤ))).comp (s 0 d)) = 1 by
    rw [heq]
    exact isUnit_one
  apply DirectSum.linearMap_ext
  intro d
  apply LinearMap.ext
  intro x
  change DirectSum.toModule R ℤ (DirectSum ℤ A) (fun a =>
      (DirectSum.lof R ℤ A (a - ((0 : ℕ) : ℤ))).comp (s 0 a))
      (DirectSum.lof R ℤ A d x) = DirectSum.lof R ℤ A d x
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, hzero]
  have hcast {a b : ℤ} (h : a = b) (y : A a) :
      DirectSum.lof R ℤ A b
        ((h ▸ (LinearMap.id : A a →ₗ[R] A a) : A a →ₗ[R] A b) y) =
      DirectSum.lof R ℤ A a y := by
    cases h
    rfl
  exact hcast (by simp) x

end HodgeAtoms
