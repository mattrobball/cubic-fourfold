module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Localization.Defs

public noncomputable section

open Polynomial

namespace HodgeAtoms

universe u

/-- Over any field `K`, the localization of `K[X]` away from `X` carries a unit mapping to `X`
and admits compatible maps to `K` (evaluation at `1`) and to `RatFunc K`, the latter injective. -/
theorem exists_ratFunc_unit_specialization (K : Type u) [Field K] :
    ∃ (R : CommRingCat.{u}) (i : K →+* R) (u : Rˣ) (s : R →+* K) (g : R →+* RatFunc K),
      s.comp i = RingHom.id K ∧ g.comp i = RatFunc.C ∧ s u = 1 ∧ g u = RatFunc.X ∧
        Function.Injective g := by
  let S : Type u := Localization.Away (Polynomial.X : Polynomial K)
  let X : Polynomial K := Polynomial.X
  have hE : ∀ y : Submonoid.powers X,
      IsUnit ((Polynomial.evalRingHom (1 : K)) (y : Polynomial K)) := by
    intro y
    obtain ⟨n, hn⟩ := y.property
    rw [← hn, map_pow]
    have hX : (Polynomial.evalRingHom (1 : K)) X = 1 := by
      dsimp only [X]
      simp
    rw [hX, one_pow]
    exact isUnit_one
  have hR : ∀ y : Submonoid.powers X,
      IsUnit ((algebraMap (Polynomial K) (RatFunc K)) (y : Polynomial K)) := by
    intro y
    obtain ⟨n, hn⟩ := y.property
    rw [← hn, map_pow]
    have hX : (algebraMap (Polynomial K) (RatFunc K)) X = RatFunc.X := by
      dsimp only [X]
      exact RatFunc.algebraMap_X
    rw [hX]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero n RatFunc.X_ne_zero)
  let s : S →+* K := IsLocalization.lift (S := S) (M := Submonoid.powers X)
    (g := Polynomial.evalRingHom (1 : K)) hE
  let g : S →+* RatFunc K := IsLocalization.lift (S := S) (M := Submonoid.powers X)
    (g := algebraMap (Polynomial K) (RatFunc K)) hR
  let yX : Submonoid.powers X := ⟨X, Submonoid.mem_powers X⟩
  let u : Sˣ := (IsLocalization.map_units S yX).unit
  let i : K →+* S := (algebraMap (Polynomial K) S).comp Polynomial.C
  have hsi : s.comp i = RingHom.id K := by
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    dsimp only [s, i]
    rw [RingHom.comp_apply, IsLocalization.lift_eq (S := S) hE (Polynomial.C x)]
    simp
  have hgi : g.comp i = RatFunc.C := by
    ext x
    simp only [RingHom.comp_apply]
    dsimp only [g, i]
    rw [RingHom.comp_apply, IsLocalization.lift_eq (S := S) hR (Polynomial.C x)]
    exact RatFunc.algebraMap_C x
  have hu : (u : S) = algebraMap (Polynomial K) S X := by
    simp [u, yX]
  have hsu : s u = 1 := by
    rw [hu]
    dsimp only [s]
    rw [IsLocalization.lift_eq (S := S) hE X]
    dsimp only [X]
    simp
  have hgu : g u = RatFunc.X := by
    rw [hu]
    dsimp only [g]
    rw [IsLocalization.lift_eq (S := S) hR X]
    dsimp only [X]
    exact RatFunc.algebraMap_X
  have hg : Function.Injective g := by
    dsimp only [g]
    exact IsLocalization.lift_injective_of_injective (M := Submonoid.powers X) (S := S)
      (g := algebraMap (Polynomial K) (RatFunc K)) hR (RatFunc.algebraMap_injective K)
  refine ⟨CommRingCat.of S, i, u, s, g, hsi, hgi, hsu, hgu, hg⟩

end HodgeAtoms
