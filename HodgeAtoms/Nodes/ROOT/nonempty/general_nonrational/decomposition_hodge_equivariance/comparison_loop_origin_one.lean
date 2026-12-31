module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- If the origin coefficient of a matrix of super Novikov series is a basis expansion with the
identity as its constant `(0,0)`-matrix, then applying the origin projection entrywise gives the
identity matrix. -/
theorem comparisonLoop_origin_one
    {K D H : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D] [Ring H] [Algebra ℂ H]
    (p : K → ZMod 2) (e : D →+ ℝ) (b : Module.Basis K ℂ H)
    (A : Matrix K K 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)))
    (h : ∀ i j (k z : ℤ),
      ((((A i j).coeff 0).coeff 0).coeff k).coeff z =
        if 0 ≤ z then
          b.repr (((if k = 0 then Polynomial.C (b j) else 0 : Polynomial H)).coeff z.toNat) i
        else 0) :
    let origin (a : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) :
        𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    A.map origin = 1 := by
  classical
  intro origin
  have hkey (i j : K) (k z : ℤ) :
      ((((A i j).coeff 0).coeff 0).coeff k).coeff z =
        if k = 0 ∧ z = 0 then (if i = j then (1 : ℂ) else 0) else 0 := by
    rw [h i j k z]
    by_cases hz : 0 ≤ z
    · rw [ite_eq_left hz]
      by_cases hk : k = 0
      · rw [ite_eq_left hk, Polynomial.coeff_C]
        by_cases hz0 : z = 0
        · subst hz0
          rw [Int.toNat_zero, ite_eq_left rfl]
          rw [Module.Basis.repr_self_apply]
          by_cases hij : i = j
          · simp [hk, hij]
          · simp [hk, hij, Ne.symm hij]
        · have hzn : z.toNat ≠ 0 := by
            intro hzero
            exact hz0 (le_antisymm (Int.toNat_eq_zero.mp hzero) hz)
          rw [ite_eq_right hzn, map_zero]
          simp [hk, hz0]
      · rw [ite_eq_right hk, Polynomial.coeff_zero, map_zero]
        simp [hk]
    · rw [ite_eq_right hz]
      have hz0 : z ≠ 0 := by
        intro hzero
        subst hzero
        exact hz (le_refl 0)
      simp [hz0]
  have hentry (i j : K) :
      ((A i j).coeff 0).coeff 0 =
        if i = j then (1 : LaurentSeries (LaurentPolynomial ℂ)) else 0 := by
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    rw [hkey i j k z]
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      rw [HahnSeries.coeff_one]
      by_cases hk : k = 0
      · subst hk
        rw [ite_eq_left rfl, LaurentPolynomial.coeff_one]
        by_cases hz : z = 0
        · subst hz
          simp
        · simp [hz]
      · rw [ite_eq_right hk]
        simp [hk]
    · simp [hij]
  have horig (i j : K) :
      origin (A i j) =
        (if i = j then (1 : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) else 0) := by
    show TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
          (((A i j).coeff 0).coeff 0)) =
      (if i = j then (1 : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) else 0)
    rw [hentry i j]
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      rw [map_one, TauCeti.NovikovSeries.single_zero_one]
    · simp only [ite_eq_right hij]
      rw [map_zero, TauCeti.NovikovSeries.single_zero]
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.one_apply]
  exact horig i j

end HodgeAtoms
