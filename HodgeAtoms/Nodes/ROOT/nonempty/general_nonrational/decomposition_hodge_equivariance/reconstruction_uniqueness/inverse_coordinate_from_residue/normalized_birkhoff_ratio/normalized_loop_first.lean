module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.normalized_euler_transport

public noncomputable section

open TauCeti
open scoped Classical BigOperators

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e


/-- Left normalization subtracts the entire Laurent origin from the first
inverse-loop coefficient. No differential equation on the matrix is required. -/
theorem normalized_loop_first
    {D K J : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    [Fintype J] [DecidableEq J]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d : D, d ≠ 0 → 0 < e d) :
    let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id
        (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
        ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    ∀ M0 : Matrix J J R,
      (∀ i j d m k, (d ≠ 0 ∨ m ≠ 0) → coef (M0 i j) d m k 0 = 0) →
      (∀ i j d m k z, 0 < z → coef (M0 i j) d m k z = 0) →
      (∀ i j k z, 0 < z → coef (Ring.inverse (M0.map origin) i j) 0 0 k z = 0) →
      (∀ i j k, coef (Ring.inverse (M0.map origin) i j) 0 0 k 0 =
        if i = j ∧ k = 0 then (1 : ℂ) else 0) →
      IsUnit (M0.map origin) →
      ∀ i j d m k, coef ((Ring.inverse (M0.map origin) * M0) i j) d m k (-1) =
        coef (M0 i j) d m k (-1) - coef (origin (M0 i j)) d m k (-1) := by
  intro R origin coef M0 hzero hM0neg hInvPos hInvZero hUnit
  obtain ⟨hOr0, ho_one, ho_add, ho_mul, ho_idem, hfo⟩ := origin_map_facts p e hp
  have hcoef_sub (a b : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (a - b) d m k z = coef a d m k z - coef b d m k z := by
    dsimp only [coef]
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub_apply]
  have hcoef_one : ∀ {J : Type} [Fintype J] [DecidableEq J] (i j : J) (d : D)
      (m : K →₀ ℕ) (k z : ℤ),
      coef ((1 : Matrix J J R) i j) d m k z =
        if i = j ∧ d = 0 ∧ m = 0 ∧ k = 0 ∧ z = 0 then (1 : ℂ) else 0 := by
    intro J _ _ i j d m k z
    by_cases hij : i = j
    · subst hij
      have h1 : (1 : Matrix J J R) i i = (1 : R) := by
        rw [Matrix.one_apply, ite_eq_left rfl]
      rw [h1]
      dsimp only [coef]
      by_cases hd : d = 0
      · subst hd
        rw [TauCeti.NovikovSeries.coeff_one, ite_eq_left rfl]
        by_cases hm : m = 0
        · subst hm
          rw [TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_left rfl,
            HahnSeries.coeff_one]
          by_cases hk : k = 0
          · subst hk
            rw [ite_eq_left rfl, LaurentPolynomial.coeff_one]
            by_cases hz : z = 0 <;> simp [hz]
          · simp [hk]
        · rw [TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_right hm]
          simp [hm]
      · rw [TauCeti.NovikovSeries.coeff_one, ite_eq_right hd]
        simp [hd]
    · have h0 : (1 : Matrix J J R) i j = 0 := by
        rw [Matrix.one_apply, ite_eq_right hij]
      rw [h0]
      have hR0 : coef (0 : R) d m k z = 0 := by
        dsimp only [coef]
        simp
      rw [hR0]
      simp [hij]
  let P : Matrix J J R := M0.map origin
  let V : Matrix J J R := Ring.inverse P
  have hPfixed : P.map origin = P := by
    refine Matrix.ext fun i j => ?_
    dsimp only [P]
    rw [Matrix.map_apply, Matrix.map_apply]
    exact ho_idem (M0 i j)
  have hVfixed : V.map origin = V := by
    have h := originMatrix_map_inverse (D := D) (J := J) (K := K)
      (A := LaurentSeries (LaurentPolynomial ℂ)) p e origin hOr0 ho_add ho_mul ho_one P hUnit
    rw [hPfixed] at h
    exact h
  have hVoff : ∀ i j d m k z, (d ≠ 0 ∨ m ≠ 0) → coef (V i j) d m k z = 0 := by
    intro i j d m k z hdm
    have he := congrArg (fun Z : Matrix J J R => Z i j) hVfixed
    rw [Matrix.map_apply] at he
    dsimp only [coef]
    rw [← he]
    exact hfo (V i j) d m k z hdm
  have hv (i j : J) (d : D) (m : K →₀ ℕ) (k z : ℤ) (hz : 0 ≤ z) :
      coef ((V - 1) i j) d m k z = 0 := by
    rw [Matrix.sub_apply, hcoef_sub, hcoef_one]
    by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl,rfl⟩ := hdm
      rcases hz.eq_or_lt with h | h
      · subst z
        rw [hInvZero]
        simp
      rw [hInvPos _ _ _ _ h]
      simp [ne_of_gt h]
    · rw [hVoff _ _ _ _ _ _ (not_and_or.mp hdm), ite_eq_right (by
        rintro ⟨-,hd,hm,-⟩; exact hdm ⟨hd,hm⟩), sub_zero]
  have hn (i j : J) (d : D) (m : K →₀ ℕ) (k z : ℤ) (hz : 0 ≤ z) :
      coef ((M0 - P) i j) d m k z = 0 := by
    rw [Matrix.sub_apply, hcoef_sub]
    change _ - coef (origin (M0 i j)) d m k z = 0
    by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl,rfl⟩ := hdm
      simp [origin, coef]
    · have h := not_and_or.mp hdm
      have hh : coef (origin (M0 i j)) d m k z = 0 := hfo _ d m k z h
      rw [hh, sub_zero]
      rcases hz.eq_or_lt with he | he
      · subst z; exact hzero _ _ _ _ _ h
      exact hM0neg _ _ _ _ _ _ he
  intro i j d m k
  have hprod := loopSupport_matrix_mul (V := J) (Γ := K) (M := D) p e
    (P := fun z => z ≤ -1) (Q := fun z => z ≤ -1) (R := fun z => z ≤ -2)
    (fun a b ha hb => by omega) (V - 1) (M0 - P)
    (fun i j d n a z hz => hv i j d n a z (by omega))
    (fun i j d n a z hz => hn i j d n a z (by omega))
    i j d m k (-1) (by decide)
  have hinv : V * P = 1 := Ring.inverse_mul_cancel P hUnit
  change coef (((V - 1) * (M0 - P)) i j) d m k (-1) = 0 at hprod
  rw [sub_mul, one_mul, mul_sub, hinv, Matrix.sub_apply, hcoef_sub, Matrix.sub_apply,
    hcoef_sub, Matrix.sub_apply, hcoef_sub, hcoef_one, ite_eq_right (by
      rintro ⟨-, -, -, -, he⟩; omega), sub_zero, sub_eq_zero] at hprod
  exact hprod
end HodgeAtoms
