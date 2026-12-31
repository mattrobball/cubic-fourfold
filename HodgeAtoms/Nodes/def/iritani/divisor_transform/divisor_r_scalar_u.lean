module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_u_flow
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_operator_basic
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)
local notation "zR" => (LaurentPolynomial.T (1 : ℤ) : R0)

/-- Evaluating `R` at the scalar unit `u = Del_0 / Del_e` gives `1`. -/
theorem divisorR_scalarUSeries_eq_one (e : R0) :
    divisorR e (scalarUSeries e) = 1 := by
  let u : LSer := scalarUSeries e
  let h : LSer := HahnSeries.ofPowerSeries ℤ R0
    ((1 - PowerSeries.C e * PowerSeries.X) * scalarU e)
  have hflow : expY e h = u := expY_scalarU_flow e
  have hmulL_h : mulL h + e • u = mulL u := by
    dsimp [h, u]
    rw [mulL_scalarU_factor]
    exact sub_add_cancel _ _
  have hRmu : mulL (divisorR e u) = divisorR e (mulL h) := by
    rw [show u = expY e h from hflow.symm]
    exact (divisorR_mulL e h).symm
  have hReu : e • divisorR e u = divisorR e (e • u) :=
    (divisorR_smul e e u).symm
  have hEq : mulL (divisorR e u) + e • divisorR e u =
      divisorOperator e (divisorR e u) := by
    calc
      mulL (divisorR e u) + e • divisorR e u
        = divisorR e (mulL h) + divisorR e (e • u) := by rw [hRmu, hReu]
      _ = divisorR e (mulL h + e • u) := (divisorR_add e _ _).symm
      _ = divisorR e (mulL u) := by rw [hmulL_h]
      _ = divisorOperator e (divisorR e u) :=
            divisorR_mulL_eq_divisorOperator e u
  have hcoeff : ∀ p : ℤ,
      ((p : ℤ) : R0) * zR * (divisorR e u).coeff p = 0 := by
    intro p
    have hpc := congrArg (fun f : LSer => f.coeff p) hEq
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul,
      mulL_coeff, divisorOperator_coeff] at hpc
    have hB : e * (divisorR e u).coeff p =
        (e - (p : R0) * zR) * (divisorR e u).coeff p :=
      add_left_cancel hpc
    have hneg : -((p : R0) * zR) * (divisorR e u).coeff p = 0 := by
      calc
        -((p : R0) * zR) * (divisorR e u).coeff p
          = ((e - (p : R0) * zR) - e) * (divisorR e u).coeff p := by ring
        _ = (e - (p : R0) * zR) * (divisorR e u).coeff p -
              e * (divisorR e u).coeff p := by ring
        _ = 0 := sub_eq_zero.mpr hB.symm
    calc
      ((p : ℤ) : R0) * zR * (divisorR e u).coeff p
        = - (-(((p : ℤ) : R0) * zR * (divisorR e u).coeff p)) := by ring
      _ = - (-(((p : ℤ) : R0) * zR) * (divisorR e u).coeff p) := by ring
      _ = 0 := by rw [hneg, neg_zero]
  have hw0 : (divisorR e u).coeff 0 = 1 := by
    have hzero : ∀ m, 0 < m → ((pPow e m u).coeff (0 + (m : ℤ))) = 0 := by
      intro m hm
      apply pPow_coeff_eq_zero_of_lt e m u 0
      · intro j hj
        exact scalarUSeries_coeff_eq_zero_of_neg e hj
      · have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
        omega
    rw [divisorR_coeff, divisorRCoeff_eq_sum_of_bound e u 0 0 hzero]
    simp [u, scalarUSeries_coeff_zero]
  apply HahnSeries.ext
  funext p
  by_cases hp : p = 0
  · subst p
    rw [hw0]
    simp
  · have hwp : (divisorR e u).coeff p = 0 := by
      have hpz := hcoeff p
      have hpQ : (p : ℚ) ≠ 0 := by
        intro hq
        apply hp
        exact_mod_cast hq
      have hpR : ((p : ℤ) : R0) = algebraMap ℚ R0 (p : ℚ) := by
        simpa using (IsScalarTower.algebraMap_apply ℤ ℚ R0 p).symm
      have hqinv : algebraMap ℚ R0 ((p : ℚ)⁻¹) *
          algebraMap ℚ R0 (p : ℚ) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hpQ, map_one]
      have hzinv : LaurentPolynomial.T (-1 : ℤ) * zR = 1 := by
        rw [show zR = (LaurentPolynomial.T (1 : ℤ) : R0) from rfl,
          ← LaurentPolynomial.T_add]
        norm_num
      have hinv : (algebraMap ℚ R0 ((p : ℚ)⁻¹) *
            LaurentPolynomial.T (-1 : ℤ)) * (((p : ℤ) : R0) * zR) = 1 := by
        calc
          (algebraMap ℚ R0 ((p : ℚ)⁻¹) * LaurentPolynomial.T (-1 : ℤ)) *
              (((p : ℤ) : R0) * zR)
            = (algebraMap ℚ R0 ((p : ℚ)⁻¹) * algebraMap ℚ R0 (p : ℚ)) *
                (LaurentPolynomial.T (-1 : ℤ) * zR) := by rw [hpR]; ring
          _ = 1 := by rw [hqinv, hzinv, mul_one]
      calc
        (divisorR e u).coeff p
          = 1 * (divisorR e u).coeff p := by rw [one_mul]
        _ = ((algebraMap ℚ R0 ((p : ℚ)⁻¹) * LaurentPolynomial.T (-1 : ℤ)) *
              (((p : ℤ) : R0) * zR)) * (divisorR e u).coeff p := by rw [hinv]
        _ = (algebraMap ℚ R0 ((p : ℚ)⁻¹) * LaurentPolynomial.T (-1 : ℤ)) *
              (((p : ℤ) : R0) * zR * (divisorR e u).coeff p) := by ring
        _ = 0 := by rw [hpz, mul_zero]
    rw [hwp]
    simp [hp]

end HodgeAtoms
