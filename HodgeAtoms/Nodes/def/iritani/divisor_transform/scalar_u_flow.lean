module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_operator_scale
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_relation
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_series.api
import TauCeti.RingTheory.PowerSeries.Substitution

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)

/-- The coefficients of `scalarUSeries e` at negative indices vanish. -/
theorem scalarUSeries_coeff_eq_zero_of_neg (e : R0) {i : ℤ} (hi : i < 0) :
    (scalarUSeries e).coeff i = 0 := by
  rw [scalarUSeries_eq, PowerSeries.coeff_coe, if_pos hi]

/-- The constant coefficient of `scalarUSeries e` is one. -/
theorem scalarUSeries_coeff_zero (e : R0) :
    (scalarUSeries e).coeff 0 = 1 := by
  rw [scalarUSeries_eq, PowerSeries.coeff_coe, if_neg (by omega : ¬ ((0 : ℤ) < 0)),
    Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, scalarU_constantCoeff]

/-- If `d` vanishes at all indices at most `i`, then so does `scalarUSeries e * d`. -/
theorem mul_scalarUSeries_coeff_eq_zero_of_forall_le (e : R0) (d : LSer) (i : ℤ)
    (hd : ∀ j, j ≤ i → d.coeff j = 0) :
    ∀ s, s ≤ i → (scalarUSeries e * d).coeff s = 0 := by
  intro s hs
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  obtain ⟨hmem1, hmem2, hsum⟩ := Finset.mem_antidiagonal.mp hij
  have h1nonneg : 0 ≤ ij.1 := by
    by_contra hnot
    have hlt : ij.1 < 0 := lt_of_not_ge hnot
    have hz : (scalarUSeries e).coeff ij.1 = 0 :=
      scalarUSeries_coeff_eq_zero_of_neg e hlt
    have hne := (HahnSeries.mem_support (scalarUSeries e) ij.1).mp hmem1
    exact hne hz
  have h2le : ij.2 ≤ i := by
    have h2s : ij.2 ≤ s := by omega
    omega
  rw [hd ij.2 h2le, mul_zero]

/-- The exponential operator applied to `(1 - e/L) u` gives `u`. -/
theorem expY_scalarU_flow (e : R0) :
    expY e (HahnSeries.ofPowerSeries ℤ R0
        ((1 - PowerSeries.C e * PowerSeries.X) * scalarU e)) =
      scalarUSeries e := by
  rw [expY_ofPowerSeries, scalarUSeries_eq]
  have hinner : powFactor e *
      ((1 - PowerSeries.C e * PowerSeries.X) * scalarU e).subst
        (shiftSubst (H := H)) = scalarU e := by
    have hsubst : PowerSeries.HasSubst (shiftSubst (H := H)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (shiftSubst_constantCoeff (H := H))
    have hLin : (1 - PowerSeries.C e * PowerSeries.X : PowerSeries R0).subst
          (shiftSubst (H := H)) =
        1 - PowerSeries.C e * (shiftSubst (H := H)) := by
      rw [PowerSeries.subst_sub hsubst, PowerSeries.subst_one,
        PowerSeries.subst_mul hsubst, PowerSeries.subst_C,
        PowerSeries.subst_X hsubst]
      rfl
    have hmul : ((1 - PowerSeries.C e * PowerSeries.X) * scalarU e).subst
          (shiftSubst (H := H)) =
        (1 - PowerSeries.C e * (shiftSubst (H := H))) *
          (scalarU e).subst (shiftSubst (H := H)) := by
      rw [PowerSeries.subst_mul hsubst, hLin]
    rw [hmul]
    calc
      powFactor e * ((1 - PowerSeries.C e * (shiftSubst (H := H))) *
          (scalarU e).subst (shiftSubst (H := H)))
        = (scalarU e).subst (shiftSubst (H := H)) * powFactor e *
            (1 - PowerSeries.C e * (shiftSubst (H := H))) := by ring
      _ = scalarU e := scalarU_subst_relation e
  rw [hinner]

/-- Multiplication by `L` sends the flow input `(1 - e/L) u` to `L u - e u`. -/
theorem mulL_scalarU_factor (e : R0) :
    mulL (HahnSeries.ofPowerSeries ℤ R0
        ((1 - PowerSeries.C e * PowerSeries.X) * scalarU e)) =
      mulL (scalarUSeries e) - e • scalarUSeries e := by
  have hmulL_eq : ∀ f : LSer,
      mulL f = HahnSeries.single (-1 : ℤ) (1 : R0) * f := by
    intro f
    apply HahnSeries.ext
    funext p
    rw [mulL_coeff, HahnSeries.coeff_single_mul]
    have hsub : p - (-1 : ℤ) = p + 1 := by ring
    rw [hsub]
    simp
  have hh : HahnSeries.ofPowerSeries ℤ R0
      ((1 - PowerSeries.C e * PowerSeries.X) * scalarU e) =
      scalarUSeries e - HahnSeries.single (1 : ℤ) e * scalarUSeries e := by
    rw [scalarUSeries_eq, map_mul]
    congr 1
    rw [map_sub, map_one, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X, HahnSeries.C_apply,
      HahnSeries.single_mul_single]
    simp only [zero_add, mul_one]
    ring
  rw [hmulL_eq, hmulL_eq, hh]
  have hsingle : HahnSeries.single (-1 : ℤ) (1 : R0) *
        HahnSeries.single (1 : ℤ) e = HahnSeries.single (0 : ℤ) e := by
    rw [HahnSeries.single_mul_single]
    simp
  calc
    HahnSeries.single (-1 : ℤ) (1 : R0) *
        (scalarUSeries e - HahnSeries.single (1 : ℤ) e * scalarUSeries e)
      = HahnSeries.single (-1 : ℤ) (1 : R0) * scalarUSeries e -
          (HahnSeries.single (-1 : ℤ) (1 : R0) *
            HahnSeries.single (1 : ℤ) e) * scalarUSeries e := by ring
    _ = HahnSeries.single (-1 : ℤ) (1 : R0) * scalarUSeries e -
          HahnSeries.single (0 : ℤ) e * scalarUSeries e := by rw [hsingle]
    _ = HahnSeries.single (-1 : ℤ) (1 : R0) * scalarUSeries e -
          e • scalarUSeries e := by
          rw [HahnSeries.single_zero_mul_eq_smul]

end HodgeAtoms
