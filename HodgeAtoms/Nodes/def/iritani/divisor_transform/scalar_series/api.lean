module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
import all HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
import Mathlib.RingTheory.HahnSeries.PowerSeries
public import TauCeti.RingTheory.HahnSeries.Twist
public import Mathlib.Analysis.Complex.Basic

public noncomputable section

open scoped Classical BigOperators
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)

/-- The scalar twist series is the power-series embedding of `scalarDel e`. -/
theorem scalarDelSeries_eq (e : R0) :
    scalarDelSeries e = HahnSeries.ofPowerSeries ℤ R0 (scalarDel e) := by
  rfl

/-- The scalar unit series is the power-series embedding of `scalarU e`. -/
theorem scalarUSeries_eq (e : R0) :
    scalarUSeries e = HahnSeries.ofPowerSeries ℤ R0 (scalarU e) := by
  rfl

open HahnSeries in
/-- Changing the sign of the expansion variable transports both factors of the QRR product. -/
theorem qrrLineRescale_mul {B : Type*} [Ring B] [Algebra ℂ B]
    (ι : R0 →+* LaurentPolynomial B) (a : ℤ) (ha : a ≠ 0) (e : R0)
    (f : LaurentSeries (LaurentPolynomial B)) (r : ℤ) :
    let A := PowerSeries.rescale (a : R0) (scalarDelExponent e)
    let F := ofPowerSeries ℤ (LaurentPolynomial B)
      (PowerSeries.map ι (PowerSeries.subst A (PowerSeries.exp R0)))
    ∃ g : LaurentSeries (LaurentPolynomial B),
      (∀ j : ℤ, g.coeff j = (a : ℂ) ^ (j-r) • f.coeff j) ∧
      (∀ j : ℤ, (F*g).coeff j = (a : ℂ) ^ (j-r) • ((scalarDelSeries e).map ι * f).coeff j) := by
  intro A F
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  let χ : Multiplicative ℤ →* ℂ :=
    { toFun := fun m => (a : ℂ) ^ m.toAdd
      map_one' := zpow_zero _
      map_mul' := fun _ _ => zpow_add₀ hn _ _ }
  have hs : PowerSeries.HasSubst (scalarDelExponent e) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, scalarDelExponent_coeff, if_pos rfl])
  have he : F = twist χ ((scalarDelSeries e).map ι) := by
    unfold F A
    rw [← PowerSeries.rescale_subst hs,scalarDelSeries_eq,scalarDel]
    apply HahnSeries.ext
    funext j
    rw [coeff_twist,map_coeff]
    by_cases hj : 0 ≤ j
    · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      change _ = (a : ℂ) ^ (k : ℤ) • _
      rw [ofPowerSeries_apply_coeff,ofPowerSeries_apply_coeff,PowerSeries.coeff_map,
        PowerSeries.coeff_rescale,map_mul,map_pow,map_intCast,zpow_natCast,Algebra.smul_def,
        map_pow,map_intCast]
    · rw [ofPowerSeries_apply,ofPowerSeries_apply,embDomain_notin_image_support,
        embDomain_notin_image_support,map_zero,smul_zero] <;>
        (rintro ⟨n,_,hnj⟩; change (n : ℤ) = j at hnj; omega)
  have hc (x : LaurentSeries (LaurentPolynomial B)) (j : ℤ) :
      ((a : ℂ) ^ (-r) • twist χ x).coeff j = (a : ℂ) ^ (j-r) • x.coeff j := by
    rw [coeff_smul,coeff_twist,smul_smul]
    change ((a : ℂ) ^ (-r) * (a : ℂ) ^ j) • _ = _
    rw [← zpow_add₀ hn, show -r+j = j-r by omega]
  refine ⟨_,hc f,fun j => ?_⟩
  rw [he,mul_smul_comm,← map_mul,hc]
end HodgeAtoms
