module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.normal_factor_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.integrand_center_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Center unit shift: moving the integration variable by one step `z` at the
center weights (`1` at `none`, `-1` at every `some i`, weight sum `1 - r`)
multiplies the integrand by the elementary factor
`∏ i, (1 - (ε i + z) x)`, `x` the inverse Laurent variable, and shifts the
coefficient index by `2 * (r - 1)` at the cost of the prefactor
`(1 - r) ^ (1 - r)`. -/
@[blueprint "weighted_stationary_gaussian_center_unit_shift"]
theorem weightedStationaryGaussianSeries_centerUnitShift {R : Type*} [CommRing R]
    [Algebra ℚ R] (r : ℕ) (hr : 2 ≤ r) (z : Rˣ) (ε : Fin r → R)
    (f : LaurentSeries R) (n : ℤ) :
    (weightedStationaryGaussianSeries (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R)))
        (by
          simp [Fintype.sum_option]
          have hrQ : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
          linarith)
        z
        (HahnSeries.single (1 - (r : ℤ)) 1 *
          (∏ i, (1 - HahnSeries.C (ε i + (z : R)) * HahnSeries.single 1 1)) *
          f)).coeff n =
      algebraMap ℚ R ((1 - (r : ℚ)) ^ (1 - (r : ℤ))) *
        (weightedStationaryGaussianSeries (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
          (fun i : Option (Fin r) => i.elim 0 ε)
          (by
            simp [Fintype.sum_option]
            have hrQ : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
            linarith)
          z f).coeff (n + 2 * ((r : ℤ) - 1)) := by
  classical
  have hcsum : (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) =
      1 - (r : ℚ) := by
    simp [Fintype.sum_option]
    ring
  have hcne : (1 - (r : ℚ)) ≠ 0 := by
    have hrQ : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  have hc : (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0 := by
    rw [hcsum]
    exact hcne
  show (weightedStationaryGaussianSeries (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) hc z
        (HahnSeries.single (1 - (r : ℤ)) 1 *
          (∏ i, (1 - HahnSeries.C (ε i + (z : R)) * HahnSeries.single 1 1)) *
          f)).coeff n =
      algebraMap ℚ R ((1 - (r : ℚ)) ^ (1 - (r : ℤ))) *
        (weightedStationaryGaussianSeries (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
          (fun i : Option (Fin r) => i.elim 0 ε) hc z f).coeff (n + 2 * ((r : ℤ) - 1))
  have hfrep : f = HahnSeries.single f.order 1 *
      HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart :=
    (LaurentSeries.single_order_mul_powerSeriesPart f).symm
  have hQrep : (∏ i, (1 - HahnSeries.C (ε i + (z : R)) * HahnSeries.single 1 1)) =
      HahnSeries.ofPowerSeries ℤ R
        (∏ i, (1 - PowerSeries.C (ε i + (z : R)) * PowerSeries.X)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_sub, map_mul, HahnSeries.ofPowerSeries_C,
      map_one (HahnSeries.ofPowerSeries ℤ R),
      ← pow_one (PowerSeries.X : PowerSeries R), HahnSeries.ofPowerSeries_X_pow,
      Nat.cast_one]
  have hinput : HahnSeries.single (1 - (r : ℤ)) 1 *
        (∏ i, (1 - HahnSeries.C (ε i + (z : R)) * HahnSeries.single 1 1)) * f =
      HahnSeries.single (f.order - ((r : ℤ) - 1)) 1 *
        HahnSeries.ofPowerSeries ℤ R
          ((∏ i, (1 - PowerSeries.C (ε i + (z : R)) * PowerSeries.X)) *
            f.powerSeriesPart) := by
    have e : ∀ a b c d : LaurentSeries R, a * b * (c * d) = (a * c) * (b * d) :=
      fun a b c d => by ring
    conv_lhs => rw [hQrep, hfrep]
    rw [e, HahnSeries.single_mul_single, ← map_mul, one_mul,
      show (1 - (r : ℤ)) + f.order = f.order - ((r : ℤ) - 1) by ring]
  have hW : ∀ (Roots : Option (Fin r) → R)
      (hRoots : (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0)
      (N : ℤ) (P' : PowerSeries R),
      weightedStationaryGaussianSeries (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
          Roots hRoots z
          (HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R P') =
        HahnSeries.single (2 * N)
            (algebraMap ℚ R
              ((∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ^ N)) *
          HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k =>
            ∑ m ∈ Finset.range ((PowerSeries.coeff k (weightedStationaryIntegrand
                (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ))
                ((Fintype.card (Option (Fin r)) : ℚ)) (∑ i, Roots i) z
                (weightedStationaryNormalFactor
                  (fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) Roots z)
                N P')).natDegree / 2 + 1),
              PowerSeries.coeff m (formalGaussianStationaryMoments
                ((PowerSeries.coeff k (weightedStationaryIntegrand
                    (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ))
                    ((Fintype.card (Option (Fin r)) : ℚ)) (∑ i, Roots i) z
                    (weightedStationaryNormalFactor
                      (fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) Roots z)
                    N P') : Polynomial R) : PowerSeries R)) * (z : R) ^ m) := by
    intro Roots hRoots N P'
    simp only [weightedStationaryIntegrand_eq, weightedStationaryNormalFactor_eq]
    exact weightedStationaryGaussianSeries_normalizationIndependence _ Roots hRoots z _ N P' rfl
  have hNF : weightedStationaryNormalFactor (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) z *
      (∏ i, (1 - PowerSeries.C (ε i + (z : R)) * PowerSeries.X)) =
    weightedStationaryNormalFactor (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
      (fun i : Option (Fin r) => i.elim 0 ε) z :=
    weightedStationaryNormalFactor_optionShift r z ε
  have hsum' : (∑ i, (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) i) =
      (∑ i, (fun i : Option (Fin r) => i.elim 0 ε) i) +
        (((r : ℤ) - 1 : ℤ) : R) * (z : R) := by
    calc (∑ i, (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) i)
        = (-(z : R)) + ∑ i, (ε i + (z : R)) := by
          simp [Fintype.sum_option]
      _ = (0 : R) + (∑ i, ε i) + (((r : ℤ) - 1 : ℤ) : R) * (z : R) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ = (∑ i, (fun i : Option (Fin r) => i.elim 0 ε) i) +
            (((r : ℤ) - 1 : ℤ) : R) * (z : R) := by
          rw [Fintype.sum_option]
          simp
  have hint : weightedStationaryIntegrand
        (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ))
        ((Fintype.card (Option (Fin r)) : ℚ))
        (∑ i, (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) i) z
        (weightedStationaryNormalFactor (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
          (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) z)
        (f.order - ((r : ℤ) - 1))
        ((∏ i, (1 - PowerSeries.C (ε i + (z : R)) * PowerSeries.X)) *
          f.powerSeriesPart) =
      weightedStationaryIntegrand
        (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ))
        ((Fintype.card (Option (Fin r)) : ℚ))
        (∑ i, (fun i : Option (Fin r) => i.elim 0 ε) i) z
        (weightedStationaryNormalFactor (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
          (fun i : Option (Fin r) => i.elim 0 ε) z)
        f.order f.powerSeriesPart := by
    rw [hsum']
    exact weightedStationaryIntegrand_centerShift _ _ _ z _ _ _ _ _ _ hNF
  have hL : weightedStationaryGaussianSeries (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) hc z
        (HahnSeries.single (1 - (r : ℤ)) 1 *
          (∏ i, (1 - HahnSeries.C (ε i + (z : R)) * HahnSeries.single 1 1)) * f) =
      HahnSeries.single (2 * (f.order - ((r : ℤ) - 1)))
          (algebraMap ℚ R
            ((∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ^
              (f.order - ((r : ℤ) - 1)))) *
        HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k =>
          ∑ m ∈ Finset.range ((PowerSeries.coeff k (weightedStationaryIntegrand
              (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ))
              ((Fintype.card (Option (Fin r)) : ℚ))
              (∑ i, (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) i) z
              (weightedStationaryNormalFactor (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
                (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) z)
              (f.order - ((r : ℤ) - 1))
              ((∏ i, (1 - PowerSeries.C (ε i + (z : R)) * PowerSeries.X)) *
                f.powerSeriesPart))).natDegree / 2 + 1),
            PowerSeries.coeff m (formalGaussianStationaryMoments
              ((PowerSeries.coeff k (weightedStationaryIntegrand
                  (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ))
                  ((Fintype.card (Option (Fin r)) : ℚ))
                  (∑ i, (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) i) z
                  (weightedStationaryNormalFactor
                    (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
                    (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) z)
                  (f.order - ((r : ℤ) - 1))
                  ((∏ i, (1 - PowerSeries.C (ε i + (z : R)) * PowerSeries.X)) *
                    f.powerSeriesPart)) : Polynomial R) : PowerSeries R)) * (z : R) ^ m) := by
    rw [hinput]
    exact hW _ hc _ _
  have hR : weightedStationaryGaussianSeries (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 ε) hc z f =
      HahnSeries.single (2 * f.order)
          (algebraMap ℚ R
            ((∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ^
              f.order)) *
        HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k =>
          ∑ m ∈ Finset.range ((PowerSeries.coeff k (weightedStationaryIntegrand
              (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ))
              ((Fintype.card (Option (Fin r)) : ℚ))
              (∑ i, (fun i : Option (Fin r) => i.elim 0 ε) i) z
              (weightedStationaryNormalFactor (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
                (fun i : Option (Fin r) => i.elim 0 ε) z)
              f.order f.powerSeriesPart)).natDegree / 2 + 1),
            PowerSeries.coeff m (formalGaussianStationaryMoments
              ((PowerSeries.coeff k (weightedStationaryIntegrand
                  (∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ))
                  ((Fintype.card (Option (Fin r)) : ℚ))
                  (∑ i, (fun i : Option (Fin r) => i.elim 0 ε) i) z
                  (weightedStationaryNormalFactor
                    (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
                    (fun i : Option (Fin r) => i.elim 0 ε) z)
                  f.order f.powerSeriesPart) : Polynomial R) : PowerSeries R)) *
                (z : R) ^ m) := by
    conv_lhs => rw [hfrep]
    exact hW _ hc _ _
  rw [hint] at hL
  have hcoeff : ∀ (N : ℤ) (a : R) (S : PowerSeries R) (i : ℤ),
      (HahnSeries.single N a * HahnSeries.ofPowerSeries ℤ R S).coeff i =
        if i - N < 0 then 0 else a * PowerSeries.coeff (i - N).natAbs S := by
    intro N a S i
    conv_lhs => rw [show i = (i - N) + N by ring]
    rw [HahnSeries.coeff_single_mul_add]
    have hS := PowerSeries.coeff_coe (R := R) S (i - N)
    erw [hS]
    split_ifs <;> simp
  rw [hL, hR, hcoeff, hcoeff,
    show (n + 2 * ((r : ℤ) - 1)) - 2 * f.order = n - 2 * (f.order - ((r : ℤ) - 1)) by ring]
  have hceq : algebraMap ℚ R
        ((∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ^
          (f.order - ((r : ℤ) - 1))) =
      algebraMap ℚ R ((1 - (r : ℚ)) ^ (1 - (r : ℤ))) *
        algebraMap ℚ R
          ((∑ i, (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ^
            f.order) := by
    rw [← map_mul, hcsum]
    congr 1
    rw [show f.order - ((r : ℤ) - 1) = (1 - (r : ℤ)) + f.order by ring, zpow_add₀ hcne]
  split_ifs with hif
  · simp
  · rw [hceq]
    ring

end HodgeAtoms
