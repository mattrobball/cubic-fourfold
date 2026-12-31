module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.change.«5ad1f60579156e9a7181579cChild1»
import HodgeAtoms.Nodes.change.«5ad1f60579156e9a7181579cChild2»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.gaussian_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.integrand_root_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.moment_root_independence
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The change of variable `λ ↦ λ - z/w` together with the formal density identity
`G_z(r - z) = r G_z(r)` at `r = wλ + ρ`: on the one-root stationary Gaussian series,
the root input `h = wλ + ρ` acts on the even part as multiplication by `S`, where the
Laurent variable is `S⁻¹`. In coefficients, the coefficient of `T(h)` at `n` is the
coefficient of `T(1)` at `n + 1`. -/
@[blueprint "stationary_gaussian_series_unit.root_input_shift"]
theorem stationaryGaussianSeries_unit_rootInputShift {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (n : ℤ) :
    (LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z
        (HahnSeries.C (algebraMap ℚ R (w : ℚ)) * HahnSeries.single (-1) 1 +
          HahnSeries.C ρ)) 0).coeff n =
      (LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z (1 : LaurentSeries R)) 0).coeff (n + 1) := by
  classical
  by_cases hnt : Nontrivial R
  · haveI := hnt
    -- notation for the root input and its power-series part
    set wR : R := algebraMap ℚ R (w : ℚ) with hwRdef
    set h : LaurentSeries R :=
      HahnSeries.C wR * HahnSeries.single (-1) 1 + HahnSeries.C ρ with hhdef
    set Ph : PowerSeries R := PowerSeries.C wR + PowerSeries.C ρ * PowerSeries.X with hPhdef
    have hwR : wR ≠ 0 := by
      rw [hwRdef]
      exact ((isUnit_iff_ne_zero.2 (Units.ne_zero w)).map (algebraMap ℚ R)).ne_zero
    have hcoeff : ∀ i : ℤ, h.coeff i =
        if i = -1 then wR else if i = 0 then ρ else 0 := by
      intro i
      simp only [hhdef, HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        HahnSeries.C_apply, HahnSeries.coeff_single, smul_eq_mul]
      split_ifs <;> simp_all
    have hne : h ≠ 0 := by
      intro hh
      have hc1 := hcoeff (-1)
      rw [hh] at hc1
      simp only [HahnSeries.coeff_zero, if_true] at hc1
      exact hwR hc1.symm
    have hord : h.order = -1 := by
      have hle : -1 ≤ h.order := by
        rw [HahnSeries.le_order_iff_forall hne]
        intro b hb
        rw [hcoeff]
        have hb1 : b ≠ -1 := by omega
        have hb0 : b ≠ 0 := by omega
        simp [hb1, hb0]
      have hlt : h.order < 0 := by
        rw [HahnSeries.order_lt_iff_exists hne]
        exact ⟨-1, by norm_num, by rw [hcoeff]; simp [hwR]⟩
      omega
    have hps : h.powerSeriesPart = Ph := by
      ext k
      rw [LaurentSeries.powerSeriesPart_coeff, hord, hcoeff]
      rcases k with _ | _ | k
      · simp [hPhdef]
      · simp [hPhdef]
      · have h1 : ¬ ((k : ℤ) + 1 = -1) := by omega
        have h2 : ¬ ((k : ℤ) + 1 = 0) := by omega
        simp [hPhdef, h1, h2]
    have hhrep : h = HahnSeries.single (-1) (1 : R) * HahnSeries.ofPowerSeries ℤ R Ph := by
      have h1 := (LaurentSeries.single_order_mul_powerSeriesPart h).symm
      rwa [hord, hps] at h1
    have h1rep : (1 : LaurentSeries R) =
        HahnSeries.single (0 : ℤ) (1 : R) * HahnSeries.ofPowerSeries ℤ R (1 : PowerSeries R) := by
      simp
    -- moment sums for a general normalization
    let K : ℤ → PowerSeries R → ℕ → R := fun M P k =>
      ∑ n ∈ Finset.range ((PowerSeries.coeff k
          (weightedStationaryIntegrand (w : ℚ) 1 ρ z
            (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) M P)).natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments
          ((PowerSeries.coeff k
            (weightedStationaryIntegrand (w : ℚ) 1 ρ z
              (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) M P) :
              Polynomial R) : PowerSeries R)) * (z : R) ^ n
    have hc : (∑ i : Unit, (((fun _ : Unit => w) i : ℚˣ) : ℚ)) = (w : ℚ) := by simp
    have hq : ((Fintype.card Unit : ℕ) : ℚ) = 1 := by simp
    have hs : (∑ i : Unit, (fun _ : Unit => ρ) i) = ρ := by simp
    have hW : ∀ (g : LaurentSeries R) (M : ℤ) (P : PowerSeries R),
        g = HahnSeries.single M 1 * HahnSeries.ofPowerSeries ℤ R P →
        weightedStationaryGaussianSeries (fun _ : Unit => w) (fun _ => ρ) (by simp) z g =
          HahnSeries.single (2 * M) (algebraMap ℚ R ((w : ℚ) ^ M)) *
            HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => K M P k) := by
      intro g M P hg
      have h0 : weightedStationaryGaussianSeries (fun _ : Unit => w) (fun _ => ρ) (by simp) z g =
          HahnSeries.single (2 * M) (algebraMap ℚ R
              ((∑ i : Unit, (((fun _ : Unit => w) i : ℚˣ) : ℚ)) ^ M)) *
            HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => ∑ n ∈ Finset.range
              ((PowerSeries.coeff k (weightedStationaryIntegrand
                (∑ i : Unit, (((fun _ : Unit => w) i : ℚˣ) : ℚ))
                ((Fintype.card Unit : ℕ) : ℚ) (∑ i : Unit, (fun _ : Unit => ρ) i) z
                (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) M P)).natDegree / 2 + 1),
                PowerSeries.coeff n (formalGaussianStationaryMoments
                  ((PowerSeries.coeff k (weightedStationaryIntegrand
                    (∑ i : Unit, (((fun _ : Unit => w) i : ℚˣ) : ℚ))
                    ((Fintype.card Unit : ℕ) : ℚ) (∑ i : Unit, (fun _ : Unit => ρ) i) z
                    (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) M P) :
                      Polynomial R) : PowerSeries R)) * (z : R) ^ n) := by
        simp only [weightedStationaryIntegrand_eq, weightedStationaryNormalFactor_eq]
        exact weightedStationaryGaussianSeries_normalizationIndependence (fun _ : Unit => w)
          (fun _ => ρ) (by simp) z g M P hg
      rw [h0, hc, hq, hs]
    have hcoeff_single : ∀ (M : ℤ) (a : R) (S : PowerSeries R) (i : ℤ),
        (HahnSeries.single M a * HahnSeries.ofPowerSeries ℤ R S).coeff i =
          if i - M < 0 then 0 else a * PowerSeries.coeff (i - M).natAbs S := by
      intro M a S i
      conv_lhs => rw [show i = (i - M) + M by ring]
      rw [HahnSeries.coeff_single_mul_add]
      have hS := PowerSeries.coeff_coe (R := R) S (i - M)
      erw [hS]
      split_ifs <;> simp
    -- the even moment identity from the root-shift integrand identity and root independence
    have hmom : ∀ j : ℕ, K (-1) Ph (2 * j) = wR * K 0 1 (2 * j) := by
      intro j
      let Q : Polynomial R := PowerSeries.coeff (2 * j)
        (weightedStationaryIntegrand (w : ℚ) 1 (ρ - (z : R)) z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ - (z : R)) z)
          0 1)
      let Rpoly : Polynomial R := PowerSeries.coeff (2 * j)
        (weightedStationaryIntegrand (w : ℚ) 1 ρ z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) 0 1)
      let MQ : R := ∑ n ∈ Finset.range (Q.natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments ((Q : Polynomial R) : PowerSeries R)) *
          (z : R) ^ n
      let MR : R := ∑ n ∈ Finset.range (Rpoly.natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments
          ((Rpoly : Polynomial R) : PowerSeries R)) * (z : R) ^ n
      have hM : MQ = MR := by
        simpa [MQ, MR, Q, Rpoly] using
          weightedStationaryIntegrand_momentRootIndependence w (ρ - (z : R)) ρ z (2 * j)
      have hcoef : PowerSeries.coeff (2 * j)
          (weightedStationaryIntegrand (w : ℚ) 1 ρ z
            (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) (-1) Ph) =
          Polynomial.C wR * Q := by
        have hA := weightedStationaryIntegrand_rootShift (R := R) w ρ z
        rw [← hwRdef] at hA
        rw [hPhdef, hA, PowerSeries.coeff_C_mul]
      have hKleft : K (-1) Ph (2 * j) = wR * MQ := by
        dsimp only [K, MQ, Q]
        rw [hcoef]
        exact formalGaussianStationaryMoments_sum_smul (z : R) wR
          (PowerSeries.coeff (2 * j)
            (weightedStationaryIntegrand (w : ℚ) 1 (ρ - (z : R)) z
              (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ - (z : R)) z)
              0 1))
      have hKright : K 0 1 (2 * j) = MR := by
        dsimp only [K, MR, Rpoly]
      calc K (-1) Ph (2 * j) = wR * MQ := hKleft
        _ = wR * MR := by rw [hM]
        _ = wR * K 0 1 (2 * j) := by rw [hKright]
    -- coefficient extraction
    have hgoal_eq : (LaurentSeries.contract 2 (weightedStationaryGaussianSeries
        (fun _ : Unit => w) (fun _ => ρ) (by simp) z h) 0).coeff n =
        (LaurentSeries.contract 2 (weightedStationaryGaussianSeries
          (fun _ : Unit => w) (fun _ => ρ) (by simp) z (1 : LaurentSeries R)) 0).coeff (n + 1) := by
      rw [hW h (-1) Ph hhrep, hW 1 0 1 h1rep]
      simp only [LaurentSeries.coeff_contract, hcoeff_single, PNat.val_ofNat, Fin.val_zero,
        Nat.cast_ofNat, Nat.cast_zero, add_zero]
      rcases le_or_gt (-1) n with hn | hn
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ n + 1 by omega)
        obtain rfl : n = (j : ℤ) - 1 := by omega
        rw [show 2 * ((j : ℤ) - 1) - 2 * (-1) = ((2 * j : ℕ) : ℤ) by push_cast; ring,
          show 2 * ((j : ℤ) - 1 + 1) - 2 * (0 : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; ring,
          if_neg (by omega), if_neg (by omega)]
        simp only [Int.natAbs_cast, PowerSeries.coeff_mk, zpow_zero, map_one, one_mul]
        have hw1 : algebraMap ℚ R ((w : ℚ) ^ (-1 : ℤ)) * wR = 1 := by
          rw [hwRdef, ← map_mul]
          have hwq : (w : ℚ) ^ (-1 : ℤ) * (w : ℚ) = 1 := by
            rw [zpow_neg_one]
            exact inv_mul_cancel₀ (Units.ne_zero w)
          rw [hwq, map_one]
        have := hmom j
        calc algebraMap ℚ R ((w : ℚ) ^ (-1 : ℤ)) * K (-1) Ph (2 * j)
            = algebraMap ℚ R ((w : ℚ) ^ (-1 : ℤ)) * (wR * K 0 1 (2 * j)) := by rw [this]
          _ = K 0 1 (2 * j) := by rw [← mul_assoc, hw1, one_mul]
      · have hn1 : 2 * n - 2 * (-1) < 0 := by omega
        have hn2 : 2 * (n + 1) - 2 * (0 : ℤ) < 0 := by omega
        rw [if_pos hn1, if_pos hn2]
    exact hgoal_eq
  · haveI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _

end HodgeAtoms
