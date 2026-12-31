module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_operator_basic
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_basic
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_relation
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_pow
import Mathlib.RingTheory.LaurentSeries
import TauCeti.RingTheory.PowerSeries.Substitution

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "zR" => (LaurentPolynomial.T (1 : ℤ) : R0)

/-- The falling product at `r` over `K` terms is the falling product at `K` over `K` terms
after shifting `e` by `-(r - K) z`. -/
theorem fallingCoeff_eq_self_sub (e : R0) (r : ℤ) (K : ℕ) :
    fallingCoeff e r K =
      fallingCoeff (e - (((r - (K : ℤ) : ℤ) : R0)) * zR) K K := by
  induction K generalizing r with
  | zero => simp
  | succ K ih =>
      rw [fallingCoeff_succ_left e r K]
      let e' : R0 := e - (((r - ((K + 1 : ℕ) : ℤ) : ℤ) : R0)) * zR
      rw [fallingCoeff_succ_left e' ((K + 1 : ℕ) : ℤ) K]
      have hKcast : (((K + 1 : ℕ) : ℤ) - 1) = (K : ℤ) := by
        push_cast
        ring
      rw [hKcast]
      have hfac : e' - ((((K : ℤ)) : R0)) * zR =
          e - (((r - 1 : ℤ) : R0)) * zR := by
        dsimp [e']
        push_cast
        ring
      rw [hfac]
      have he' : e' = e - (((r - 1 - (K : ℤ) : ℤ) : R0)) * zR := by
        dsimp [e']
        congr 2
        push_cast
        ring
      rw [he', ← ih (r - 1)]

/-- The falling-product identity with natural-number indices, when `K ≤ n`. -/
theorem fallingCoeff_eq_self_sub_nat (e : R0) {n K : ℕ} (hK : K ≤ n) :
    fallingCoeff e (n : ℤ) K =
      fallingCoeff (e - ((n - K : ℕ) : R0) * zR) K K := by
  rw [fallingCoeff_eq_self_sub]
  have hcast : ((((n : ℤ) - (K : ℤ) : ℤ)) : R0) = ((n - K : ℕ) : R0) := by
    have hZ : ((n : ℤ) - (K : ℤ)) = ((n - K : ℕ) : ℤ) :=
      (Nat.cast_sub hK).symm
    rw [hZ]
    norm_num
  rw [hcast]

/-- Coefficient of degree `n` of `powFactor e * g.subst shiftSubst` as a single finite sum
over the coefficients of `g`. -/
theorem coeff_powFactor_mul_subst (e : R0) (g : PowerSeries R0) (n : ℕ) :
    PowerSeries.coeff n (powFactor e * g.subst (shiftSubst (H := H))) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k g *
          PowerSeries.coeff n (powFactor e * (shiftSubst (H := H)) ^ k) := by
  classical
  have hshift : PowerSeries.constantCoeff (shiftSubst (H := H)) = 0 :=
    shiftSubst_constantCoeff (H := H)
  rw [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j m => PowerSeries.coeff j (powFactor e) *
      PowerSeries.coeff m (g.subst (shiftSubst (H := H))))]
  have hExp : ∀ j ∈ Finset.range (n + 1),
      PowerSeries.coeff j (powFactor e) *
        PowerSeries.coeff (n - j) (g.subst (shiftSubst (H := H))) =
      ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff j (powFactor e) * PowerSeries.coeff k g) *
          PowerSeries.coeff (n - j) ((shiftSubst (H := H)) ^ k) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlt : n - j < n + 1 := by omega
    rw [PowerSeries.coeff_subst_eq_sum_range_of_lt g hshift hlt]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [smul_eq_mul]
    ring
  trans ∑ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff j (powFactor e) * PowerSeries.coeff k g) *
          PowerSeries.coeff (n - j) ((shiftSubst (H := H)) ^ k)
  · exact Finset.sum_congr rfl hExp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j m => PowerSeries.coeff j (powFactor e) *
        PowerSeries.coeff m ((shiftSubst (H := H)) ^ k))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

/-- The exponential operator on a power series in `X = L⁻¹` is multiplication by
`powFactor e` after substituting `X ↦ shiftSubst`. -/
theorem expY_ofPowerSeries (e : R0) (g : PowerSeries R0) :
    expY e (HahnSeries.ofPowerSeries ℤ R0 g) =
      HahnSeries.ofPowerSeries ℤ R0
        (powFactor e * g.subst (shiftSubst (H := H))) := by
  classical
  apply HahnSeries.ext
  funext r
  by_cases hr : r < 0
  · rw [expY_coeff]
    have hsum := expYCoeff_eq_sum_of_bound e (HahnSeries.ofPowerSeries ℤ R0 g) r 0
      (by intro K hK; rw [PowerSeries.coeff_coe, if_pos (by omega : r - (K : ℤ) < 0)])
    rw [hsum]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      sub_zero, ratInvFact_zero, fallingCoeff_zero, one_mul]
    have hcoeff : (HahnSeries.ofPowerSeries ℤ R0 g).coeff r = 0 := by
      rw [PowerSeries.coeff_coe, if_pos hr]
    rw [hcoeff, PowerSeries.coeff_coe, if_pos hr]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = (n : ℤ) := by
      refine ⟨r.natAbs, ?_⟩
      exact (Int.natAbs_of_nonneg (le_of_not_gt hr)).symm
    have hL : (expY e (HahnSeries.ofPowerSeries ℤ R0 g)).coeff (n : ℤ) =
        ∑ K ∈ Finset.range (n + 1),
          ratInvFact (H := H) K * fallingCoeff e (n : ℤ) K *
            PowerSeries.coeff (n - K) g := by
      rw [expY_coeff, expYCoeff_eq_sum_of_bound e _ (n : ℤ) n]
      · apply Finset.sum_congr rfl
        intro K hK
        have hKn : K ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
        have hcast : (n : ℤ) - (K : ℤ) = ((n - K : ℕ) : ℤ) := by
          push_cast
          omega
        rw [hcast, PowerSeries.coeff_coe]
        have hnonneg : ¬ (((n - K : ℕ) : ℤ) < 0) := by omega
        rw [if_neg hnonneg]
        norm_num
      · intro K hK
        have hcast : (n : ℤ) - (K : ℤ) < 0 := by
          have hK' : n < K := hK
          have : (n : ℤ) < (K : ℤ) := by exact_mod_cast hK'
          omega
        rw [PowerSeries.coeff_coe, if_pos hcast]
    have hR : (HahnSeries.ofPowerSeries ℤ R0
          (powFactor e * g.subst (shiftSubst (H := H)))).coeff (n : ℤ) =
        PowerSeries.coeff n (powFactor e * g.subst (shiftSubst (H := H))) := by
      rw [PowerSeries.coeff_coe]
      rw [if_neg (by omega : ¬ ((n : ℤ) < 0))]
      norm_num
    rw [hL, hR, coeff_powFactor_mul_subst]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k g *
          PowerSeries.coeff n (powFactor e * (shiftSubst (H := H)) ^ k) =
        PowerSeries.coeff k g *
          (ratInvFact (H := H) (n - k) *
            fallingCoeff (e - ((k : ℕ) : R0) * zR) (n - k) (n - k)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1
      rw [powFactor_mul_shiftSubst_pow e k]
      conv_lhs => rw [show n = (n - k) + k by omega]
      rw [PowerSeries.coeff_X_pow_mul]
      rw [powFactor_coeff]
      rw [Nat.cast_sub hkn]
    rw [Finset.sum_congr rfl hterm]
    let F : ℕ → R0 := fun k =>
      PowerSeries.coeff k g *
        (ratInvFact (H := H) (n - k) *
          fallingCoeff (e - ((k : ℕ) : R0) * zR) (n - k) (n - k))
    change (∑ K ∈ Finset.range (n + 1),
          ratInvFact (H := H) K * fallingCoeff e (n : ℤ) K *
            PowerSeries.coeff (n - K) g)
        = ∑ k ∈ Finset.range (n + 1), F k
    rw [← Finset.sum_range_reflect F (n + 1)]
    apply Finset.sum_congr rfl
    intro K hK
    have hKn : K ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
    have hsub : n + 1 - 1 - K = n - K := by omega
    rw [hsub]
    dsimp [F]
    have hk_eq : n - (n - K) = K := by omega
    rw [hk_eq]
    have hr_cast : ((n : ℤ) - ((n - K : ℕ) : ℤ)) = (K : ℤ) := by
      rw [Nat.cast_sub hKn]
      ring
    rw [hr_cast, ← fallingCoeff_eq_self_sub_nat e hKn]
    ring

/-- The exponential operator applied to `1` gives `powFactor e`. -/
theorem expY_one (e : R0) :
    expY e 1 = HahnSeries.ofPowerSeries ℤ R0 (powFactor e) := by
  have h := expY_ofPowerSeries e (1 : PowerSeries R0)
  have hone1 : HahnSeries.ofPowerSeries ℤ R0 (1 : PowerSeries R0) = 1 := map_one _
  rw [hone1] at h
  rw [h]
  simp [PowerSeries.subst_one]

end HodgeAtoms
