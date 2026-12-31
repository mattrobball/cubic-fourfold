module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Algebra.Rat

public section

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

section

variable {σ M K : Type*} [AddCommMonoid M] [Field K]
  {energy : M →+ ℝ}

local notation "B" => TauCeti.NovikovSeries K M energy
local notation "S" => MvPowerSeries σ B

/-- Nonnegative energy on the target monoid bounds the support of every Novikov series. -/
private theorem mem_periodFiltration_of_nonpos
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (x : B) {C : ℝ} (hC : C ≤ 0) :
    x ∈ TauCeti.NovikovSeries.periodFiltration K energy C := by
  have energy_nonneg (β : M) : 0 ≤ energy β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (positive β h).le
  exact TauCeti.NovikovSeries.mem_periodFiltration.mpr
    fun β hβ => ((energy_nonneg β).not_gt (hβ.trans_le hC)).elim

/-- For fixed bulk multidegree and an energy cutoff, sufficiently high powers have
no coefficients below that cutoff if the joint constant coefficient vanishes. -/
private theorem novikovPowers_eventually_zero
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (f : S) (hf : (MvPowerSeries.coeff 0 f).coeff 0 = 0)
    (I : σ →₀ ℕ) (C : ℝ) :
    ∃ N : ℕ, ∀ k, N ≤ k → ∀ β, energy β < C →
      (MvPowerSeries.coeff I (f ^ k)).coeff β = 0 := by
  classical
  -- Each factor of multidegree zero contributes a positive amount of energy.
  obtain ⟨ε, hε, hfε⟩ :=
    (TauCeti.NovikovSeries.exists_pos_mem_periodFiltration_iff
      (a := MvPowerSeries.coeff 0 f)).mpr (fun β hβ => by
        have hz : β = 0 := by
          by_contra h
          exact (positive β h).not_ge hβ
        simpa only [hz] using hf)
  let U := TauCeti.NovikovSeries.periodFiltration K energy
  have hfactor (d : σ →₀ ℕ) : MvPowerSeries.coeff d f ∈ U ((1 - d.degree) * ε) := by
    rcases eq_or_ne d 0 with rfl | hd
    · simpa only [map_zero, Nat.cast_zero, sub_zero, one_mul] using hfε
    · have hdeg : (1 : ℕ) ≤ d.degree :=
        Nat.pos_of_ne_zero (fun h => hd ((Finsupp.degree_eq_zero_iff _).mp h))
      exact mem_periodFiltration_of_nonpos positive _ (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by exact_mod_cast hdeg)) hε.le)
  have hpowers (k : ℕ) (d : σ →₀ ℕ) :
      MvPowerSeries.coeff d (f ^ k) ∈ U (((k : ℝ) - d.degree) * ε) := by
    induction k generalizing d with
    | zero =>
      exact mem_periodFiltration_of_nonpos positive _ (mul_nonpos_of_nonpos_of_nonneg
        (by simp) hε.le)
    | succ k ih =>
      rw [pow_succ', MvPowerSeries.coeff_mul]
      apply AddSubgroup.sum_mem
      intro p hp
      have hdeg : (d.degree : ℝ) = (p.1.degree : ℝ) + (p.2.degree : ℝ) := by
        rw [← Finset.mem_antidiagonal.mp hp, map_add, Nat.cast_add]
      have hcutoff : (((k + 1 : ℕ) : ℝ) - d.degree) * ε =
          (1 - p.1.degree) * ε + ((k : ℝ) - p.2.degree) * ε := by
        rw [Nat.cast_add, Nat.cast_one, hdeg]
        ring
      rw [hcutoff]
      exact TauCeti.NovikovSeries.mul_mem_periodFiltration (hfactor p.1) (ih p.2)
  obtain ⟨N, hN⟩ := exists_nat_gt ((I.degree : ℝ) + C / ε)
  refine ⟨N, fun k hk β hβ => TauCeti.NovikovSeries.mem_periodFiltration.mp (hpowers k I) β ?_⟩
  have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC : C / ε < (k : ℝ) - I.degree := by linarith
  exact hβ.trans ((div_lt_iff₀ hε).mp hC)

/-- Scalar multiples of the powers of a series with zero joint constant coefficient are
summable in the coefficientwise Novikov topology when energy is positive off zero. -/
theorem novikovSummableWeightedPowers
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (f : S) (hf : (MvPowerSeries.coeff 0 f).coeff 0 = 0)
    (a : ℕ → K) : Summable (fun k => a k • f ^ k) := by
  rw [MvPowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro I
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, TauCeti.NovikovSeries.tendsto_nhds_iff]
  intro C
  obtain ⟨N, hN⟩ := novikovPowers_eventually_zero positive f hf I C
  filter_upwards [Filter.eventually_ge_atTop N] with k hk β hβ
  rw [(MvPowerSeries.coeff (R := B) I).map_smul_of_tower,
    TauCeti.NovikovSeries.coeff_smul, hN k hk β hβ]
  simp

end

/-- On series of zero joint constant coefficient, the exponential is given by finite sums at
each coefficient and carries addition to multiplication. -/
@[blueprint "novikov_formal_exp_laws"]
theorem novikovFormalExp_spec
    {σ M K : Type*} [AddCommMonoid M] [Field K] [CharZero K]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β) :
    let B := TauCeti.NovikovSeries K M energy
    let S := MvPowerSeries σ B
    (∀ f : S,
      ((MvPowerSeries.coeff (0 : σ →₀ ℕ) f).coeff (0 : M)) = 0 →
      ∀ β : M, ∀ I : σ →₀ ℕ,
        ∃ N : ℕ,
          (∀ k : ℕ, N ≤ k →
            ((MvPowerSeries.coeff I (f ^ k)).coeff β) = 0) ∧
          ((MvPowerSeries.coeff I (NormedSpace.exp f)).coeff β) =
            ∑ k ∈ Finset.range N,
              ((MvPowerSeries.coeff I (f ^ k)).coeff β) *
                ((Nat.factorial k : K)⁻¹)) ∧
    NormedSpace.exp (0 : S) = 1 ∧
    ∀ f g : S,
      ((MvPowerSeries.coeff (0 : σ →₀ ℕ) f).coeff (0 : M)) = 0 →
      ((MvPowerSeries.coeff (0 : σ →₀ ℕ) g).coeff (0 : M)) = 0 →
      NormedSpace.exp (f + g) = NormedSpace.exp f * NormedSpace.exp g := by
  classical
  let B := TauCeti.NovikovSeries K M energy
  let S := MvPowerSeries σ B
  let : IsLinearTopology B B := by
    let J (C : ℝ) : Ideal B :=
      { TauCeti.NovikovSeries.periodFiltration K energy C with
        smul_mem' := fun a b hb => by
          change a * b ∈ TauCeti.NovikovSeries.periodFiltration K energy C
          simpa only [zero_add] using TauCeti.NovikovSeries.mul_mem_periodFiltration
            (mem_periodFiltration_of_nonpos positive a le_rfl) hb }
    exact IsLinearTopology.mk_of_hasBasis _
      (show (nhds (0 : B)).HasBasis (fun _ : ℝ => True) (fun C => (J C : Set B)) from
        TauCeti.NovikovSeries.hasBasis_nhds_zero)
  let : NonarchimedeanRing S :=
    { is_nonarchimedean := fun U hU => by
        obtain ⟨J, hJ, hJU⟩ := IsLinearTopology.hasBasis_ideal.mem_iff.mp hU
        exact ⟨⟨J.toAddSubgroup, J.toAddSubgroup.isOpen_of_mem_nhds hJ⟩, hJU⟩ }
  have factorial_convolution (f g : S) (k : ℕ) :
      (∑ p ∈ Finset.antidiagonal k,
        ((p.1.factorial : K)⁻¹ • f ^ p.1) *
          ((p.2.factorial : K)⁻¹ • g ^ p.2)) =
        (k.factorial : K)⁻¹ • (f + g) ^ k := by
    let : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ K)
    have h := congrArg (PowerSeries.coeff k) (PowerSeries.exp_mul_exp_eq_exp_add f g)
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.compHom_algebraMap_apply, one_div, map_inv₀, map_natCast] at h
    simpa only [Algebra.smul_def, mul_comm] using h
  dsimp only
  rw [NormedSpace.exp_eq_tsum K (𝔸 := S)]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf β I
    obtain ⟨N, hN⟩ := novikovPowers_eventually_zero positive f hf I (energy β + 1)
    have htail : ∀ k, N ≤ k → (MvPowerSeries.coeff I (f ^ k)).coeff β = 0 :=
      fun k hk => hN k hk β (lt_add_one _)
    refine ⟨N, htail, ?_⟩
    let : TopologicalSpace K := ⊥
    let : DiscreteTopology K := ⟨rfl⟩
    let c : S →+ K :=
      { toFun := fun a => (MvPowerSeries.coeff I a).coeff β
        map_zero' := by simp
        map_add' := by
          intro a b
          rw [map_add, TauCeti.NovikovSeries.coeff_add] }
    have hc : Continuous c :=
      (TauCeti.NovikovSeries.isLocallyConstant_coeff β).continuous.comp
        (MvPowerSeries.WithPiTopology.continuous_coeff B I)
    have hs := novikovSummableWeightedPowers positive f hf
      (fun k => (k.factorial : K)⁻¹)
    have hterm (k : ℕ) : c ((k.factorial : K)⁻¹ • f ^ k) =
        (MvPowerSeries.coeff I (f ^ k)).coeff β * (k.factorial : K)⁻¹ := by
      change (MvPowerSeries.coeff I ((k.factorial : K)⁻¹ • f ^ k)).coeff β = _
      rw [(MvPowerSeries.coeff (R := B) I).map_smul_of_tower,
        TauCeti.NovikovSeries.coeff_smul]
      exact mul_comm _ _
    change c (∑' k : ℕ, (k.factorial : K)⁻¹ • f ^ k) = _
    rw [hs.map_tsum c hc]
    simp_rw [hterm]
    apply tsum_eq_sum
    intro k hk
    rw [htail k (by simpa using hk), zero_mul]
  · change (∑' k : ℕ, (k.factorial : K)⁻¹ • (0 : S) ^ k) = 1
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  · intro f g hf hg
    have hs := novikovSummableWeightedPowers positive f hf
      (fun k => (k.factorial : K)⁻¹)
    have ht := novikovSummableWeightedPowers positive g hg
      (fun k => (k.factorial : K)⁻¹)
    have hfg := hs.mul_of_nonarchimedean ht
    change (∑' k : ℕ, (k.factorial : K)⁻¹ • (f + g) ^ k) =
      (∑' k : ℕ, (k.factorial : K)⁻¹ • f ^ k) *
        (∑' k : ℕ, (k.factorial : K)⁻¹ • g ^ k)
    rw [Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (A := ℕ) (α := S) hs ht hfg]
    exact tsum_congr fun k => (factorial_convolution f g k).symm

end HodgeAtoms
