module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.initial_scalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open scoped DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- At curve class zero and the empty bulk monomial `(0, ∅)`, the cone-bulk coefficient equals
the restriction to `Q = b = 0`. -/
theorem coneBulkCoefficient_zero_empty_eq_zeroRestriction
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    coneBulkCoefficient data 0 (0, ∅) x = coneBulkZeroRestriction data x := by
  classical
  let m := coneBulkCoefficientLevel (d := d) wt (0 : M) (0, ∅)
  choose r hr using fun w => degreewiseCompletion_exists_rep data.quotData m w
    (degreewiseCompletionComponent data.quotData x w)
  have h1 := degreewiseCompletionLevelLift_eq_sum_rep data.quotData x r hr (le_refl m)
    (coneTensorCoefficient (R := R) (S := S) (M := M) d 0 (0, ∅))
    (coneTensorCoefficient_eq_zero_of_mem data 0 (0, ∅))
  have h2 := degreewiseCompletionLevelLift_eq_sum_rep data.quotData x r hr (Nat.zero_le m)
    (coneBulkConstantTerm R S M d) (coneBulkConstantTerm_eq_zero_of_mem data 0)
  rw [coneBulkCoefficient_eq_levelLift, coneBulkZeroRestriction_def]
  exact h1.trans h2.symm

/-- The `z`-degree-zero Laurent coefficients of the first Fourier initial scalar `λ_j` vanish
away from the exponent `k = -(𝔰 / (r - 1))` and equal `lambdaPhase r j` at `k`. -/
theorem fourierInitialScalars_fst_laurentCoeff (r j : ℕ) (hr : 2 ≤ r)
    (L : LaurentGradedCompletionData ℂ 2 (if Even (r : ℤ) then -2 else -1)) (q : ℤ) :
    let s : ℤ := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let k : ℤ := -(s / ((r : ℤ) - 1))
    L.2.2.2.2.1.2.2 0 q (fourierInitialScalars r j hr L).1 =
      if q = k then lambdaPhase r j else 0 := by
  intro s k
  rw [fourierInitialScalars_def]
  let pres := L.2.2.2.2
  let f : LaurentPolynomial (Polynomial ℂ) :=
    algebraMap ℂ (LaurentPolynomial (Polynomial ℂ)) (lambdaPhase r j) *
      LaurentPolynomial.T k
  change (pres.1.2.2 0 q) (pres.1.2.1 f) = if q = k then lambdaPhase r j else 0
  have hmap := pres.2.2.2.2.2.1
  have hcoeff := pres.2.2.2.2.2.2.2.1
  have hoff := pres.2.2.2.2.2.2.2.2.1
  have hkdeg : k * (if Even (r : ℤ) then -2 else -1) = 2 := by
    dsimp only [k, s]
    have hd : (r : ℤ) - 1 ≠ 0 := by omega
    by_cases he : Even (r : ℤ)
    · have hs : (ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) : ℤ) = (r : ℤ) - 1 := by
        simp [ramificationIndex, he]
        rw [Nat.cast_sub (by omega : 1 ≤ r)]
        norm_num
      simp only [he, ↓reduceIte]
      rw [hs, Int.ediv_self hd]
      norm_num
    · have hs : (ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) : ℤ) =
          2 * ((r : ℤ) - 1) := by
        simp [ramificationIndex, he] <;> norm_cast <;> omega
      simp only [he, ↓reduceIte]
      rw [hs, Int.mul_ediv_cancel 2 hd]
      norm_num
  have hf : ∀ (k' : ℤ) (j' : ℕ), (f.coeff k').coeff j' ≠ 0 →
      (j' : ℤ) * 2 + k' * (if Even (r : ℤ) then -2 else -1) = 2 := by
    intro k' j' hne
    have hcoeff' : (f.coeff k').coeff j' =
        if k' = k ∧ j' = 0 then lambdaPhase r j else 0 := by
      by_cases hk : k = k'
      · subst k'
        simp [f, LaurentPolynomial.coeff_C_mul, Polynomial.coeff_C]
      · have hk' : k' ≠ k := Ne.symm hk
        simp [f, LaurentPolynomial.coeff_C_mul, hk, hk']
    have hsupp : k' = k ∧ j' = 0 := by
      by_contra h
      apply hne
      rw [hcoeff']
      simp [h]
    rcases hsupp with ⟨rfl, rfl⟩
    simpa using hkdeg
  by_cases hqk : q = k
  · subst hqk
    simp only [↓reduceIte]
    let w : ℤ := ((0 : ℕ) : ℤ) * 2 + k * (if Even (r : ℤ) then -2 else -1)
    have hw : w = 2 := by
      dsimp only [w]
      simpa using hkdeg
    have hf' : ∀ (k' : ℤ) (j' : ℕ), (f.coeff k').coeff j' ≠ 0 →
        (j' : ℤ) * 2 + k' * (if Even (r : ℤ) then -2 else -1) = w := by
      intro k' j' hne
      exact (hf k' j' hne).trans hw.symm
    rw [hmap w ⟨f, hf'⟩,
      hcoeff 0 k _ ⟨f, hf'⟩ (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _)]
    simp [f, LaurentPolynomial.coeff_C_mul, Polynomial.coeff_C]
  · simp only [hqk, ↓reduceIte]
    have hw : (2 : ℤ) ≠ (0 : ℤ) * 2 + q * (if Even (r : ℤ) then -2 else -1) := by
      intro heq
      apply hqk
      have hdeg_ne : (if Even (r : ℤ) then (-2 : ℤ) else -1) ≠ 0 := by
        split_ifs <;> omega
      have hmul : q * (if Even (r : ℤ) then -2 else -1) =
          k * (if Even (r : ℤ) then -2 else -1) := by
        linarith
      exact mul_right_cancel₀ hdeg_ne hmul
    rw [hmap 2 ⟨f, hf⟩]
    exact hoff 0 q 2 _ hw

/-- Integer exponent identity relating the ramification step `m₀ = N / 𝔰` and the Fourier
exponent `k = -(𝔰 / (r - 1))` to `-N / (r - 1)`. -/
theorem ramificationStep_mul_fourierExponent (r N : ℕ) (hr : 2 ≤ r) (hN : 0 < N)
    (hdiv : ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) ∣ N) :
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let m₀ : ℕ := N / 𝔰
    let k : ℤ := -((𝔰 : ℤ) / ((r : ℤ) - 1))
    0 < m₀ ∧ (m₀ : ℤ) * k = -((N / (r - 1) : ℕ) : ℤ) := by
  intro 𝔰 m₀ k
  have h𝔰_pos : 0 < 𝔰 := by
    dsimp only [𝔰, ramificationIndex]
    split_ifs <;> omega
  have hm0_pos : 0 < m₀ := by
    obtain ⟨q, hq⟩ := hdiv
    have hq_pos : 0 < q := by
      by_contra h
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    dsimp only [m₀]
    rw [hq, Nat.mul_div_cancel_left q h𝔰_pos]
    exact hq_pos
  refine ⟨hm0_pos, ?_⟩
  have hrm1_pos : 0 < r - 1 := by omega
  have hrm1_ne : (r : ℤ) - 1 ≠ 0 := by omega
  obtain ⟨q, hq⟩ := hdiv
  change N = 𝔰 * q at hq
  have hm0_eq : m₀ = q := by
    dsimp only [m₀]
    rw [hq, Nat.mul_div_cancel_left q h𝔰_pos]
  by_cases he : Even (r : ℤ)
  · have h𝔰_nat : 𝔰 = r - 1 := by
      simp [𝔰, ramificationIndex, he]
    have h𝔰_int : (𝔰 : ℤ) = (r : ℤ) - 1 := by
      rw [h𝔰_nat, Nat.cast_sub (by omega : 1 ≤ r)]
      norm_num
    have hk_eq : k = -1 := by
      dsimp only [k]
      rw [h𝔰_int, Int.ediv_self hrm1_ne]
    have hNdiv : N / (r - 1) = q := by
      rw [hq, h𝔰_nat, Nat.mul_div_cancel_left q hrm1_pos]
    rw [hm0_eq, hk_eq, hNdiv]
    ring
  · have h𝔰_nat : 𝔰 = 2 * (r - 1) := by
      simp only [𝔰, ramificationIndex, he, ↓reduceIte]
      omega
    have h𝔰_int : (𝔰 : ℤ) = 2 * ((r : ℤ) - 1) := by
      rw [h𝔰_nat]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      norm_num
    have hk_eq : k = -2 := by
      dsimp only [k]
      rw [h𝔰_int, Int.mul_ediv_cancel 2 hrm1_ne]
    have hNdiv : N / (r - 1) = 2 * q := by
      rw [hq, h𝔰_nat, show 2 * (r - 1) * q = (r - 1) * (2 * q) by ring,
        Nat.mul_div_cancel_left (2 * q) hrm1_pos]
    rw [hm0_eq, hk_eq, hNdiv]
    push_cast
    ring

/-- If the zero restriction of a cone-bulk element equals `-(r - 1) * lam`, where `lam` has a
single nonzero Laurent coefficient `c₀` at exponent `k`, then the joint constant term of its
Novikov image with ramification step `m₀ > 0` equals `-(r - 1) * single (m₀ * k) c₀`. -/
theorem novikovOriginCoeff_of_zeroRestriction_eq_neg_mul_single
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) {m₀ : ℕ} (hm0 : 0 < m₀)
    {M : Type} [AddCommMonoid M] (embed : M →+ Amb) (energy : M →+ ℝ)
    {U : Type} (hb : U → {a : ℕ // 0 < a}) (heven : ∀ i, Even (d (hb i)))
    {x : degreewiseBulkCoordinateCompletion data.quotData}
    {s : MvPowerSeries U (TauCeti.NovikovSeries (LaurentSeries ℂ) M energy)}
    (hnov : IsNovikovImage data lc m₀ embed energy hb heven x s)
    (r : ℕ) (lam : S₀) (k : ℤ) (c₀ : ℂ)
    (hlam : ∀ q : ℤ, lc q lam = if q = k then c₀ else 0)
    (hx : coneBulkZeroRestriction data x = -((r : S₀) - 1) * lam) :
    (MvPowerSeries.coeff 0 s).coeff 0 =
      -((r : LaurentSeries ℂ) - 1) * HahnSeries.single ((m₀ : ℤ) * k) c₀ := by
  classical
  apply HahnSeries.ext
  funext t
  rw [IsNovikovImage.coeff_curve_zero hnov 0 t, Finsupp.mapDomain_zero,
    coneBulkCoefficient_zero_empty_eq_zeroRestriction, hx]
  have hsmul_S0 : -((r : S₀) - 1) * lam = (-((r : ℂ) - 1)) • lam := by
    rw [Algebra.smul_def, map_neg, map_sub, map_natCast, map_one]
  have hsmul_K :
      -((r : LaurentSeries ℂ) - 1) * HahnSeries.single ((m₀ : ℤ) * k) c₀ =
        HahnSeries.single ((m₀ : ℤ) * k) (-((r : ℂ) - 1) * c₀) := by
    have hC : -((r : LaurentSeries ℂ) - 1) =
        HahnSeries.single (0 : ℤ) (-((r : ℂ) - 1)) := by
      rw [← HahnSeries.C_apply]
      simp only [map_neg, map_sub, map_natCast, map_one]
    rw [hC, HahnSeries.single_mul_single, zero_add]
  rw [hsmul_S0, hsmul_K, map_smul, hlam (t / (m₀ : ℤ))]
  have hm0_ne : (m₀ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm0)
  by_cases ht : t = (m₀ : ℤ) * k
  · subst ht
    have hdvd : (m₀ : ℤ) ∣ (m₀ : ℤ) * k := dvd_mul_right _ _
    simp only [hdvd, ↓reduceIte, Int.mul_ediv_cancel_left k hm0_ne,
      HahnSeries.coeff_single_same, smul_eq_mul]
  · rw [HahnSeries.coeff_single_of_ne ht]
    split_ifs with hdvd hdiv_eq
    · exfalso
      apply ht
      have hmul := Int.mul_ediv_cancel' hdvd
      rw [hdiv_eq] at hmul
      exact hmul.symm
    · rw [smul_zero]
    · rfl

end HodgeAtoms
