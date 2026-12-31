module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_pole_laurent_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_normalized_laurent_polynomial
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import HodgeAtoms.Nodes.def.weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified

@[expose] public section

namespace HodgeAtoms

/-- The even part of the one-root stationary Gaussian series sends the expansion
at infinity of `A(h) = p(h) + ∑ₖ aₖ / (h + k z)`, with `h = wλ + ρ`, to the
normalized Laurent polynomial expanded in the inverse chamber variable. -/
@[blueprint "stationary_gaussian_series_laurent_value"]
theorem stationaryGaussianSeries_laurent_value {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (W z : Rˣ) (hW : (W : R) = algebraMap ℚ R (w : ℚ)) (ρ : R)
    (p : Polynomial R) (a : ℕ+ →₀ R) :
    LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z (fixedDivisorPoleLaurentExpansion W z ρ p a)) 0 =
      LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert
        (fixedDivisorNormalizedLaurentPolynomial (z : R) p a)) := by
  classical
  let h : LaurentSeries R :=
    HahnSeries.C (W : R) * HahnSeries.single (-1) 1 + HahnSeries.C ρ
  have main : ∀ T : LaurentSeries R → LaurentSeries R,
      (∀ (b : R) (f g : LaurentSeries R),
        T (HahnSeries.C b * f + g) = HahnSeries.C b * T f + T g) →
      T 1 = 1 →
      (∀ (f : LaurentSeries R) (n : ℤ),
        (T (h * f)).coeff n = (T f).coeff (n + 1) - (z : R) * (n : R) * (T f).coeff n) →
      T (fixedDivisorPoleLaurentExpansion W z ρ p a) =
        LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert
          (fixedDivisorNormalizedLaurentPolynomial (z : R) p a)) := by
    intro T hlin hone hroot
    have h0 : T 0 = 0 := by simpa using hlin 1 0 0
    have hadd : ∀ f g, T (f + g) = T f + T g := fun f g => by simpa using hlin 1 f g
    have hsmul : ∀ (b : R) f, T (HahnSeries.C b * f) = HahnSeries.C b * T f :=
      fun b f => by simpa [h0] using hlin b f 0
    let TL : LaurentSeries R →+ LaurentSeries R := AddMonoidHom.mk' T hadd
    have hsum : ∀ {ι : Type _} (s : Finset ι) (F : ι → LaurentSeries R),
        T (∑ i ∈ s, F i) = ∑ i ∈ s, T (F i) := fun s F => map_sum TL F s
    have hCcoeff : ∀ (c : R) (G : LaurentSeries R) (n : ℤ),
        (HahnSeries.C c * G).coeff n = c * G.coeff n := by
      intro c G n
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    have hcoef : ∀ (Q : LaurentPolynomial R) (n : ℤ),
        (LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert Q)).coeff n =
          Q.coeff (-n) := by
      intro Q n
      rw [LaurentPolynomial.coeff_toLaurentSeries, LaurentPolynomial.invert_apply]
    have hmono : ∀ (c : R) (e m : ℤ),
        (LaurentPolynomial.C c * LaurentPolynomial.T e : LaurentPolynomial R).coeff m =
          if e = m then c else 0 := by
      intro c e m
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      simp [-LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    have hsumcoeff : ∀ (s : Finset ℕ) (F : ℕ → LaurentPolynomial R) (m : ℤ),
        (∑ i ∈ s, F i).coeff m = ∑ i ∈ s, (F i).coeff m := by
      intro s F m
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    have hpow : ∀ j : ℕ, (∀ n : ℤ, 0 < n → (T (h ^ j)).coeff n = 0) ∧
        ∀ i : ℕ, (T (h ^ j)).coeff (-(i : ℤ)) =
          (Nat.stirlingSecond j i : R) * (z : R) ^ (j - i) := by
      intro j
      induction j with
      | zero =>
        refine ⟨fun n hn => ?_, fun i => ?_⟩
        · rw [pow_zero, hone, HahnSeries.coeff_one, ite_eq_right hn.ne']
        · rw [pow_zero, hone, HahnSeries.coeff_one]
          cases i with
          | zero => simp
          | succ i =>
            have hne : (-((i + 1 : ℕ) : ℤ)) ≠ 0 := by omega
            rw [ite_eq_right hne, Nat.stirlingSecond_zero_succ]
            simp
      | succ j ih =>
        obtain ⟨ih1, ih2⟩ := ih
        refine ⟨fun n hn => ?_, fun i => ?_⟩
        · rw [pow_succ', hroot, ih1 _ (by omega), ih1 _ hn]; simp
        · rw [pow_succ', hroot]
          cases i with
          | zero => simp [ih1 1 one_pos]
          | succ i =>
            have e : (-((i + 1 : ℕ) : ℤ)) + 1 = -(i : ℤ) := by push_cast; ring
            rw [e, ih2 i, ih2 (i + 1), Nat.stirlingSecond_succ_succ,
              show j + 1 - (i + 1) = j - i by omega]
            by_cases hij : i + 1 ≤ j
            · rw [show j - i = (j - (i + 1)) + 1 by omega]
              push_cast
              ring
            · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : j < i + 1)]
              push_cast
              ring
    have hgen1 : ∀ (j : ℕ) (b : R), T (HahnSeries.C b * h ^ j) =
        LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert
          (∑ i ∈ Finset.range (j + 1),
            LaurentPolynomial.C (b * (Nat.stirlingSecond j i : R) * (z : R) ^ (j - i)) *
              LaurentPolynomial.T (i : ℤ))) := by
      intro j b
      ext n
      rw [hsmul, hCcoeff, hcoef, hsumcoeff]
      simp_rw [hmono]
      rcases le_or_gt n 0 with hn | hn
      · obtain ⟨i₀, rfl⟩ : ∃ i₀ : ℕ, n = -(i₀ : ℤ) := ⟨(-n).toNat, by omega⟩
        rw [(hpow j).2 i₀]
        simp only [neg_neg, Nat.cast_inj]
        rw [Finset.sum_ite_eq']
        split_ifs with hi
        · ring
        · rw [Nat.stirlingSecond_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hi)]
          simp
      · rw [(hpow j).1 n hn, mul_zero]
        exact (Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)).symm
    have hgen2 : ∀ (k : ℕ+) (b : R),
        T (HahnSeries.ofPowerSeries ℤ R (PowerSeries.C b * PowerSeries.X *
          PowerSeries.invOfUnit (PowerSeries.C (W : R) +
            PowerSeries.C (ρ + (k.val : R) * (z : R)) * PowerSeries.X) W)) =
        LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert
          (∑ i ∈ Finset.range k.val,
            LaurentPolynomial.C (b * ((k.val - 1).descFactorial i : R) * (-(z : R)) ^ i) *
              LaurentPolynomial.T (-(i : ℤ) - 1))) := by
      intro k b
      obtain ⟨shifted, hshifted⟩ : ∃ s : PowerSeries R, s = PowerSeries.C (W : R) +
          PowerSeries.C (ρ + (k.val : R) * (z : R)) * PowerSeries.X := ⟨_, rfl⟩
      rw [← hshifted]
      obtain ⟨pole, hpole⟩ : ∃ P : LaurentSeries R, P = HahnSeries.ofPowerSeries ℤ R
          (PowerSeries.C b * PowerSeries.X * PowerSeries.invOfUnit shifted W) := ⟨_, rfl⟩
      rw [← hpole]
      have hA : (HahnSeries.single (-1 : ℤ) (1 : R)) *
          HahnSeries.ofPowerSeries ℤ R PowerSeries.X = 1 := by
        rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
        simp
      have hS : HahnSeries.ofPowerSeries ℤ R shifted *
          HahnSeries.ofPowerSeries ℤ R (PowerSeries.invOfUnit shifted W) = 1 := by
        rw [← map_mul, PowerSeries.mul_invOfUnit _ _ (by simp [hshifted]), map_one]
      have e1 : HahnSeries.ofPowerSeries ℤ R shifted = HahnSeries.C (W : R) +
          (HahnSeries.C ρ + HahnSeries.C ((k.val : R) * (z : R))) *
            HahnSeries.ofPowerSeries ℤ R PowerSeries.X := by
        rw [hshifted, map_add, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C,
          map_add]
      have e2 : pole = HahnSeries.C b * HahnSeries.ofPowerSeries ℤ R PowerSeries.X *
          HahnSeries.ofPowerSeries ℤ R (PowerSeries.invOfUnit shifted W) := by
        rw [hpole, map_mul, map_mul, HahnSeries.ofPowerSeries_C]
      have hrel : h * pole = HahnSeries.C (-((k.val : R) * (z : R))) * pole +
          HahnSeries.C b * 1 := by
        rw [e1] at hS
        rw [e2, map_neg]
        simp only [h]
        linear_combination (HahnSeries.C b *
          HahnSeries.ofPowerSeries ℤ R (PowerSeries.invOfUnit shifted W) *
            HahnSeries.C (W : R)) * hA + HahnSeries.C b * hS
      have hrec : ∀ n : ℤ, (T pole).coeff (n + 1) +
          (z : R) * ((k.val : R) - (n : R)) * (T pole).coeff n = if n = 0 then b else 0 := by
        intro n
        have e := hroot pole n
        rw [hrel, hadd, hsmul, hsmul, hone, mul_one, HahnSeries.coeff_add, hCcoeff,
          HahnSeries.C_apply, HahnSeries.coeff_single] at e
        split_ifs at e ⊢ <;> linear_combination -e
      have hzero : ∀ n : ℤ, n ≤ 0 → (T pole).coeff n = 0 := by
        by_cases hF0 : T pole = 0
        · intro n _
          rw [hF0]
          simp
        · have hord : 0 < (T pole).order := by
            by_contra hle
            push Not at hle
            have hne := HahnSeries.coeff_order_eq_zero.not.2 hF0
            have e := hrec ((T pole).order - 1)
            have hc : ¬ ((T pole).order - 1 = 0) := by omega
            have hlt : (T pole).order - 1 < (T pole).order := by omega
            rw [sub_add_cancel, ite_eq_right hc,
              HahnSeries.coeff_eq_zero_of_lt_order hlt, mul_zero, add_zero] at e
            exact hne e
          intro n hn
          exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      have hpos : ∀ m : ℕ, (T pole).coeff ((m : ℤ) + 1) =
          b * ((k.val - 1).descFactorial m : R) * (-(z : R)) ^ m := by
        intro m
        induction m with
        | zero =>
          have e := hrec 0
          rw [hzero 0 le_rfl] at e
          simpa using e
        | succ m ih =>
          have e := hrec ((m : ℤ) + 1)
          rw [ite_eq_right (by omega), ih] at e
          push_cast at e
          have hdesc : (((k.val - 1).descFactorial (m + 1) : ℕ) : R) =
              ((k.val : R) - (m : R) - 1) * ((k.val - 1).descFactorial m : R) := by
            rw [Nat.descFactorial_succ, Nat.cast_mul]
            by_cases hm : m ≤ k.val - 1
            · have h1 : k.val = (k.val - 1 - m) + m + 1 := by
                have := k.pos
                omega
              have h2 := congrArg (Nat.cast : ℕ → R) h1
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h2
              congr 1
              linear_combination -h2
            · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
              simp
          rw [show (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 1 + 1 by push_cast; ring, hdesc, pow_succ]
          linear_combination e
      ext n
      rw [hcoef, hsumcoeff]
      simp_rw [hmono]
      rcases le_or_gt n 0 with hn | hn
      · rw [hzero n hn]
        exact (Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)).symm
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
        rw [hpos m]
        have hiff : ∀ i : ℕ, (-(i : ℤ) - 1 = -((m : ℤ) + 1)) ↔ i = m := by
          intro i
          omega
        simp only [hiff]
        rw [Finset.sum_ite_eq']
        split_ifs with hi
        · rfl
        · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by
            have := k.pos
            simp only [Finset.mem_range, not_lt] at hi
            omega)]
          simp
    change T (p.eval₂ HahnSeries.C h + a.sum fun k b =>
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.C b * PowerSeries.X *
        PowerSeries.invOfUnit (PowerSeries.C (W : R) +
          PowerSeries.C (ρ + (k.val : R) * (z : R)) * PowerSeries.X) W)) = _
    rw [hadd, Polynomial.eval₂_eq_sum, Polynomial.sum_def, hsum, Finsupp.sum, hsum]
    unfold fixedDivisorNormalizedLaurentPolynomial
    rw [map_add, map_add, Polynomial.sum_def, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => hgen1 j _
    · exact Finset.sum_congr rfl fun k _ => hgen2 k _
  refine main (fun f => LaurentSeries.contract 2 (weightedStationaryGaussianSeries
      (fun _ : Unit => w) (fun _ => ρ) (by simp) z f) 0)
    (fun b f g => stationaryGaussianSeries_linear w ρ z b f g)
    (stationaryGaussianSeries_unit w ρ z) (fun f n => ?_)
  have e := stationaryGaussianSeries_root_mul w ρ z f n
  simp only [← hW] at e
  exact e

end HodgeAtoms
