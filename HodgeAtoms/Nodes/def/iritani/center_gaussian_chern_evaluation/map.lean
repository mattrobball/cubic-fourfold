module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_symmetric_coefficients
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.api
public import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription
public import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription.api
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.gaussian_moments
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.nf_map
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.Ring

public section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- Even coefficients of the weighted stationary Gaussian series commute with ring maps compatible
with the rational algebra structures. -/
theorem weightedStationaryGaussianSeries_coeff_two_mul_map
    {R S : Type} {ι : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    [Fintype ι] (ψ : R →+* S)
    (hψ : ∀ q : ℚ, ψ (algebraMap ℚ R q) = algebraMap ℚ S q)
    (w : ι → ℚˣ) (roots : ι → R) (hc : (∑ i, (w i : ℚ)) ≠ 0) (z : Rˣ)
    (f : LaurentSeries R) (m : ℤ) :
    ψ ((weightedStationaryGaussianSeries w roots hc z f).coeff (2 * m)) =
      (weightedStationaryGaussianSeries w (fun i => ψ (roots i)) hc
        (Units.map ψ.toMonoidHom z) (f.map ψ)).coeff (2 * m) := by
  classical
  let z' : Sˣ := Units.map ψ.toMonoidHom z
  by_cases hm : f.order ≤ m
  · let D : ℕ := (m - f.order).toNat
    have hD : f.order + (D : ℤ) = m := by
      have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr hm)
      dsimp only [D]
      omega
    have hfR : f = HahnSeries.single f.order 1 *
        HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart := by
      simp
    have hfS : f.map ψ = HahnSeries.single f.order 1 *
        HahnSeries.ofPowerSeries ℤ S (PowerSeries.map ψ f.powerSeriesPart) := by
      calc
        f.map ψ = HahnSeries.mapRingHom ψ f := (HahnSeries.mapRingHom_apply ψ f).symm
        _ = HahnSeries.mapRingHom ψ (HahnSeries.single f.order 1 *
              HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart) :=
              congrArg (HahnSeries.mapRingHom ψ) hfR
        _ = HahnSeries.single f.order 1 *
              HahnSeries.ofPowerSeries ℤ S (PowerSeries.map ψ f.powerSeriesPart) := by
              rw [map_mul, HahnSeries.mapRingHom_single, HahnSeries.mapRingHom_apply,
                HahnSeries.map_ofPowerSeries, map_one]
    have hcoeffR := weightedStationaryGaussianSeries_coeff w roots hc z f f.order
      f.powerSeriesPart hfR D
    have hcoeffS := weightedStationaryGaussianSeries_coeff w (fun i => ψ (roots i)) hc z'
      (f.map ψ) f.order (PowerSeries.map ψ f.powerSeriesPart) hfS D
    have hphase : PowerSeries.map ψ (stationaryPhase R) = stationaryPhase S := by
      ext n
      rw [PowerSeries.coeff_map, stationaryPhase_coeff, stationaryPhase_coeff]
      split_ifs with hn
      · simp
      · exact hψ _
    have hrescale (a : R) :
        PowerSeries.map ψ (PowerSeries.rescale a (PowerSeries.exp R)) =
          PowerSeries.rescale (ψ a) (PowerSeries.exp S) := by
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
        map_mul, map_pow]
      have hexp : ψ (PowerSeries.coeff n (PowerSeries.exp R)) =
          PowerSeries.coeff n (PowerSeries.exp S) := by
        simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n)
          (PowerSeries.map_exp (f := ψ) (A := R) (A' := S))
      rw [hexp]
    have hNF : PowerSeries.map ψ (weightedStationaryNormalFactor w roots z) =
        weightedStationaryNormalFactor w (fun i => ψ (roots i)) z' := by
      simpa only [z'] using
        weightedStationaryNormalFactor_map (A := R) (B := S) ψ hψ w roots z
    have hzVal : ψ (z : R) = (z' : S) := by simp [z']
    have hzInv : ψ (((z⁻¹ : Rˣ) : R)) = (((z'⁻¹ : Sˣ) : S)) := by simp [z']
    have hstat (i l : ℕ) :
        ψ (PowerSeries.coeff (2 * (D + i - l))
          (stationaryPhase R ^ i * PowerSeries.rescale
            (algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 -
                ((f.order + (l : ℤ) : ℤ) : ℚ)) -
              (∑ j, roots j) * (((z⁻¹ : Rˣ) : R))) (PowerSeries.exp R))) =
          PowerSeries.coeff (2 * (D + i - l))
            (stationaryPhase S ^ i * PowerSeries.rescale
              (algebraMap ℚ S (1 - (Fintype.card ι : ℚ) / 2 -
                  ((f.order + (l : ℤ) : ℤ) : ℚ)) -
                (∑ j, ψ (roots j)) * (((z'⁻¹ : Sˣ) : S))) (PowerSeries.exp S)) := by
      have harg :
          ψ (algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 -
                ((f.order + (l : ℤ) : ℤ) : ℚ)) -
              (∑ j, roots j) * (((z⁻¹ : Rˣ) : R))) =
            algebraMap ℚ S (1 - (Fintype.card ι : ℚ) / 2 -
                ((f.order + (l : ℤ) : ℤ) : ℚ)) -
              (∑ j, ψ (roots j)) * (((z'⁻¹ : Sˣ) : S)) := by
        rw [map_sub, map_mul, map_sum, hψ, hzInv]
      rw [← PowerSeries.coeff_map, map_mul, map_pow, hphase, hrescale, harg]
    have hNFcoeff (l : ℕ) :
        ψ (PowerSeries.coeff l (weightedStationaryNormalFactor w roots z * f.powerSeriesPart)) =
          PowerSeries.coeff l (weightedStationaryNormalFactor w (fun i => ψ (roots i)) z' *
            PowerSeries.map ψ f.powerSeriesPart) := by
      rw [← PowerSeries.coeff_map, map_mul, hNF]
    rw [show (2 * m : ℤ) = 2 * (f.order + (D : ℤ)) by rw [hD]]
    rw [hcoeffR, hcoeffS, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [map_mul, map_pow, map_neg, hψ, hzVal, hzInv, hstat i l, hNFcoeff l]
  · have hlt : m < f.order := lt_of_not_ge hm
    let n : ℤ := m + 1
    have hz : ∀ k : ℤ, k < n → f.coeff k = 0 := by
      intro k hk
      by_contra hne
      have hle := HahnSeries.order_le_of_coeff_ne_zero hne
      have hk' : k < f.order := by dsimp only [n] at hk; omega
      omega
    have hzmap : ∀ k : ℤ, k < n → (f.map ψ).coeff k = 0 := by
      intro k hk
      rw [HahnSeries.map_coeff, hz k hk, map_zero]
    have hR := weightedStationaryGaussianSeries_coeff_eq_zero w roots hc z f n hz (2 * m)
      (by dsimp only [n]; omega)
    have hS := weightedStationaryGaussianSeries_coeff_eq_zero w (fun i => ψ (roots i)) hc z'
      (f.map ψ) n hzmap (2 * m) (by dsimp only [n]; omega)
    rw [hR, hS, map_zero]

/-- Even coefficients of the center formal Gaussian prescription commute with ring maps
compatible with the rational algebra structures. -/
theorem iritaniCenterFormalGaussianPrescription_coeff_map
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (r : ℕ) (hr : 2 ≤ r) (ψ : R →+* S)
    (hψ : ∀ q : ℚ, ψ (algebraMap ℚ R q) = algebraMap ℚ S q)
    (z : Rˣ) (roots : Fin r → R) (f : LaurentSeries R) (m : ℤ) :
    ψ ((iritaniCenterFormalGaussianPrescription r hr z roots 1 f).coeff (2 * m)) =
      (iritaniCenterFormalGaussianPrescription r hr (Units.map ψ.toMonoidHom z)
        (fun i => ψ (roots i)) 1 (f.map ψ)).coeff (2 * m) := by
  classical
  let w : Option (Fin r) → ℚˣ := fun i => i.elim 1 (fun _ => -1)
  have hc : (∑ i : Option (Fin r),
      (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0 := by
    simp [Fintype.sum_option]
    have hrQ : (2 : ℚ) ≤ r := by exact_mod_cast hr
    linarith
  rw [iritaniCenterFormalGaussianPrescription_eq r hr z roots 1 f hc,
    iritaniCenterFormalGaussianPrescription_eq r hr (Units.map ψ.toMonoidHom z)
      (fun i => ψ (roots i)) 1 (f.map ψ) hc]
  simp only [one_mul]
  have hrootfun :
      (fun i : Option (Fin r) =>
        ψ ((fun i : Option (Fin r) => i.elim 0 roots) i)) =
        (fun i : Option (Fin r) => i.elim 0 (fun j => ψ (roots j))) := by
    funext i
    cases i <;> simp
  simpa only [hrootfun] using
    weightedStationaryGaussianSeries_coeff_two_mul_map (R := R) (S := S) ψ hψ
      (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
      (fun i : Option (Fin r) => i.elim 0 roots) hc z f m

/-- Coefficients of the ramified center Gaussian coefficient series commute with ring maps
compatible with the algebra structures. -/
theorem iritaniCenterRamifiedGaussianCoefficient_map
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℚ R]
    [IsScalarTower ℚ ℂ R] [Algebra ℂ S] [Algebra ℚ S] [IsScalarTower ℚ ℂ S]
    (ψ : R →+* S)
    (hψQ : ∀ q : ℚ, ψ (algebraMap ℚ R q) = algebraMap ℚ S q)
    (hψC : ∀ c : ℂ, ψ (algebraMap ℂ R c) = algebraMap ℂ S c)
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R)
    (f : LaurentSeries R) (m : ℤ) :
    ψ ((iritaniCenterRamifiedGaussianCoefficient r hr j z roots f).coeff m) =
      (iritaniCenterRamifiedGaussianCoefficient r hr j (Units.map ψ.toMonoidHom z)
        (fun i => ψ (roots i)) (f.map ψ)).coeff m := by
  classical
  rw [iritaniCenterRamifiedGaussianCoefficient_coeff,
    iritaniCenterRamifiedGaussianCoefficient_coeff]
  rw [map_mul, hψC,
    iritaniCenterFormalGaussianPrescription_coeff_map r hr ψ hψQ z roots f m]

/-- Coefficients of the center Gaussian Chern evaluation commute with complex-algebra maps. -/
theorem centerGaussianChernEvaluation_map {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℚ R] [IsScalarTower ℚ ℂ R]
    [Algebra ℂ S] [Algebra ℚ S] [IsScalarTower ℚ ℂ S]
    (Φ : R →ₐ[ℂ] S) (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ)
    (chern : Fin r → R) (f : LaurentSeries R) (k : ℤ) :
    Φ ((centerGaussianChernEvaluation r hr j z chern f).coeff k) =
      (centerGaussianChernEvaluation r hr j (Units.map Φ.toRingHom.toMonoidHom z)
        (Φ ∘ chern) (f.map Φ)).coeff k := by
  classical
  let ψ : R →+* S := Φ.toRingHom
  have hψC : ∀ c : ℂ, ψ (algebraMap ℂ R c) = algebraMap ℂ S c := by
    intro c
    exact Φ.commutes c
  have hψQ : ∀ q : ℚ, ψ (algebraMap ℚ R q) = algebraMap ℚ S q := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ R,
      IsScalarTower.algebraMap_apply ℚ ℂ S]
    exact Φ.commutes (algebraMap ℚ ℂ q)
  let z' : Sˣ := Units.map ψ.toMonoidHom z
  let CR : R →+* MvPolynomial (Fin r) R := MvPolynomial.C
  let CS : S →+* MvPolynomial (Fin r) S := MvPolynomial.C
  let zC : Units (MvPolynomial (Fin r) R) := Units.map CR.toMonoidHom z
  let zCS : Units (MvPolynomial (Fin r) S) := Units.map CS.toMonoidHom z'
  let ramSeriesR : LaurentSeries (MvPolynomial (Fin r) R) :=
    iritaniCenterRamifiedGaussianCoefficient r hr j zC MvPolynomial.X (f.map CR)
  let ramSeriesS : LaurentSeries (MvPolynomial (Fin r) S) :=
    iritaniCenterRamifiedGaussianCoefficient r hr j zCS MvPolynomial.X
      ((f.map ψ).map CS)
  let ramR : MvPolynomial (Fin r) R := ramSeriesR.coeff k
  let ramS : MvPolynomial (Fin r) S := ramSeriesS.coeff k
  let symmR : MvPolynomial.symmetricSubalgebra (Fin r) R :=
    ⟨ramR, centerGaussianSymmetricCoefficients r hr j z f k⟩
  let symmS : MvPolynomial.symmetricSubalgebra (Fin r) S :=
    ⟨ramS, centerGaussianSymmetricCoefficients r hr j z' (f.map ψ) k⟩
  let pR : MvPolynomial (Fin r) R :=
    (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm symmR
  let pS : MvPolynomial (Fin r) S :=
    (MvPolynomial.esymmAlgEquiv (Fin r) S (Fintype.card_fin r)).symm symmS
  have hψM_C : ∀ c : ℂ,
      MvPolynomial.map ψ (algebraMap ℂ (MvPolynomial (Fin r) R) c) =
        algebraMap ℂ (MvPolynomial (Fin r) S) c := by
    intro c
    simp [hψC]
  have hψM_Q : ∀ q : ℚ,
      MvPolynomial.map ψ (algebraMap ℚ (MvPolynomial (Fin r) R) q) =
        algebraMap ℚ (MvPolynomial (Fin r) S) q := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial (Fin r) R),
      IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial (Fin r) S)]
    exact hψM_C (algebraMap ℚ ℂ q)
  have hramMap : MvPolynomial.map ψ ramR = ramS := by
    have h := iritaniCenterRamifiedGaussianCoefficient_map
      (R := MvPolynomial (Fin r) R) (S := MvPolynomial (Fin r) S)
      (MvPolynomial.map ψ) hψM_Q hψM_C r hr j zC MvPolynomial.X
      (f.map CR) k
    have hzC : Units.map (MvPolynomial.map ψ).toMonoidHom zC = zCS := by
      apply Units.ext
      simp [zC, zCS, z', CR, CS, ψ]
    have hx : ∀ i : Fin r, MvPolynomial.map ψ (MvPolynomial.X i) =
        MvPolynomial.X i := fun i => by simp
    have hfmap : (f.map CR).map (MvPolynomial.map ψ) =
        (f.map ψ).map CS := by
      ext n
      simp [HahnSeries.map_coeff, CR, CS, ψ, MvPolynomial.map_C]
    simpa only [ramSeriesR, ramSeriesS, ramR, ramS, hzC, hx, hfmap] using h
  have hsymm : MvPolynomial.map ψ (symmR : MvPolynomial (Fin r) R) =
      (symmS : MvPolynomial (Fin r) S) := hramMap
  have hpR : MvPolynomial.map ψ pR = pS := by
    have h := MvPolynomial.map_esymmAlgEquiv_symm (σ := Fin r) (R := R) (S := S)
      (n := r) (Fintype.card_fin r) ψ symmR
    have hsub : (⟨MvPolynomial.map ψ (symmR : MvPolynomial (Fin r) R),
        symmR.property.map ψ⟩ : MvPolynomial.symmetricSubalgebra (Fin r) S) = symmS := by
      apply Subtype.ext
      exact hsymm
    simpa only [pR, pS, hsub] using h
  rw [centerGaussianChernEvaluation_coeff, centerGaussianChernEvaluation_coeff]
  have haeval : ψ (MvPolynomial.aeval chern pR) =
      MvPolynomial.aeval (fun i => ψ (chern i)) (MvPolynomial.map ψ pR) := by
    exact MvPolynomial.map_aeval_eq_aeval_map ψ ψ (by ext x; simp) pR chern
  have hleft : ψ (MvPolynomial.aeval chern pR) =
      MvPolynomial.aeval (fun i => ψ (chern i)) pS := by
    rw [haeval, hpR]
  change ψ (MvPolynomial.aeval chern pR) =
    MvPolynomial.aeval (fun i => ψ (chern i)) pS
  exact hleft

end HodgeAtoms
